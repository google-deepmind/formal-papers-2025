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

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2505_21217.Defs

/-!
# Erratum Counterexample and Boundary-Case Observations for Falconer--Zhang

This module provides a compiling Lean counterexample for the statement-level erratum documented in
`README.md#formalization-notes`, together with three boundary-case observations motivating the
explicit non-emptiness, nonzero-measure, and positive-dimension hypotheses used in the
formalization.

## Main declarations

- **Erratum 1 (unrestricted lower Minkowski dimension of a measure)**:
  `iSup_scaleLogRatio_closedBall_eq_top`,
  `literal_lowerMinkowskiDimMeasure_eq_top`,
  `lowerMinkowskiDimMeasure_dirac`,
  `lowerMinkowskiDimMeasure_dirac_eq_zero`.
- **Boundary-case observations (empty set in Proposition 2.4; zero measure / empty support in
  Theorem 2.7 and Corollary 4.3; zero ambient dimension in Section 3.2)**:
  `empty_borel_counterexample_prop_boxprop2`,
  `zero_measure_counterexample_thm_MB`,
  `zero_measure_counterexample_cor_fourier_MB`,
  `dimensions_eq_zero_euclideanZero`,
  `not_exists_pos_dim_subset_euclideanZero`.

## Source correspondence

Corresponds to `FalconerZhang-MZ-05-01-26.tex`:
- Section 2.1 (line 317): `iSup_scaleLogRatio_closedBall_eq_top`,
  `literal_lowerMinkowskiDimMeasure_eq_top`,
  `lowerMinkowskiDimMeasure_dirac`,
  `lowerMinkowskiDimMeasure_dirac_eq_zero`.
- Section 2.2 (`\label{boxprop2}`, line 374):
  `empty_borel_counterexample_prop_boxprop2`.
- Section 2.4 (`\label{MB}`, lines 471--475; `\label{mlbdim1}`, lines 617--621; `\label{MBL}`,
  lines 623--625) and Section 4 (Corollary 4.3, line 1022):
  `zero_measure_counterexample_thm_MB`,
  `zero_measure_counterexample_cor_fourier_MB`.
- Section 3.2 (`\label{example1}`, line 661; `\label{propeq}`, line 813; Proposition 3.4,
  line 947): `dimensions_eq_zero_euclideanZero`,
  `not_exists_pos_dim_subset_euclideanZero`.

## Formalization notes

See `README.md#formalization-notes` for the statement-level note formalized here:
1. Section 2.1 (line 317): writing $\sup_{x \in \mathbb{R}^d}$ instead of
   $\sup_{x \in \mathrm{spt}\,\mu}$ makes the lower Minkowski dimension of every finite Borel
   measure on $\mathbb{R}^d$ ($d \ge 1$) identically $\infty$, whereas
   $\underline{\dim}_{\mathrm{M}} \delta_0 = 0$ on $\mathbb{R}^1$.
-/

@[expose] public section

namespace Papers.arxiv_2505_21217

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### 1. Unrestricted Lower Minkowski Dimension of a Finite Measure -/


section LiteralLowerMinkowski

private lemma pairwiseDisjoint_closedBall_grid {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      Metric.closedBall (WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (n : ℝ))) r) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro z hzm hzn
  let i₀ : Fin d := ⟨0, by omega⟩
  have hdist : dist (WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (m : ℝ)))
      (WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (n : ℝ))) ≤ 2 * r := by
    have h1 := Metric.mem_closedBall.mp hzm
    have h2 := Metric.mem_closedBall.mp hzn
    linarith [dist_triangle_left
      (WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (m : ℝ)))
      (WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (n : ℝ))) z]
  have hcoord : |3 * r * (m : ℝ) - 3 * r * (n : ℝ)| ≤ 2 * r := by
    rw [dist_eq_norm] at hdist
    have hle := PiLp.norm_apply_le (x := WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (m : ℝ)) -
      WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (n : ℝ))) i₀
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using hle.trans hdist
  have hnat : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
    have hne : (m : ℤ) ≠ (n : ℤ) := by exact_mod_cast hmn
    have habs : (1 : ℤ) ≤ |(m : ℤ) - (n : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
    exact_mod_cast habs
  have hfac : |3 * r * (m : ℝ) - 3 * r * (n : ℝ)| = 3 * r * |(m : ℝ) - (n : ℝ)| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
  nlinarith

/-- For every ambient dimension $d \ge 1$, every finite Borel measure $\mu$ on
`EuclideanSpace ℝ (Fin d)`, and every radius $0 < r < 1$, the unrestricted supremum
$\sup_{x \in \mathbb{R}^d} \log \mu(\overline{B}(x, r)) / \log r$ equals $\infty$. -/
theorem iSup_scaleLogRatio_closedBall_eq_top {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (⨆ x : EuclideanSpace ℝ (Fin d), scaleLogRatio (μ (Metric.closedBall x r)) r) = ⊤ := by
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦
    WithLp.toLp 2 (fun _ : Fin d ↦ 3 * r * (n : ℝ))
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.closedBall (x n) r
  have hsum_ne_top : (∑' n : ℕ, μ (B n)) ≠ ⊤ := by
    have hle : (∑' n : ℕ, μ (B n)) ≤ μ Set.univ := by
      rw [← measure_iUnion (pairwiseDisjoint_closedBall_grid hd hr0)
        (fun _ ↦ measurableSet_closedBall)]
      exact measure_mono (Set.subset_univ _)
    exact ne_top_of_le_ne_top (measure_ne_top μ Set.univ) hle
  have htend : Tendsto (fun n : ℕ ↦ μ (B n)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hsum_ne_top
  refine top_unique (le_of_forall_lt fun c hc ↦ ?_)
  let s : ℝ≥0 := c.toNNReal + 1
  have hcs : c < (s : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hc.ne).symm ▸ ENNReal.coe_lt_coe.mpr (lt_add_one c.toNNReal)
  have hpow_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (r ^ (s : ℝ)) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr0 (s : ℝ))
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hpow_pos)).exists
  have hle_ratio : (s : ℝ≥0∞) ≤ scaleLogRatio (μ (B n)) r := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ofReal_le_scaleLogRatio_of_le_rpow hr0 hr1 hn.le
  exact (hcs.trans_le hle_ratio).trans_le
    (le_iSup (fun y : EuclideanSpace ℝ (Fin d) ↦
      scaleLogRatio (μ (Metric.closedBall y r)) r) (x n))

/-- Counterexample to the literal lower Minkowski dimension formula with
$\sup_{x \in \mathbb{R}^d}$: for every ambient dimension $d \ge 1$ and every finite Borel measure
$\mu$ on `EuclideanSpace ℝ (Fin d)`, the literal limit inferior as $r \to 0^+$ evaluates to
$\infty$. -/
theorem literal_lowerMinkowskiDimMeasure_eq_top {d : ℕ} (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Filter.liminf
      (fun r : ℝ ↦ ⨆ x : EuclideanSpace ℝ (Fin d), scaleLogRatio (μ (Metric.closedBall x r)) r)
      (𝓝[>] 0) = ⊤ := by
  have hev : (fun r : ℝ ↦
      ⨆ x : EuclideanSpace ℝ (Fin d), scaleLogRatio (μ (Metric.closedBall x r)) r) =ᶠ[𝓝[>] 0]
      fun _ ↦ (⊤ : ℝ≥0∞) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ ⟨hr0, hr1⟩ ↦
      iSup_scaleLogRatio_closedBall_eq_top hd μ hr0 hr1
  rw [Filter.liminf_congr hev, Filter.liminf_const]

private lemma support_dirac_eq_singleton {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x : X) : (Measure.dirac x).support = {x} := by
  ext y
  rw [Set.mem_singleton_iff]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hne
    have hopen : IsOpen ({x}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    have hpos : 0 < Measure.dirac x ({x}ᶜ : Set X) :=
      (Measure.mem_support_iff_forall y).mp hy {x}ᶜ (hopen.mem_nhds hne)
    rw [Measure.dirac_apply' x hopen.measurableSet] at hpos
    simp at hpos
  · subst hy
    refine (Measure.mem_support_iff_forall y).mpr fun U hU ↦ ?_
    obtain ⟨V, hVU, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hU
    have hVpos : 0 < Measure.dirac y V := by
      rw [Measure.dirac_apply' y hVopen.measurableSet, Set.indicator_of_mem hyV]
      exact zero_lt_one
    exact hVpos.trans_le (measure_mono hVU)

/-- On the repaired definition `lowerMinkowskiDimMeasure` (restricting the supremum
to $x \in \mathrm{spt}\,\mu$), every Dirac mass $\delta_x$ in a Borel metric space has lower
Minkowski dimension $0$. -/
theorem lowerMinkowskiDimMeasure_dirac {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (x : X) :
    lowerMinkowskiDimMeasure (Measure.dirac x) = 0 := by
  rw [lowerMinkowskiDimMeasure_def]
  have hev : (fun r : ℝ ↦
      ⨆ y ∈ (Measure.dirac x).support,
        scaleLogRatio (Measure.dirac x (Metric.closedBall y r)) r) =ᶠ[𝓝[>] 0]
      fun _ ↦ (0 : ℝ≥0∞) := by
    refine eventually_mem_nhdsWithin.mono fun r (hr : 0 < r) ↦ ?_
    dsimp only
    rw [support_dirac_eq_singleton x, iSup_singleton,
      Measure.dirac_apply_of_mem (Metric.mem_closedBall_self hr.le), scaleLogRatio_one]
  rw [Filter.liminf_congr hev, Filter.liminf_const]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 1)` contrasting the repaired lower Minkowski
dimension $\underline{\dim}_{\mathrm{M}} \delta_0 = 0$ with the literal $\infty$ of
`literal_lowerMinkowskiDimMeasure_eq_top`. -/
theorem lowerMinkowskiDimMeasure_dirac_eq_zero :
    lowerMinkowskiDimMeasure (Measure.dirac (0 : EuclideanSpace ℝ (Fin 1))) = 0 :=
  lowerMinkowskiDimMeasure_dirac (0 : EuclideanSpace ℝ (Fin 1))

end LiteralLowerMinkowski


/-! ### 2. Empty Borel Set Counterexample to the Anti-Frostman Box-Dimension Criterion -/


section EmptyBorelCounterexample

/-- Counterexample showing that the anti-Frostman box-dimension characterization requires
$E \neq \emptyset$: the empty subset of `EuclideanSpace ℝ (Fin d)` is Borel with
$\underline{\dim}_{\mathrm{B}} \emptyset = \overline{\dim}_{\mathrm{B}} \emptyset = 0$, yet
$\mathcal{P}(\emptyset) = \emptyset$, so neither minimum exists and both empty infima evaluate to
$\infty \neq 0$. -/
theorem empty_borel_counterexample_prop_boxprop2 (d : ℕ) :
    MeasurableSet (∅ : Set (EuclideanSpace ℝ (Fin d))) ∧
      lowerBoxDim (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 ∧
      upperBoxDim (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 ∧
      (¬ ∃ μ, μ ∈ probMeasuresOn (∅ : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (⨅ μ ∈ probMeasuresOn (∅ : Set (EuclideanSpace ℝ (Fin d))),
        Filter.liminf
          (fun r : ℝ ↦
            ⨆ x ∈ (∅ : Set (EuclideanSpace ℝ (Fin d))),
              scaleLogRatio (μ (Metric.closedBall x r)) r)
          (𝓝[>] 0)) = ⊤ ∧
      (⨅ μ ∈ probMeasuresOn (∅ : Set (EuclideanSpace ℝ (Fin d))),
        Filter.limsup
          (fun r : ℝ ↦
            ⨆ x ∈ (∅ : Set (EuclideanSpace ℝ (Fin d))),
              scaleLogRatio (μ (Metric.closedBall x r)) r)
          (𝓝[>] 0)) = ⊤ := by
  refine ⟨MeasurableSet.empty, lowerBoxDim_empty, upperBoxDim_empty, ?_, ?_, ?_⟩ <;>
    simp [probMeasuresOn_empty]

end EmptyBorelCounterexample

/-! ### 3. Unguarded Zero-Measure Counterexamples to Modified Lower Box Criteria -/

section ZeroMeasureCounterexamples

/-- Counterexample showing that the modified lower box-counting dimension characterizations require
excluding $F = \emptyset$ and $\mu = 0$: for the nonempty compact singleton
$E = \{0\} \subseteq \mathbb{R}^1$ we have $\underline{\dim}_{\mathrm{MB}} E = 0$, yet choosing
$F = \emptyset \subseteq E$ and $\mu = 0$ (which satisfies $\mathrm{spt}\,\mu = F$) makes every
unguarded ball, dyadic, and ball-correlation supremum evaluate to $\infty \neq 0$. -/
theorem zero_measure_counterexample_thm_MB :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    IsCompact E ∧
      E.Nonempty ∧
      modifiedLowerBoxDim E = 0 ∧
      (0 : Measure (EuclideanSpace ℝ (Fin 1))).support = ∅ ∧
      (⨆ (s : ℝ≥0) (_ : ∃ F ⊆ E,
        ∀ (r : ℕ → ℝ), StrictAnti r → (∀ k, 0 < r k) → Tendsto r atTop (𝓝 0) →
          ∃ (φ : ℕ → ℕ), StrictMono φ ∧
            ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))), μ.support = F ∧
              ∀ (x : EuclideanSpace ℝ (Fin 1)) (i : ℕ),
                μ (Metric.closedBall x (r (φ i))) ≤ ENNReal.ofReal ((r (φ i)) ^ (s : ℝ))),
        (s : ℝ≥0∞)) = ⊤ ∧
      (⨆ (F : Set (EuclideanSpace ℝ (Fin 1))) (_ : F ⊆ E),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦
                ⨅ x ∈ E, scaleLogRatio (μ (Metric.closedBall x (r k))) (r k))
              atTop) = ⊤ ∧
      (⨆ (s : ℝ≥0) (_ : ∃ F ⊆ E,
        ∀ (n : ℕ → ℕ), StrictMono n →
          ∃ (φ : ℕ → ℕ), StrictMono φ ∧
            ∃ (μ : Measure (EuclideanSpace ℝ (Fin 1))), μ.support = F ∧
              ∀ (i : ℕ), ∀ C ∈ euclideanDyadicCubes 1 (n (φ i)),
                μ C ≤ ENNReal.ofReal (((2 : ℝ)⁻¹ ^ n (φ i)) ^ (s : ℝ))),
        (s : ℝ≥0∞)) = ⊤ ∧
      (⨆ (F : Set (EuclideanSpace ℝ (Fin 1))) (_ : F ⊆ E),
        ⨅ (n : ℕ → ℕ) (_ : StrictMono n),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦
                ⨅ C ∈ euclideanDyadicCubes 1 (n k), dyadicLogRatio (μ C) (n k))
              atTop) = ⊤ ∧
      (⨆ (F : Set (EuclideanSpace ℝ (Fin 1))) (_ : F ⊆ E),
        ⨅ (r : ℕ → ℝ) (_ : StrictAnti r ∧ (∀ k, 0 < r k) ∧ Tendsto r atTop (𝓝 0)),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦
                scaleLogRatio (ballCorrelation μ (r k)) (r k))
              atTop) = ⊤ := by
  dsimp only
  have hlt : ∀ c : ℝ≥0∞, c < ⊤ → ∃ s : ℝ≥0, c < (s : ℝ≥0∞) := fun c hc ↦
    ⟨c.toNNReal + 1, (ENNReal.coe_toNNReal hc.ne).symm ▸ ENNReal.coe_lt_coe.mpr (lt_add_one _)⟩
  refine ⟨isCompact_singleton, Set.singleton_nonempty 0, modifiedLowerBoxDim_singleton 0,
    Measure.support_zero, ?_, ?_, ?_, ?_, ?_⟩
  · refine top_unique (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨s, hcs⟩ := hlt c hc
    refine hcs.trans_le (le_iSup₂_of_le s ⟨∅, Set.empty_subset _, fun _ _ _ _ ↦
      ⟨id, strictMono_id, 0, Measure.support_zero, fun _ _ ↦ zero_le⟩⟩ le_rfl)
  · refine top_unique (le_iSup₂_of_le (∅ : Set (EuclideanSpace ℝ (Fin 1))) (Set.empty_subset _) ?_)
    refine le_iInf₂ fun r _ ↦ le_iSup₂_of_le (0 : Measure (EuclideanSpace ℝ (Fin 1)))
      Measure.support_zero ?_
    simp [scaleLogRatio_zero]
  · refine top_unique (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨s, hcs⟩ := hlt c hc
    refine hcs.trans_le (le_iSup₂_of_le s ⟨∅, Set.empty_subset _, fun _ _ ↦
      ⟨id, strictMono_id, 0, Measure.support_zero, fun _ _ _ ↦ zero_le⟩⟩ le_rfl)
  · refine top_unique (le_iSup₂_of_le (∅ : Set (EuclideanSpace ℝ (Fin 1))) (Set.empty_subset _) ?_)
    refine le_iInf₂ fun n _ ↦ le_iSup₂_of_le (0 : Measure (EuclideanSpace ℝ (Fin 1)))
      Measure.support_zero ?_
    simp [dyadicLogRatio_zero]
  · refine top_unique (le_iSup₂_of_le (∅ : Set (EuclideanSpace ℝ (Fin 1))) (Set.empty_subset _) ?_)
    refine le_iInf₂ fun r _ ↦ le_iSup₂_of_le (0 : Measure (EuclideanSpace ℝ (Fin 1)))
      Measure.support_zero ?_
    have hcorr : ∀ k : ℕ, ballCorrelation
        (0 : Measure (EuclideanSpace ℝ (Fin 1))) (r k) = 0 := fun k ↦ by
      rw [ballCorrelation_def]; simp
    simp [hcorr, scaleLogRatio_zero]

/-- Counterexample showing that the Fourier characterization of modified lower box-counting
dimension requires excluding $F = \emptyset$ and $\mu = 0$: for the nonempty compact singleton
$E = \{0\} \subseteq \mathbb{R}^1$ with $\underline{\dim}_{\mathrm{MB}} E = 0$, the zero measure
$\mu = 0$ has $\mathrm{spt}\,\mu = \emptyset \subseteq E$, identically vanishing characteristic
function, zero frequency-ball $L^2$ integral, and makes the literal unguarded supremum evaluate to
$\infty \neq 0$. -/
theorem zero_measure_counterexample_cor_fourier_MB :
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    IsCompact E ∧
      E.Nonempty ∧
      modifiedLowerBoxDim E = 0 ∧
      (0 : Measure (EuclideanSpace ℝ (Fin 1))).support = ∅ ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), charFun (0 : Measure (EuclideanSpace ℝ (Fin 1))) z = 0) ∧
      (∀ R : ℝ,
        (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
          ‖charFun (0 : Measure (EuclideanSpace ℝ (Fin 1))) z‖ ^ 2) = 0) ∧
      (⨆ (F : Set (EuclideanSpace ℝ (Fin 1))) (_ : F ⊆ E),
        ⨅ (R : ℕ → ℝ) (_ : StrictMono R ∧ (∀ k, 0 < R k) ∧ Tendsto R atTop atTop),
          ⨆ (μ : Measure (EuclideanSpace ℝ (Fin 1))) (_ : μ.support = F),
            Filter.limsup
              (fun k : ℕ ↦
                scaleLogRatio
                  (ENNReal.ofReal ((R k) ^ (-(1 : ℝ)) *
                    ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (R k),
                      ‖charFun μ z‖ ^ 2))
                  (R k)⁻¹)
              atTop) = ⊤ := by
  dsimp only
  have hchar : ∀ z : EuclideanSpace ℝ (Fin 1),
      charFun (0 : Measure (EuclideanSpace ℝ (Fin 1))) z = 0 := fun z ↦ by
    rw [charFun_apply]; simp
  have hint : ∀ R : ℝ,
      (∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
        ‖charFun (0 : Measure (EuclideanSpace ℝ (Fin 1))) z‖ ^ 2) = 0 := fun R ↦ by
    simp [hchar]
  refine ⟨isCompact_singleton, Set.singleton_nonempty 0, modifiedLowerBoxDim_singleton 0,
    Measure.support_zero, hchar, hint, ?_⟩
  refine top_unique (le_iSup₂_of_le (∅ : Set (EuclideanSpace ℝ (Fin 1))) (Set.empty_subset _) ?_)
  refine le_iInf₂ fun R _ ↦ le_iSup₂_of_le (0 : Measure (EuclideanSpace ℝ (Fin 1)))
    Measure.support_zero ?_
  simp [scaleLogRatio_zero]

end ZeroMeasureCounterexamples

/-! ### 4. Ambient Dimension Zero Collapse in `EuclideanSpace ℝ (Fin 0)` -/

section AmbientDimensionZero

/-- Every subset of the zero-dimensional Euclidean space `EuclideanSpace ℝ (Fin 0)` has zero
modified lower box-counting, lower box-counting, upper correlation, and packing dimension. -/
theorem dimensions_eq_zero_euclideanZero (E : Set (EuclideanSpace ℝ (Fin 0))) :
    modifiedLowerBoxDim E = 0 ∧
      lowerBoxDim E = 0 ∧
      upperCorrelationDimSet E = 0 ∧
      packingDim E = 0 := by
  have hsub : E.Subsingleton := Set.subsingleton_of_subsingleton
  refine ⟨modifiedLowerBoxDim_eq_zero_of_countable hsub.countable,
    hsub.finite.lowerBoxDim_eq_zero, ?_, hsub.packingDim_eq_zero⟩
  rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
  · exact upperCorrelationDimSet_empty
  · exact upperCorrelationDimSet_singleton x

/-- Counterexample showing that positive-dimension separation constructions in $\mathbb{R}^d$
require $1 \le d$: for every $t > 0$, no subset of `EuclideanSpace ℝ (Fin 0)` attains value
`ENNReal.ofReal t` for any of modified lower box-counting, lower box-counting, upper correlation,
or packing dimension. -/
theorem not_exists_pos_dim_subset_euclideanZero {t : ℝ} (ht : 0 < t) :
    (¬ ∃ E : Set (EuclideanSpace ℝ (Fin 0)), modifiedLowerBoxDim E = ENNReal.ofReal t) ∧
      (¬ ∃ E : Set (EuclideanSpace ℝ (Fin 0)), lowerBoxDim E = ENNReal.ofReal t) ∧
      (¬ ∃ E : Set (EuclideanSpace ℝ (Fin 0)), upperCorrelationDimSet E = ENNReal.ofReal t) ∧
      (¬ ∃ E : Set (EuclideanSpace ℝ (Fin 0)), packingDim E = ENNReal.ofReal t) := by
  have hne : (0 : ℝ≥0∞) ≠ ENNReal.ofReal t := (ENNReal.ofReal_pos.mpr ht).ne
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨E, hE⟩
  · exact hne ((dimensions_eq_zero_euclideanZero E).1.symm.trans hE)
  · exact hne ((dimensions_eq_zero_euclideanZero E).2.1.symm.trans hE)
  · exact hne ((dimensions_eq_zero_euclideanZero E).2.2.1.symm.trans hE)
  · exact hne ((dimensions_eq_zero_euclideanZero E).2.2.2.symm.trans hE)

end AmbientDimensionZero


end Papers.arxiv_2505_21217
