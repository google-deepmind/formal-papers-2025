module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Angelini, Ursula Molter, "Two-Scale
   Frostman Measures", arXiv:2511.04302, https://arxiv.org/abs/2511.04302. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04302.Defs
import PaperLib.Analysis.TwoEndsFurstenberg.Frostman
import PaperLib.MeasureTheory.Geometric.AbsolutelyDecaying
import PaperLib.MeasureTheory.Geometric.EuclideanSchmidtGame
import PaperLib.MeasureTheory.Geometric.FrostmanLemma
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Preliminaries for Two-Scale Frostman Measures (`arXiv:2511.04302`)

This module formalizes the preliminary results from Sections 1, 2, and 3 of Nicolás Angelini and
Úrsula Molter, *Two-Scale Frostman Measures* (`arXiv:2511.04302v2`), inside
`namespace Papers.arxiv_2511_04302`:

1. **Radon Measure Bridge & Classical Frostman's Lemma** (Section 1, Eq. (1),
   lines 79–84):
   - `isRadonBorelMeasure_of_isFiniteMeasure`: every finite Borel measure on
     `EuclideanSpace ℝ (Fin d)` is a Radon Borel measure.
   - `classical_frostman_of_hausdorffMeasure_pos`, `hausdorffMeasure_pos_of_classical_frostman`,
     `classical_frostman_closed_iff`, and `exists_classicalFrostmanMeasure_of_lt_dimH`.
2. **Closed Axis-Aligned Cubes & Section 2 Dimension Inequalities** (Section 2, lines 135, 170,
   185, 187):
   - `closedAxisCube`, `isCompact_closedAxisCube`, `isBounded_closedAxisCube`,
     `diam_closedAxisCube_le`, `diam_closedAxisCube`, and `dyadicCubeSet_subset_closedAxisCube`.
   - `upperIntermediateDimSet_subset_lowerIntermediateDimSet`, `zero_le_lowerIntermediateDim`,
     `zero_le_upperIntermediateDim`, `lowerIntermediateDim_le_upperIntermediateDim`,
     `upperIntermediateDim_le_of_isBounded`, `dimH_le_lowerIntermediateDim`,
     `upperIntermediateDim_le_upperBoxDim`, `lowerIntermediateDim_le_lowerBoxDim`,
     `dimension_chain_of_isCompact`, `intermediateDims_zero_eq_zero_of_countable`, and
     `lowerDim_eq_zero_of_hasIsolatedPoint`.
3. **Section 3 Dyadic Dimension vs. Lower Dimension** (Section 3, lines 397–402):
   - `dyadicDim_le_lowerDim`: `\mathcal{D}(E) \le \dim_L E` for every compact set
     `E ⊆ EuclideanSpace ℝ (Fin d)`.
   - `dyadicDim_eq_zero_of_isCompact_dim_one` and `dyadicDim_lt_lowerDim_unitCube_one`:
     strict inequality `\mathcal{D}([0, 1]) = 0 < 1 = \dim_L([0, 1])`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04302

/-! ### Section 1: Radon Measure Bridge and Classical Frostman's Lemma -/

/-- Every finite Borel measure on `EuclideanSpace ℝ (Fin d)` is a Radon Borel measure (Borel,
locally finite, and inner regular with respect to compact sets). -/
theorem isRadonBorelMeasure_of_isFiniteMeasure {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    MeasureTheory.IsRadonBorelMeasure μ :=
  MeasureTheory.isRadonBorelMeasure_iff.mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Classical Frostman's Lemma (existence direction)** (Section 1, lines 79–84): if
`E ⊆ ℝ^d` is closed and `\mathcal{H}^s(E) > 0` (`s ≥ 0`), then there exist a constant `c > 0`
and a Radon Borel probability measure `μ` supported on `E` satisfying `μ(B(x, r)) ≤ c r^s` for
all `x ∈ ℝ^d` and `r > 0`. -/
theorem classical_frostman_of_hausdorffMeasure_pos {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsClosed E) (hH : 0 < μH[s] E) :
    ∃ c > 0, ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsClassicalFrostmanMeasure E s c μ := by
  obtain ⟨ν, C, hfin, hcompl, hpos, hfrost⟩ :=
    MeasureTheory.exists_frostmanMeasure_of_measurableSet hs hE.measurableSet hH
  have hν_ne_zero : ν univ ≠ 0 := (hpos.trans_le (measure_mono (subset_univ E))).ne'
  have hν_ne_top : ν univ ≠ ⊤ := measure_ne_top ν univ
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := (ν univ)⁻¹ • ν
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_mul_cancel hν_ne_zero hν_ne_top]⟩
  have hradon : MeasureTheory.IsRadonBorelMeasure μ := isRadonBorelMeasure_of_isFiniteMeasure μ
  have hμ_compl : μ Eᶜ = 0 := by simp [μ, hcompl]
  have hμ_supp : μ.support ⊆ E := Measure.support_subset_of_isClosed hE hμ_compl
  have hmul_top : (ν univ)⁻¹ * C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hν_ne_zero) hfrost.const_ne_top
  let c : ℝ := ((ν univ)⁻¹ * C).toReal + 1
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, μ, isClassicalFrostmanMeasure_iff.mpr
    ⟨hprob, hradon, hμ_compl, hμ_supp, fun x r hr ↦ ?_⟩⟩
  have hball := hfrost.measure_ball_le_of_top x hr.le
  have hle_c : (ν univ)⁻¹ * C ≤ ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_toReal hmul_top]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [c]; linarith)
  calc
    μ (Metric.ball x r) = (ν univ)⁻¹ * ν (Metric.ball x r) := by simp [μ]
    _ ≤ (ν univ)⁻¹ * (C * ENNReal.ofReal r ^ s) := mul_le_mul_right hball _
    _ = ((ν univ)⁻¹ * C) * ENNReal.ofReal r ^ s := by rw [mul_assoc]
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal r ^ s := mul_le_mul_left hle_c _
    _ = ENNReal.ofReal (c * r ^ s) := by
      rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul hc_pos.le]

/-- **Classical Frostman's Lemma (converse direction)** (Section 1, lines 79–84): if `E ⊆ ℝ^d`
carries a classical Frostman probability measure `μ` with exponent `s ≥ 0` and constant `c > 0`,
then `\mathcal{H}^s(E) > 0`. -/
theorem hausdorffMeasure_pos_of_classical_frostman {d : ℕ} {s c : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    {E : Set (EuclideanSpace ℝ (Fin d))} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : IsClassicalFrostmanMeasure E s c μ) :
    0 < μH[s] E := by
  rcases isClassicalFrostmanMeasure_iff.mp hμ with ⟨hprob, _, hcompl, _, hball⟩
  let C : ℝ≥0∞ := ENNReal.ofReal (c * (2 : ℝ) ^ s)
  have hfrost : MeasureTheory.IsFrostmanMeasure μ s C 1 := by
    refine MeasureTheory.isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.ofReal_ne_top
      fun x r _ ↦ ?_
    rcases eq_zero_or_pos r with rfl | hr
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · calc
          μ (Metric.closedBall x (0 : ℝ≥0)) ≤ μ (Metric.ball x 1) :=
            measure_mono (Metric.closedBall_subset_ball zero_lt_one)
          _ ≤ ENNReal.ofReal (c * (1 : ℝ) ^ (0 : ℝ)) := hball x 1 zero_lt_one
          _ = C * ((0 : ℝ≥0) : ℝ≥0∞) ^ (0 : ℝ) := by simp [C]
      · have hzero : μ (Metric.closedBall x (0 : ℝ≥0)) = 0 := by
          refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
          let t : ℝ := ((ε : ℝ) / c) ^ (1 / s)
          have ht_pos : 0 < t := Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hε) hc) _
          have hct : c * t ^ s = (ε : ℝ) := by
            dsimp only [t]
            rw [← Real.rpow_mul (div_nonneg ε.coe_nonneg hc.le), one_div_mul_cancel hs_pos.ne',
              Real.rpow_one, mul_div_cancel₀ _ hc.ne']
          calc
            μ (Metric.closedBall x (0 : ℝ≥0)) ≤ μ (Metric.ball x t) :=
              measure_mono (Metric.closedBall_subset_ball ht_pos)
            _ ≤ ENNReal.ofReal (c * t ^ s) := hball x t ht_pos
            _ = 0 + (ε : ℝ≥0∞) := by rw [hct, ENNReal.ofReal_coe_nnreal, zero_add]
        rw [hzero]; exact zero_le
    · have hr_real : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
      calc
        μ (Metric.closedBall x (r : ℝ)) ≤ μ (Metric.ball x (2 * (r : ℝ))) :=
          measure_mono (Metric.closedBall_subset_ball (by linarith))
        _ ≤ ENNReal.ofReal (c * (2 * (r : ℝ)) ^ s) := hball x (2 * (r : ℝ)) (by positivity)
        _ = C * (r : ℝ≥0∞) ^ s := by
          dsimp only [C]
          rw [Real.mul_rpow zero_le_two hr_real.le, ← mul_assoc,
            ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hr_real,
            ENNReal.ofReal_coe_nnreal]
  have hμE_ne_zero : μ E ≠ 0 := fun h0 ↦ by
    have huniv : μ univ ≤ μ E + μ Eᶜ := by
      simpa only [union_compl_self] using measure_union_le E Eᶜ
    rw [measure_univ, h0, hcompl, add_zero] at huniv
    exact zero_lt_one.not_ge huniv
  exact pos_iff_ne_zero.mpr (hfrost.hausdorffMeasure_ne_zero hμE_ne_zero)

/-- **Classical Frostman's Lemma (equivalence for closed sets)** (Section 1, Eq. (1),
lines 79–84): for a closed set `E ⊆ ℝ^d` and `s ≥ 0`, `\mathcal{H}^s(E) > 0`
if and only if there exist `c > 0` and a classical Frostman measure `μ` on `E`. -/
theorem classical_frostman_closed_iff {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsClosed E) :
    0 < μH[s] E ↔
      ∃ c > 0, ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsClassicalFrostmanMeasure E s c μ :=
  ⟨classical_frostman_of_hausdorffMeasure_pos hs hE,
    fun ⟨_, hc, _, hμ⟩ ↦ hausdorffMeasure_pos_of_classical_frostman hs hc hμ⟩

/-- If `E ⊆ ℝ^d` is closed and `0 ≤ s < \dim_H E`, then `E` carries a classical Frostman measure
with exponent `s`. -/
theorem exists_classicalFrostmanMeasure_of_lt_dimH {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsClosed E) (hdim : ENNReal.ofReal s < dimH E) :
    ∃ c > 0, ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsClassicalFrostmanMeasure E s c μ := by
  have htop : μH[(Real.toNNReal s : ℝ)] E = ⊤ := hausdorffMeasure_of_lt_dimH hdim
  rw [Real.coe_toNNReal s hs] at htop
  exact classical_frostman_of_hausdorffMeasure_pos hs hE (htop ▸ ENNReal.zero_lt_top)

/-! ### Section 2: Closed Axis-Aligned Cubes -/

/-- The closed axis-aligned cube `\prod_{i=1}^d [a_i, a_i + L]` in `EuclideanSpace ℝ (Fin d)` with
lower corner `a` and side length `L`. -/
def closedAxisCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Icc (a i) (a i + L)}

/-- Unfolding lemma for `closedAxisCube`. -/
theorem closedAxisCube_def {d : ℕ} (a : Fin d → ℝ) (L : ℝ) :
    closedAxisCube a L = {x | ∀ i : Fin d, x i ∈ Icc (a i) (a i + L)} := by rfl

/-- Membership characterization for `closedAxisCube`. -/
@[simp]
theorem mem_closedAxisCube_iff {d : ℕ} {a : Fin d → ℝ} {L : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ closedAxisCube a L ↔ ∀ i : Fin d, x i ∈ Icc (a i) (a i + L) := by rfl

/-- Every `closedAxisCube a L` is closed in `EuclideanSpace ℝ (Fin d)`. -/
private lemma isClosed_closedAxisCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) :
    IsClosed (closedAxisCube a L) := by
  have heq : closedAxisCube a L =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Icc (a i) (a i + L) := by
    ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

/-- Pointwise Euclidean distance bound inside `closedAxisCube a L`. -/
private lemma dist_le_of_mem_closedAxisCube {d : ℕ} {a : Fin d → ℝ} {L : ℝ} (hL : 0 ≤ L)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closedAxisCube a L)
    (hy : y ∈ closedAxisCube a L) :
    dist x y ≤ Real.sqrt d * L := by
  rw [mem_closedAxisCube_iff] at hx hy
  rw [EuclideanSpace.dist_eq]
  have hsum : (∑ i : Fin d, dist (x i) (y i) ^ 2) ≤ (d : ℝ) * L ^ 2 := by
    calc
      (∑ i : Fin d, dist (x i) (y i) ^ 2) ≤ ∑ _i : Fin d, L ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs : |x i - y i| ≤ L := abs_le.mpr
          ⟨by linarith [(hx i).1, (hy i).2], by linarith [(hx i).2, (hy i).1]⟩
        rw [Real.dist_eq, sq_abs]
        exact sq_le_sq.mpr (by rwa [abs_of_nonneg hL])
      _ = (d : ℝ) * L ^ 2 := by simp
  exact (Real.sqrt_le_sqrt hsum).trans_eq
    (by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hL])

/-- Every `closedAxisCube a L` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_closedAxisCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) :
    Bornology.IsBounded (closedAxisCube a L) := by
  have hsub : closedAxisCube a L ⊆ closedAxisCube a (max L 0) := fun x hx ↦ by
    rw [mem_closedAxisCube_iff] at hx ⊢
    exact fun i ↦ ⟨(hx i).1, by linarith [(hx i).2, le_max_left L 0]⟩
  refine (Metric.isBounded_iff.mpr ⟨Real.sqrt d * max L 0, fun x hx y hy ↦ ?_⟩).subset hsub
  exact dist_le_of_mem_closedAxisCube (le_max_right L 0) hx hy

/-- Every `closedAxisCube a L` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_closedAxisCube {d : ℕ} (a : Fin d → ℝ) (L : ℝ) :
    IsCompact (closedAxisCube a L) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_closedAxisCube a L)
    (isBounded_closedAxisCube a L)

/-- The diameter of `closedAxisCube a L` (`L ≥ 0`) is at most `\sqrt{d} L`. -/
theorem diam_closedAxisCube_le {d : ℕ} (a : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Metric.diam (closedAxisCube a L) ≤ Real.sqrt d * L :=
  Metric.diam_le_of_forall_dist_le (by positivity) fun _ hx _ hy ↦
    dist_le_of_mem_closedAxisCube hL hx hy

/-- For `d > 0` and `L ≥ 0`, the diameter of `closedAxisCube a L` is `\sqrt{d} L`. -/
theorem diam_closedAxisCube {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Metric.diam (closedAxisCube a L) = Real.sqrt d * L := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine le_antisymm (diam_closedAxisCube_le a hL) ?_
  let x₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  let x₁ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ a i + L)
  have hx₀ : x₀ ∈ closedAxisCube a L := mem_closedAxisCube_iff.mpr fun i ↦ ⟨le_rfl, by linarith⟩
  have hx₁ : x₁ ∈ closedAxisCube a L := mem_closedAxisCube_iff.mpr fun i ↦ ⟨by linarith, le_rfl⟩
  have hdist : dist x₀ x₁ = Real.sqrt d * L := by
    rw [EuclideanSpace.dist_eq]
    have hterm : ∀ i : Fin d, dist (x₀ i) (x₁ i) ^ 2 = L ^ 2 := fun i ↦ by
      change dist (a i) (a i + L) ^ 2 = L ^ 2
      have hsub : a i - (a i + L) = -L := by ring
      rw [Real.dist_eq, hsub, abs_neg, abs_of_nonneg hL]
    simp [hterm, Real.sqrt_mul hd_pos.le, Real.sqrt_sq hL]
  exact hdist ▸ Metric.dist_le_diam_of_mem (isBounded_closedAxisCube a L) hx₀ hx₁

/-- Every half-open level-`n` dyadic cube `dyadicCubeSet n m` is contained in the closed
axis-aligned cube with lower corner `m 2^{-n}` and side length `L ≥ 2^{-n}`. -/
theorem dyadicCubeSet_subset_closedAxisCube {d : ℕ} (n : ℕ) (m : Fin d → ℤ) {L : ℝ}
    (hL : (2 : ℝ) ^ (-(n : ℤ)) ≤ L) :
    dyadicCubeSet n m ⊆ closedAxisCube (fun i ↦ (m i : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) L := by
  intro x hx
  rw [mem_closedAxisCube_iff]
  intro i
  have hxi := (mem_dyadicCubeSet_iff_Ico.mp hx) i
  exact ⟨hxi.1, by linarith [hxi.2.le]⟩

/-! ### Section 2: Intermediate Dimensions and the Dimension Chain -/

/-- Every candidate exponent in `upperIntermediateDimSet θ F` also belongs to
`lowerIntermediateDimSet θ F`. -/
theorem upperIntermediateDimSet_subset_lowerIntermediateDimSet {d : ℕ} (θ : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    upperIntermediateDimSet θ F ⊆ lowerIntermediateDimSet θ F := by
  intro s hs
  rw [mem_upperIntermediateDimSet_iff] at hs
  rw [mem_lowerIntermediateDimSet_iff]
  refine ⟨hs.1, fun ε hε δ₀ hδ₀ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hcov⟩ := hs.2 ε hε
  exact ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min_le_left δ₀ δ₁,
    hcov (min δ₀ δ₁) (lt_min hδ₀ hδ₁) (min_le_right δ₀ δ₁)⟩

/-- The lower `θ`-intermediate dimension `\underline{\dim}_\theta F` is nonnegative. -/
theorem zero_le_lowerIntermediateDim {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ lowerIntermediateDim θ F := by
  rw [lowerIntermediateDim_def]
  exact Real.sInf_nonneg fun _ hs ↦ (mem_lowerIntermediateDimSet_iff.mp hs).1

/-- The upper `θ`-intermediate dimension `\overline{\dim}_\theta F` is nonnegative. -/
theorem zero_le_upperIntermediateDim {d : ℕ} (θ : ℝ) (F : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ upperIntermediateDim θ F := by
  rw [upperIntermediateDim_def]
  exact Real.sInf_nonneg fun _ hs ↦ (mem_upperIntermediateDimSet_iff.mp hs).1

/-- If `upperIntermediateDimSet θ F` is nonempty, then
`\underline{\dim}_\theta F \le \overline{\dim}_\theta F`. -/
theorem lowerIntermediateDim_le_upperIntermediateDim {d : ℕ} {θ : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hne : (upperIntermediateDimSet θ F).Nonempty) :
    lowerIntermediateDim θ F ≤ upperIntermediateDim θ F := by
  rw [lowerIntermediateDim_def, upperIntermediateDim_def]
  exact csInf_le_csInf ⟨0, fun _ hs ↦ (mem_lowerIntermediateDimSet_iff.mp hs).1⟩ hne
    (upperIntermediateDimSet_subset_lowerIntermediateDimSet θ F)

/-- Helper: turning a finite `r`-cover of `F` with `r = δ / (2 \sqrt{d})` (`d > 0`, `0 < δ ≤ 1`,
`0 < θ ≤ 1`) into an admissible `(δ, θ)`-intermediate cover by closed cubes of exact diameter
`δ`. -/
private lemma exists_intermediateCover_of_coveringNumber_le {d : ℕ} (hd : 0 < d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {C s : ℝ≥0}
    (hcov_le : (Metric.coveringNumber (Real.toNNReal (δ / (2 * Real.sqrt d))) F : ℝ≥0∞) ≤
      ↑(C * (Real.toNNReal (δ / (2 * Real.sqrt d)))⁻¹ ^ (s : ℝ))) :
    ∃ (k : ℕ) (U : Fin k → Set (EuclideanSpace ℝ (Fin d))),
      IsIntermediateCover F θ δ U ∧
        ∀ t : ℝ, coverDiamSum t U ≤ (C : ℝ) * (2 * Real.sqrt d) ^ (s : ℝ) * δ ^ (t - (s : ℝ)) := by
  classical
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  let r : ℝ := δ / (2 * Real.sqrt d)
  have hr_pos : 0 < r := div_pos hδ0 (by positivity)
  let r_nn : ℝ≥0 := Real.toNNReal r
  have hr_coe : (r_nn : ℝ) = r := Real.coe_toNNReal r hr_pos.le
  have hcov : Metric.coveringNumber r_nn F ≠ ⊤ :=
    ENat.toENNReal_ne_top.mp (ne_top_of_le_ne_top ENNReal.coe_ne_top hcov_le)
  obtain ⟨S, _, hS_fin, hS_cov, hS_card⟩ := Metric.exists_set_encard_eq_coveringNumber hcov
  let L : Finset (EuclideanSpace ℝ (Fin d)) := hS_fin.toFinset
  let k : ℕ := L.card
  let e : Fin k ≃ L := L.equivFin.symm
  let U : Fin k → Set (EuclideanSpace ℝ (Fin d)) :=
    fun i ↦ closedAxisCube (fun j ↦ (e i).1 j - r) (2 * r)
  have h2r_eq : 2 * r = δ / Real.sqrt d := by dsimp only [r]; ring
  have hdiam : ∀ i : Fin k, Metric.diam (U i) = δ := fun i ↦ by
    dsimp only [U]
    rw [diam_closedAxisCube hd _ (by positivity), h2r_eq, mul_div_cancel₀ _ hsqrt_pos.ne']
  have hlow : lowerDiamBound δ θ ≤ δ := by
    rw [lowerDiamBound_of_pos hθ0]
    exact (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 ((one_le_div hθ0).mpr hθ1)).trans_eq
      (Real.rpow_one δ)
  have hU_cov : IsIntermediateCover F θ δ U := by
    rw [isIntermediateCover_iff]
    refine ⟨inferInstance, fun x hxF ↦ ?_, fun i ↦ ⟨isBounded_closedAxisCube _ _, ?_, ?_⟩⟩
    · rw [Metric.isCover_iff_subset_iUnion_closedBall] at hS_cov
      rcases mem_iUnion₂.mp (hS_cov hxF) with ⟨y, hyS, hxy⟩
      let idx : Fin k := e.symm ⟨y, hS_fin.mem_toFinset.mpr hyS⟩
      refine mem_iUnion.mpr ⟨idx, mem_closedAxisCube_iff.mpr fun j ↦ ?_⟩
      have he : (e idx).1 = y := by simp [idx]
      rw [he]
      rw [Metric.mem_closedBall, hr_coe] at hxy
      have hcoord : |x j - y j| ≤ r := by
        have h1 : |x j - y j| ≤ ‖x - y‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
        exact (dist_eq_norm x y ▸ h1).trans hxy
      rw [abs_le] at hcoord
      exact ⟨by linarith, by linarith⟩
    · rw [hdiam i]; exact hlow
    · rw [hdiam i]
  have hk_bound : (k : ℝ) ≤ (C : ℝ) * (2 * Real.sqrt d) ^ (s : ℝ) * δ ^ (-(s : ℝ)) := by
    have hk_enn : (k : ℝ≥0∞) ≤ ↑(C * r_nn⁻¹ ^ (s : ℝ)) := by
      rw [← ENat.toENNReal_coe, ← hS_fin.encard_eq_coe_toFinset_card, hS_card]; exact hcov_le
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hk_enn
    push_cast at hk_enn; rw [hr_coe] at hk_enn
    have hrinv : r⁻¹ ^ (s : ℝ) = (2 * Real.sqrt d) ^ (s : ℝ) * δ ^ (-(s : ℝ)) := by
      dsimp only [r]
      rw [inv_div, div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hδ0.le),
        Real.inv_rpow hδ0.le, Real.rpow_neg hδ0.le]
    rw [hrinv, ← mul_assoc] at hk_enn; exact hk_enn
  refine ⟨k, U, hU_cov, fun t ↦ ?_⟩
  have hsum : coverDiamSum t U = (k : ℝ) * δ ^ t := by rw [coverDiamSum_fintype]; simp [hdiam]
  rw [hsum]
  calc
    (k : ℝ) * δ ^ t ≤ ((C : ℝ) * (2 * Real.sqrt d) ^ (s : ℝ) * δ ^ (-(s : ℝ))) * δ ^ t :=
      mul_le_mul_of_nonneg_right hk_bound (Real.rpow_nonneg hδ0.le t)
    _ = (C : ℝ) * (2 * Real.sqrt d) ^ (s : ℝ) * δ ^ (t - (s : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add hδ0]; ring_nf

/-- If `d > 0`, `0 < θ ≤ 1`, and `F ⊆ ℝ^d` satisfies `(C, s)`-upper box scaling, then every
exponent `t > s` belongs to `upperIntermediateDimSet θ F`. -/
private lemma mem_upperIntermediateDimSet_of_hasBoxScaling {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {F : Set (EuclideanSpace ℝ (Fin d))} {C s : ℝ≥0}
    (hF : Metric.HasBoxScaling C s F) {t : ℝ} (hst : (s : ℝ) < t) :
    t ∈ upperIntermediateDimSet θ F := by
  rw [mem_upperIntermediateDimSet_iff]
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have hsqrt_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt d := by
    have h1 : (1 : ℝ) ≤ Real.sqrt d := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hd)
    linarith
  refine ⟨s.coe_nonneg.trans hst.le, fun ε hε ↦ ?_⟩
  let A : ℝ := (C : ℝ) * (2 * Real.sqrt d) ^ (s : ℝ) + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hdiff_pos : 0 < t - (s : ℝ) := sub_pos.mpr hst
  let δ₀ : ℝ := min 1 ((ε / A) ^ (1 / (t - (s : ℝ))))
  refine ⟨δ₀, lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε hA_pos) _),
    fun δ hδ0 hδ_le ↦ ?_⟩
  have hδ1 : δ ≤ 1 := hδ_le.trans (min_le_left _ _)
  let r_nn : ℝ≥0 := Real.toNNReal (δ / (2 * Real.sqrt d))
  have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr (div_pos hδ0 (by positivity))
  have hr_nn_le1 : r_nn ≤ 1 := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_pos hδ0 (by positivity)).le, NNReal.coe_one,
      div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨k, U, hU_cov, hsum⟩ :=
    exists_intermediateCover_of_coveringNumber_le hd hθ0 hθ1 hδ0 hδ1 (hF.2 hr_nn_pos hr_nn_le1)
  refine ⟨Fin k, U, hU_cov, Summable.of_finite, (hsum t).trans ?_⟩
  have hδ_pow : δ ^ (t - (s : ℝ)) ≤ ε / A := by
    calc
      δ ^ (t - (s : ℝ)) ≤ ((ε / A) ^ (1 / (t - (s : ℝ)))) ^ (t - (s : ℝ)) :=
        Real.rpow_le_rpow hδ0.le (hδ_le.trans (min_le_right _ _)) hdiff_pos.le
      _ = ε / A := by
        rw [← Real.rpow_mul (div_nonneg hε.le hA_pos.le), one_div_mul_cancel hdiff_pos.ne',
          Real.rpow_one]
  exact (mul_le_mul (by dsimp only [A]; linarith) hδ_pow
    (Real.rpow_nonneg hδ0.le _) hA_pos.le).trans_eq (mul_div_cancel₀ ε hA_pos.ne')

/-- If `d > 0`, `0 < θ ≤ 1`, and `F ⊆ ℝ^d` satisfies `(C, s)`-lower box scaling, then every
exponent `t > s` belongs to `lowerIntermediateDimSet θ F`. -/
private lemma mem_lowerIntermediateDimSet_of_hasLowerBoxScaling {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {F : Set (EuclideanSpace ℝ (Fin d))} {C s : ℝ≥0}
    (hF : Metric.HasLowerBoxScaling C s F) {t : ℝ} (hst : (s : ℝ) < t) :
    t ∈ lowerIntermediateDimSet θ F := by
  rw [mem_lowerIntermediateDimSet_iff]
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  refine ⟨s.coe_nonneg.trans hst.le, fun ε hε δ₀ hδ₀ ↦ ?_⟩
  let A : ℝ := (C : ℝ) * (2 * Real.sqrt d) ^ (s : ℝ) + 1
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hdiff_pos : 0 < t - (s : ℝ) := sub_pos.mpr hst
  let δ₁ : ℝ := min (min δ₀ 1) ((ε / A) ^ (1 / (t - (s : ℝ))))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min (lt_min hδ₀ zero_lt_one) (Real.rpow_pos_of_pos (div_pos hε hA_pos) _)
  let r₁_nn : ℝ≥0 := Real.toNNReal (δ₁ / (2 * Real.sqrt d))
  have hr₁_pos : 0 < r₁_nn := Real.toNNReal_pos.mpr (div_pos hδ₁_pos (by positivity))
  obtain ⟨r_nn, hr_pos, hr_le, hcov_le⟩ := hF.2 hr₁_pos
  let δ : ℝ := 2 * Real.sqrt d * (r_nn : ℝ)
  have hδ_pos : 0 < δ := mul_pos (by positivity) (NNReal.coe_pos.mpr hr_pos)
  have hδ_le_δ₁ : δ ≤ δ₁ := by
    have hr_real : (r_nn : ℝ) ≤ δ₁ / (2 * Real.sqrt d) := by
      have h1 := NNReal.coe_le_coe.mpr hr_le
      rwa [Real.coe_toNNReal _ (div_pos hδ₁_pos (by positivity)).le] at h1
    exact (mul_le_mul_of_nonneg_left hr_real (by positivity)).trans_eq
      (mul_div_cancel₀ δ₁ (by positivity))
  have hδ_le_δ₀ : δ ≤ δ₀ := hδ_le_δ₁.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1 : δ ≤ 1 := hδ_le_δ₁.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr_eq : Real.toNNReal (δ / (2 * Real.sqrt d)) = r_nn := by
    dsimp only [δ]; rw [mul_div_cancel_left₀ _ (by positivity), Real.toNNReal_coe]
  obtain ⟨k, U, hU_cov, hsum⟩ :=
    exists_intermediateCover_of_coveringNumber_le hd hθ0 hθ1 hδ_pos hδ1 (hr_eq.symm ▸ hcov_le)
  refine ⟨δ, hδ_pos, hδ_le_δ₀, Fin k, U, hU_cov, Summable.of_finite, (hsum t).trans ?_⟩
  have hδ_pow : δ ^ (t - (s : ℝ)) ≤ ε / A := by
    calc
      δ ^ (t - (s : ℝ)) ≤ ((ε / A) ^ (1 / (t - (s : ℝ)))) ^ (t - (s : ℝ)) :=
        Real.rpow_le_rpow hδ_pos.le (hδ_le_δ₁.trans (min_le_right _ _)) hdiff_pos.le
      _ = ε / A := by
        rw [← Real.rpow_mul (div_nonneg hε.le hA_pos.le), one_div_mul_cancel hdiff_pos.ne',
          Real.rpow_one]
  exact (mul_le_mul (by dsimp only [A]; linarith) hδ_pow
    (Real.rpow_nonneg hδ_pos.le _) hA_pos.le).trans_eq (mul_div_cancel₀ ε hA_pos.ne')

/-- Every bounded subset `F ⊆ EuclideanSpace ℝ (Fin d)` satisfies `(C, d)`-upper box scaling for
some `C : ℝ≥0`. -/
private lemma exists_hasBoxScaling_dim_of_isBounded {d : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    ∃ C : ℝ≥0, Metric.HasBoxScaling C (d : ℝ≥0) F := by
  obtain ⟨R, hR⟩ := hF.subset_closedBall 0
  let R₀ : ℝ≥0 := Real.toNNReal (max R 1)
  have hF_sub : F ⊆ Metric.closedBall 0 (R₀ : ℝ) :=
    hR.trans (Metric.closedBall_subset_closedBall
      ((le_max_left R 1).trans_eq (Real.coe_toNNReal _ (by positivity)).symm))
  refine ⟨(1 + 2 * R₀) ^ d, hF, fun ε hε0 hε1 ↦ ?_⟩
  have hcov := TauCeti.coveringNumber_le_of_subset_closedBall hε0.ne' hF_sub
  rw [finrank_euclideanSpace_fin] at hcov
  refine hcov.trans ?_
  have hcoe_eq : (1 + 2 * (R₀ : ℝ≥0∞) / (ε : ℝ≥0∞)) ^ d = ↑((1 + 2 * R₀ / ε) ^ d) := by
    rw [ENNReal.coe_pow, ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_div hε0.ne',
      ENNReal.coe_mul, ENNReal.coe_ofNat]
  rw [hcoe_eq, ENNReal.coe_le_coe]
  have hbase : 1 + 2 * R₀ / ε ≤ (1 + 2 * R₀) * ε⁻¹ := by
    rw [div_eq_mul_inv, add_mul, one_mul]
    exact add_le_add_left ((one_le_inv₀ hε0).mpr hε1) _
  calc
    (1 + 2 * R₀ / ε) ^ d ≤ ((1 + 2 * R₀) * ε⁻¹) ^ d := pow_le_pow_left' hbase d
    _ = (1 + 2 * R₀) ^ d * ε⁻¹ ^ (d : ℝ) := by rw [mul_pow, NNReal.rpow_natCast]

/-- For `d > 0`, `0 < θ ≤ 1`, and bounded `F ⊆ ℝ^d`, every `t > d` belongs to
`upperIntermediateDimSet θ F`. -/
private lemma mem_upperIntermediateDimSet_of_gt_dim {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : Bornology.IsBounded F) {t : ℝ} (ht : (d : ℝ) < t) :
    t ∈ upperIntermediateDimSet θ F := by
  obtain ⟨C, hC⟩ := exists_hasBoxScaling_dim_of_isBounded hF
  exact mem_upperIntermediateDimSet_of_hasBoxScaling hd hθ0 hθ1 hC ht

/-- For `d > 0`, `0 < θ ≤ 1`, and bounded `F ⊆ ℝ^d`, `upperIntermediateDimSet θ F` is nonempty. -/
private lemma upperIntermediateDimSet_nonempty_of_isBounded {d : ℕ} (hd : 0 < d) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : Bornology.IsBounded F) :
    (upperIntermediateDimSet θ F).Nonempty :=
  ⟨(d : ℝ) + 1, mem_upperIntermediateDimSet_of_gt_dim hd hθ0 hθ1 hF (by linarith)⟩

/-- When `d = 0` and `θ > 0`, both `lowerIntermediateDim θ F` and `upperIntermediateDim θ F` are
equal to `0`. -/
private lemma intermediateDims_eq_zero_of_dim_zero {θ : ℝ} (hθ0 : 0 < θ)
    (F : Set (EuclideanSpace ℝ (Fin 0))) :
    lowerIntermediateDim θ F = 0 ∧ upperIntermediateDim θ F = 0 := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · have h0_up : (0 : ℝ) ∈ upperIntermediateDimSet θ (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by
      rw [mem_upperIntermediateDimSet_iff]
      refine ⟨le_rfl, fun ε hε ↦
        ⟨1, zero_lt_one, fun δ _ _ ↦ ⟨Empty, Empty.elim, ?_, Summable.of_finite, ?_⟩⟩⟩
      · rw [isIntermediateCover_iff]
        exact ⟨inferInstance, empty_subset _, fun i ↦ Empty.elim i⟩
      · rw [coverDiamSum_fintype]; simp [hε.le]
    have h0_lo : (0 : ℝ) ∈ lowerIntermediateDimSet θ (∅ : Set (EuclideanSpace ℝ (Fin 0))) :=
      upperIntermediateDimSet_subset_lowerIntermediateDimSet θ _ h0_up
    refine ⟨le_antisymm ?_ (zero_le_lowerIntermediateDim θ _),
      le_antisymm ?_ (zero_le_upperIntermediateDim θ _)⟩
    · rw [lowerIntermediateDim_def]
      exact csInf_le ⟨0, fun _ hs ↦ (mem_lowerIntermediateDimSet_iff.mp hs).1⟩ h0_lo
    · rw [upperIntermediateDim_def]
      exact csInf_le ⟨0, fun _ hs ↦ (mem_upperIntermediateDimSet_iff.mp hs).1⟩ h0_up
  · have hlo_empty : lowerIntermediateDimSet θ F = ∅ := by
      ext s
      simp only [mem_lowerIntermediateDimSet_iff, mem_empty_iff_false, iff_false, not_and]
      intro _ h
      obtain ⟨δ, hδ0, _, I, U, hU, _, _⟩ := h 1 zero_lt_one 1 zero_lt_one
      rw [isIntermediateCover_iff] at hU
      obtain ⟨x, hx⟩ := hne
      rcases mem_iUnion.mp (hU.2.1 hx) with ⟨i, _⟩
      have hdiam_zero : Metric.diam (U i) = 0 :=
        Metric.diam_subsingleton fun a _ b _ ↦ Subsingleton.elim a b
      have hlow_pos : 0 < lowerDiamBound δ θ := by
        rw [lowerDiamBound_of_pos hθ0]; exact Real.rpow_pos_of_pos hδ0 _
      linarith [(hU.2.2 i).2.1]
    have hup_empty : upperIntermediateDimSet θ F = ∅ :=
      eq_empty_of_subset (upperIntermediateDimSet_subset_lowerIntermediateDimSet θ F) hlo_empty
    simp [lowerIntermediateDim_def, upperIntermediateDim_def, hlo_empty, hup_empty]

/-- For `0 < θ ≤ 1` and any subset `F ⊆ ℝ^d`,
`\overline{\dim}_\theta F \le \overline{\dim}_{\mathrm{B}} F` (Section 2, line 170). -/
theorem upperIntermediateDim_le_upperBoxDim {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (upperIntermediateDim θ F) ≤ Metric.upperBoxDim F := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [(intermediateDims_eq_zero_of_dim_zero hθ0 F).2]
  · rw [Metric.upperBoxDim_def]
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    have hle : upperIntermediateDim θ F ≤ (s : ℝ) := by
      rw [upperIntermediateDim_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact csInf_le ⟨0, fun _ hs ↦ (mem_upperIntermediateDimSet_iff.mp hs).1⟩
        (mem_upperIntermediateDimSet_of_hasBoxScaling hd hθ0 hθ1 hC
          (t := (s : ℝ) + ε) (by linarith))
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal

/-- For `0 < θ ≤ 1` and any subset `F ⊆ ℝ^d`,
`\underline{\dim}_\theta F \le \underline{\dim}_{\mathrm{B}} F` (Section 2, line 170). -/
theorem lowerIntermediateDim_le_lowerBoxDim {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (F : Set (EuclideanSpace ℝ (Fin d))) :
    ENNReal.ofReal (lowerIntermediateDim θ F) ≤ Metric.lowerBoxDim F := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [(intermediateDims_eq_zero_of_dim_zero hθ0 F).1]
  · rw [Metric.lowerBoxDim_def]
    refine le_iInf₂ fun s ⟨C, hC⟩ ↦ ?_
    have hle : lowerIntermediateDim θ F ≤ (s : ℝ) := by
      rw [lowerIntermediateDim_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact csInf_le ⟨0, fun _ hs ↦ (mem_lowerIntermediateDimSet_iff.mp hs).1⟩
        (mem_lowerIntermediateDimSet_of_hasLowerBoxScaling hd hθ0 hθ1 hC
          (t := (s : ℝ) + ε) (by linarith))
    exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal

/-- For any exponent `s ∈ lowerIntermediateDimSet θ F`, `\dim_H F \le s`. -/
private lemma dimH_le_of_mem_lowerIntermediateDimSet {d : ℕ} {θ : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin d))} {s : ℝ} (hs : s ∈ lowerIntermediateDimSet θ F) :
    dimH F ≤ ENNReal.ofReal s := by
  rw [mem_lowerIntermediateDimSet_iff] at hs
  have hs0 : 0 ≤ s := hs.1
  let s_nn : ℝ≥0 := ⟨s, hs0⟩
  choose δ hδ0 hδ_le I U hU_cov hU_summ hU_sum using
    fun n : ℕ ↦ hs.2 1 zero_lt_one (1 / ((n : ℝ) + 1)) (by positivity)
  have hU_cov' : ∀ n : ℕ, Countable (I n) ∧ F ⊆ ⋃ i : I n, U n i ∧
      ∀ i : I n, Bornology.IsBounded (U n i) ∧
        lowerDiamBound (δ n) θ ≤ Metric.diam (U n i) ∧ Metric.diam (U n i) ≤ δ n :=
    fun n ↦ isIntermediateCover_iff.mp (hU_cov n)
  have : ∀ n : ℕ, Countable (I n) := fun n ↦ (hU_cov' n).1
  let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (δ n)
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hδ0 n).le) hδ_le
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hδ_tendsto
  have hediam_le_diam : ∀ n : ℕ, ∀ i : I n,
      Metric.ediam (U n i) ≤ ENNReal.ofReal (Metric.diam (U n i)) := fun n i ↦
    Metric.ediam_le_of_forall_dist_le fun x hx y hy ↦
      Metric.dist_le_diam_of_mem ((hU_cov' n).2.2 i).1 hx hy
  have hediam_le : ∀ n : ℕ, ∀ i : I n, Metric.ediam (U n i) ≤ r n := fun n i ↦
    (hediam_le_diam n i).trans (ENNReal.ofReal_le_ofReal ((hU_cov' n).2.2 i).2.2)
  have hmeas_le : μH[s] F ≤ liminf (fun n ↦ ∑' i : I n, Metric.ediam (U n i) ^ s) atTop :=
    Measure.hausdorffMeasure_le_liminf_tsum s F r hr_tendsto U
      (Filter.Eventually.of_forall hediam_le)
      (Filter.Eventually.of_forall fun n ↦ (hU_cov' n).2.1)
  have hsum_le : ∀ n : ℕ, (∑' i : I n, Metric.ediam (U n i) ^ s) ≤ 1 := fun n ↦ by
    have hle_i : ∀ i : I n,
        Metric.ediam (U n i) ^ s ≤ ENNReal.ofReal (Metric.diam (U n i) ^ s) := fun i ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs0]
      exact ENNReal.rpow_le_rpow (hediam_le_diam n i) hs0
    calc
      (∑' i : I n, Metric.ediam (U n i) ^ s)
        ≤ ∑' i : I n, ENNReal.ofReal (Metric.diam (U n i) ^ s) := tsum_le_tsum hle_i
      _ = ENNReal.ofReal (∑' i : I n, Metric.diam (U n i) ^ s) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) (hU_summ n)).symm
      _ = ENNReal.ofReal (coverDiamSum s (U n)) := by rw [coverDiamSum_def]
      _ ≤ 1 := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (hU_sum n)
  have hH_le1 : μH[s] F ≤ 1 := hmeas_le.trans <| by
    have hlim : liminf (fun n ↦ ∑' i : I n, Metric.ediam (U n i) ^ s) atTop ≤
        liminf (fun _ : ℕ ↦ (1 : ℝ≥0∞)) atTop :=
      liminf_le_liminf (Filter.Eventually.of_forall hsum_le)
    simpa [liminf_const] using hlim
  have hH_ne_top : μH[(s_nn : ℝ)] F ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hH_le1
  exact (dimH_le_of_hausdorffMeasure_ne_top hH_ne_top).trans_eq ENNReal.ofReal_coe_nnreal.symm

/-- For `0 < θ ≤ 1` and any bounded set `F ⊆ ℝ^d`, `\dim_H F \le \underline{\dim}_\theta F`
(Section 2, lines 170 and 185). -/
theorem dimH_le_lowerIntermediateDim {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    dimH F ≤ ENNReal.ofReal (lowerIntermediateDim θ F) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : F.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    simp [hsub.dimH_zero]
  · have hne : (lowerIntermediateDimSet θ F).Nonempty :=
      (upperIntermediateDimSet_nonempty_of_isBounded hd hθ0 hθ1 hF).mono
        (upperIntermediateDimSet_subset_lowerIntermediateDimSet θ F)
    have hdim_top : dimH F ≠ ⊤ := by
      have hup := (Metric.dimH_le_lowerBoxDim F).trans (Metric.lowerBoxDim_le_upperBoxDim F)
      obtain ⟨C, hC⟩ := exists_hasBoxScaling_dim_of_isBounded hF
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top
        (hup.trans (Metric.upperBoxDim_le_of_hasBoxScaling hC))
    rw [← ENNReal.ofReal_toReal hdim_top, lowerIntermediateDim_def]
    refine ENNReal.ofReal_le_ofReal (le_csInf hne fun s hs ↦ ?_)
    have hle := dimH_le_of_mem_lowerIntermediateDimSet hs
    rw [← ENNReal.ofReal_toReal hdim_top] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mem_lowerIntermediateDimSet_iff.mp hs).1).mp hle

/-- For `0 < θ ≤ 1` and any bounded set `F ⊆ ℝ^d`, the countable-cover lower intermediate
dimension `lowerIntermediateDim θ F` coincides with `Metric.lowerIntermediateDim θ F`. -/
theorem lowerIntermediateDim_eq_metric {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    ENNReal.ofReal (lowerIntermediateDim θ F) = Metric.lowerIntermediateDim θ F := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : F.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    simp [(intermediateDims_eq_zero_of_dim_zero hθ0 F).1, hsub.finite.lowerIntermediateDim_eq_zero]
  · refine le_antisymm ?_ ?_
    · rw [Metric.lowerIntermediateDim_euclidean_eq_iInf_finset_diam hd hF ⟨hθ0, hθ1⟩]
      refine le_iInf₂ fun s hs ↦ ?_
      have hle : lowerIntermediateDim θ F ≤ (s : ℝ) := by
        rw [lowerIntermediateDim_def]
        refine csInf_le ⟨0, fun _ h ↦ (mem_lowerIntermediateDimSet_iff.mp h).1⟩ ?_
        rw [mem_lowerIntermediateDimSet_iff]
        refine ⟨s.coe_nonneg, fun ε hε δ₀ hδ₀ ↦ ?_⟩
        obtain ⟨δ, hδ_pos, hδ_le, U, hFU, hdiam, hsum⟩ := hs hε hδ₀
        refine ⟨δ, hδ_pos, hδ_le, {u : Set (EuclideanSpace ℝ (Fin d)) // u ∈ U},
          fun i ↦ i.1, ?_, Summable.of_finite, ?_⟩
        · rw [isIntermediateCover_iff]
          refine ⟨inferInstance, fun x hx ↦ ?_, fun i ↦ ⟨?_, ?_, (hdiam i.1 i.2).2⟩⟩
          · obtain ⟨u, huU, hxu⟩ := mem_iUnion₂.mp (hFU hx)
            exact mem_iUnion.mpr ⟨⟨u, huU⟩, hxu⟩
          · have hdiam_pos : 0 < Metric.diam i.1 :=
              (Real.rpow_pos_of_pos hδ_pos _).trans_le (hdiam i.1 i.2).1
            exact Metric.isBounded_iff_ediam_ne_top.mpr
              (fun htop ↦ hdiam_pos.ne' (by simp [Metric.diam, htop]))
          · rw [lowerDiamBound_of_pos hθ0]
            exact (hdiam i.1 i.2).1
        · rw [coverDiamSum_fintype]
          exact (Finset.sum_coe_sort U (fun u ↦ Metric.diam u ^ (s : ℝ))).le.trans hsum
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal
    · have hne : (lowerIntermediateDimSet θ F).Nonempty :=
        (upperIntermediateDimSet_nonempty_of_isBounded hd hθ0 hθ1 hF).mono
          (upperIntermediateDimSet_subset_lowerIntermediateDimSet θ F)
      have hmetric_le : ∀ s ∈ lowerIntermediateDimSet θ F,
          Metric.lowerIntermediateDim θ F ≤ ENNReal.ofReal s := by
        intro s hs
        rw [mem_lowerIntermediateDimSet_iff] at hs
        let s_nn : ℝ≥0 := ⟨s, hs.1⟩
        have hs_coe : (s_nn : ℝ) = s := rfl
        have hmetric : Metric.lowerIntermediateDim θ F ≤ (s_nn : ℝ≥0∞) := by
          rw [Metric.lowerIntermediateDim_euclidean_eq_iInf_indexed_diam hd hF ⟨hθ0, hθ1⟩]
          refine iInf₂_le s_nn fun ε δ₀ hε hδ₀ ↦ ?_
          obtain ⟨δ, hδ_pos, hδ_le, I, U, hU_cov, hU_summ, hU_sum⟩ := hs.2 ε hε δ₀ hδ₀
          rw [isIntermediateCover_iff] at hU_cov
          refine ⟨δ, hδ_pos, hδ_le, I, U, hU_cov.2.1, fun i ↦ ?_, ?_, ?_⟩
          · have hi := (hU_cov.2.2 i).2
            rwa [lowerDiamBound_of_pos hθ0] at hi
          · simpa [hs_coe] using hU_summ
          · simpa [coverDiamSum_def, hs_coe] using hU_sum
        rw [ENNReal.ofReal_eq_coe_nnreal hs.1]
        exact hmetric
      have hne_top : Metric.lowerIntermediateDim θ F ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmetric_le hne.some hne.some_mem)
      rw [← ENNReal.ofReal_toReal hne_top, lowerIntermediateDim_def]
      refine ENNReal.ofReal_le_ofReal (le_csInf hne fun s hs ↦ ?_)
      exact ENNReal.toReal_le_of_le_ofReal (mem_lowerIntermediateDimSet_iff.mp hs).1
        (hmetric_le s hs)

/-- For `0 < θ ≤ 1` and any bounded set `F ⊆ ℝ^d`, the countable-cover upper intermediate
dimension `upperIntermediateDim θ F` coincides with `Metric.upperIntermediateDim θ F`. -/
theorem upperIntermediateDim_eq_metric {d : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    ENNReal.ofReal (upperIntermediateDim θ F) = Metric.upperIntermediateDim θ F := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : F.Subsingleton := fun x _ y _ ↦ Subsingleton.elim x y
    simp [(intermediateDims_eq_zero_of_dim_zero hθ0 F).2, hsub.finite.upperIntermediateDim_eq_zero]
  · refine le_antisymm ?_ ?_
    · rw [Metric.upperIntermediateDim_euclidean_eq_iInf_finset_diam hd hF ⟨hθ0, hθ1⟩]
      refine le_iInf₂ fun s hs ↦ ?_
      have hle : upperIntermediateDim θ F ≤ (s : ℝ) := by
        rw [upperIntermediateDim_def]
        refine csInf_le ⟨0, fun _ h ↦ (mem_upperIntermediateDimSet_iff.mp h).1⟩ ?_
        rw [mem_upperIntermediateDimSet_iff]
        refine ⟨s.coe_nonneg, fun ε hε ↦ ?_⟩
        obtain ⟨δ₀, hδ₀, hcov⟩ := hs hε
        refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_le ↦ ?_⟩
        obtain ⟨U, hFU, hdiam, hsum⟩ := hcov hδ_pos hδ_le
        refine ⟨{u : Set (EuclideanSpace ℝ (Fin d)) // u ∈ U},
          fun i ↦ i.1, ?_, Summable.of_finite, ?_⟩
        · rw [isIntermediateCover_iff]
          refine ⟨inferInstance, fun x hx ↦ ?_, fun i ↦ ⟨?_, ?_, (hdiam i.1 i.2).2⟩⟩
          · obtain ⟨u, huU, hxu⟩ := mem_iUnion₂.mp (hFU hx)
            exact mem_iUnion.mpr ⟨⟨u, huU⟩, hxu⟩
          · have hdiam_pos : 0 < Metric.diam i.1 :=
              (Real.rpow_pos_of_pos hδ_pos _).trans_le (hdiam i.1 i.2).1
            exact Metric.isBounded_iff_ediam_ne_top.mpr
              (fun htop ↦ hdiam_pos.ne' (by simp [Metric.diam, htop]))
          · rw [lowerDiamBound_of_pos hθ0]
            exact (hdiam i.1 i.2).1
        · rw [coverDiamSum_fintype]
          exact (Finset.sum_coe_sort U (fun u ↦ Metric.diam u ^ (s : ℝ))).le.trans hsum
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq ENNReal.ofReal_coe_nnreal
    · have hne : (upperIntermediateDimSet θ F).Nonempty :=
        upperIntermediateDimSet_nonempty_of_isBounded hd hθ0 hθ1 hF
      have hmetric_le : ∀ s ∈ upperIntermediateDimSet θ F,
          Metric.upperIntermediateDim θ F ≤ ENNReal.ofReal s := by
        intro s hs
        rw [mem_upperIntermediateDimSet_iff] at hs
        let s_nn : ℝ≥0 := ⟨s, hs.1⟩
        have hs_coe : (s_nn : ℝ) = s := rfl
        have hmetric : Metric.upperIntermediateDim θ F ≤ (s_nn : ℝ≥0∞) := by
          rw [Metric.upperIntermediateDim_euclidean_eq_iInf_indexed_diam hd hF ⟨hθ0, hθ1⟩]
          refine iInf₂_le s_nn fun ε hε ↦ ?_
          obtain ⟨δ₀, hδ₀, hcov⟩ := hs.2 ε hε
          refine ⟨δ₀, hδ₀, fun δ hδ_pos hδ_le ↦ ?_⟩
          obtain ⟨I, U, hU_cov, hU_summ, hU_sum⟩ := hcov δ hδ_pos hδ_le
          rw [isIntermediateCover_iff] at hU_cov
          refine ⟨I, U, hU_cov.2.1, fun i ↦ ?_, ?_, ?_⟩
          · have hi := (hU_cov.2.2 i).2
            rwa [lowerDiamBound_of_pos hθ0] at hi
          · simpa [hs_coe] using hU_summ
          · simpa [coverDiamSum_def, hs_coe] using hU_sum
        rw [ENNReal.ofReal_eq_coe_nnreal hs.1]
        exact hmetric
      have hne_top : Metric.upperIntermediateDim θ F ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hmetric_le hne.some hne.some_mem)
      rw [← ENNReal.ofReal_toReal hne_top, upperIntermediateDim_def]
      refine ENNReal.ofReal_le_ofReal (le_csInf hne fun s hs ↦ ?_)
      exact ENNReal.toReal_le_of_le_ofReal (mem_upperIntermediateDimSet_iff.mp hs).1
        (hmetric_le s hs)

/-- For `θ ≤ 1` and any bounded set `F ⊆ ℝ^d`, `\overline{\dim}_\theta F \le d`. -/
theorem upperIntermediateDim_le_of_isBounded {d : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : Bornology.IsBounded F) :
    Metric.upperIntermediateDim θ F ≤ (d : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := exists_hasBoxScaling_dim_of_isBounded hF
  exact (Metric.upperIntermediateDim_le_upperBoxDim hθ1 F).trans
    (by simpa using Metric.upperBoxDim_le_of_hasBoxScaling hC)

/-- **Section 2 Dimension Chain for Compact Sets** (Section 2, line 185): for any compact subset
`F ⊆ ℝ^d` and `θ ≤ 1`,
`0 ≤ \dim_L F ≤ \dim_H F ≤ \underline{\dim}_\theta F ≤ \overline{\dim}_\theta F ≤ d`. -/
theorem dimension_chain_of_isCompact {d : ℕ} {θ : ℝ} (hθ1 : θ ≤ 1)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : IsCompact F) :
    0 ≤ Metric.lowerDim F ∧
      Metric.lowerDim F ≤ dimH F ∧
      dimH F ≤ Metric.lowerIntermediateDim θ F ∧
      Metric.lowerIntermediateDim θ F ≤ Metric.upperIntermediateDim θ F ∧
      Metric.upperIntermediateDim θ F ≤ (d : ℝ≥0∞) := by
  refine ⟨zero_le, ?_, Metric.dimH_le_lowerIntermediateDim θ F,
    Metric.lowerIntermediateDim_le_upperIntermediateDim θ F,
    upperIntermediateDim_le_of_isBounded hθ1 hF.isBounded⟩
  simpa only [Set.univ_inter] using
    (EuclideanSchmidtGame.isWinningOn_univ (K := F)).lowerDim_le_dimH_inter hF.isClosed

/-- At `θ = 0`, every countable set `F ⊆ ℝ^d` (including bounded countable non-compact sets such
as `ℚ ∩ [0, 1]`) has zero lower and upper `0`-intermediate dimensions. -/
theorem intermediateDims_zero_eq_zero_of_countable {d : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} (hcnt : F.Countable) :
    Metric.lowerIntermediateDim 0 F = 0 ∧ Metric.upperIntermediateDim 0 F = 0 := by
  rw [Metric.lowerIntermediateDim_zero, Metric.upperIntermediateDim_zero]
  exact ⟨hcnt.dimH_zero, hcnt.dimH_zero⟩

/-- **Sensitivity of Lower Dimension to Isolated Points** (Section 2, line 187): if `F ⊆ ℝ^d` has
an isolated point `x ∈ F` (i.e., `B(x, r₀) ∩ F = {x}` for some `r₀ > 0`), then `\dim_L F = 0`. -/
theorem lowerDim_eq_zero_of_hasIsolatedPoint {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ F) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hiso : Metric.ball x r₀ ∩ F = {x}) :
    Metric.lowerDim F = 0 := by
  refine le_antisymm ?_ zero_le
  rw [Metric.lowerDim_def]
  refine iSup₂_le fun s ⟨c, _, hc, hscale⟩ ↦ ?_
  by_contra! hs_pos
  have hs : 0 < s := by exact_mod_cast hs_pos
  let ρ : ℝ≥0 := Real.toNNReal (min (r₀ / 2) (1 / 2))
  have hρ_real_pos : 0 < min (r₀ / 2) (1 / 2) := lt_min (half_pos hr₀) (by norm_num)
  have hρ0 : 0 < ρ := Real.toNNReal_pos.mpr hρ_real_pos
  have hρ1 : ρ < 1 := by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hρ_real_pos.le, NNReal.coe_one]
    exact (min_le_right _ _).trans_lt (by norm_num)
  have hρ_lt_r₀ : (ρ : ℝ) < r₀ := by
    rw [Real.coe_toNNReal _ hρ_real_pos.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hinter : F ∩ Metric.ball x (ρ : ℝ) = {x} := by
    ext y; constructor
    · rintro ⟨hyF, hyB⟩
      have hy_r₀ : y ∈ Metric.ball x r₀ ∩ F := ⟨Metric.ball_subset_ball hρ_lt_r₀.le hyB, hyF⟩
      rwa [hiso] at hy_r₀
    · rintro rfl; exact ⟨hx, Metric.mem_ball_self (NNReal.coe_pos.mpr hρ0)⟩
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (NNReal.coe_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually_gt_atTop (1 / (c : ℝ)))
  let n : ℕ := max N 2
  let ε : ℝ≥0 := (n : ℝ≥0)⁻¹
  have hε0 : 0 < ε := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hε1 : ε < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hbound := hscale hx hε0 hε1 hρ0 hρ1
  rw [hinter] at hbound
  have hcov1 : (Metric.externalCoveringNumber (ε * ρ) ({x} : Set _) : ℝ≥0∞) ≤ 1 := by
    have hle : Metric.externalCoveringNumber (ε * ρ) ({x} : Set _) ≤ 1 :=
      (Metric.externalCoveringNumber_le_coveringNumber _ _).trans_eq
        (Metric.coveringNumber_singleton _ x)
    simpa only [ENat.toENNReal_one] using ENat.toENNReal_mono hle
  have hcomb := hbound.trans hcov1
  rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, inv_inv] at hcomb
  push_cast at hcomb
  have hgt : (1 : ℝ) < (c : ℝ) * (n : ℝ) ^ (s : ℝ) :=
    (div_lt_iff₀' (NNReal.coe_pos.mpr hc)).mp (hN n (le_max_left N 2))
  linarith

/-! ### Section 3: Dyadic Dimension vs. Lower Dimension -/

/-- Any level-`k` dyadic cube `dyadicCubeSet k (dyadicCoord k x)` is contained in the open ball
`Metric.ball x ρ` whenever `\sqrt{d} 2^{-k} < ρ`. -/
private lemma dyadicCubeSet_dyadicCoord_subset_ball {d : ℕ} (k : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) {ρ : ℝ} (hρ : Real.sqrt d * (2 : ℝ) ^ (-(k : ℤ)) < ρ) :
    dyadicCubeSet k (dyadicCoord k x) ⊆ Metric.ball x ρ := by
  intro y hy
  rw [Metric.mem_ball]
  have hsub := dyadicCubeSet_subset_closedAxisCube k (dyadicCoord k x) le_rfl
  exact (dist_le_of_mem_closedAxisCube (by positivity) (hsub hy)
    (hsub (mem_dyadicCubeSet_dyadicCoord k x))).trans_lt hρ

/-- Recursive finite tree of active dyadic descendants of a level-`k` cube `m₀` at depth `j`. -/
private noncomputable def activeDescendantTree {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d)))
    (k : ℕ) (m₀ : Fin d → ℤ) : ℕ → Finset (Fin d → ℤ)
  | 0 => {m₀}
  | j + 1 => (activeDescendantTree E k m₀ j).biUnion (activeChildrenFinset E (k + j))

/-- Every cube in `activeDescendantTree E k m₀ j` is an active cube at level `k + j` contained in
`dyadicCubeSet k m₀`. -/
private lemma activeDescendantTree_spec {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) {k : ℕ} {m₀ : Fin d → ℤ}
    (hm₀ : m₀ ∈ activeDyadicCubes E k) :
    ∀ j : ℕ, ∀ m ∈ activeDescendantTree E k m₀ j,
      m ∈ activeDyadicCubes E (k + j) ∧ dyadicCubeSet (k + j) m ⊆ dyadicCubeSet k m₀
  | 0, m, hm => by
    rw [activeDescendantTree, Finset.mem_singleton] at hm
    subst hm; exact ⟨hm₀, Subset.rfl⟩
  | j + 1, m, hm => by
    rw [activeDescendantTree, Finset.mem_biUnion] at hm
    rcases hm with ⟨p, hp, hmp⟩
    obtain ⟨_, hp_sub⟩ := activeDescendantTree_spec hE hm₀ j p hp
    rw [mem_activeChildrenFinset_iff] at hmp
    refine ⟨(mem_activeDyadicCubes_iff hE).mpr hmp.2, ?_⟩
    have hchild_sub : dyadicCubeSet (k + j + 1) m ⊆ dyadicCubeSet (k + j) p := by
      rw [dyadicCubeSet_subset_iff_dyadicAncestor_eq (Nat.le_succ (k + j))]
      simpa using mem_dyadicChildren_iff.mp hmp.1
    exact hchild_sub.trans hp_sub

/-- Lower bound on the cardinality of `activeDescendantTree E k m₀ j` when
`dyadicMinBranching E n ≥ 2^s` for all `n ≥ k`. -/
private lemma card_activeDescendantTree_ge {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : Bornology.IsBounded E) {k : ℕ} {m₀ : Fin d → ℤ}
    (hm₀ : m₀ ∈ activeDyadicCubes E k) {s : ℝ}
    (hbranch : ∀ n : ℕ, k ≤ n → (2 : ℝ) ^ s ≤ (dyadicMinBranching E n : ℝ)) :
    ∀ j : ℕ, ((2 : ℝ) ^ s) ^ j ≤ ((activeDescendantTree E k m₀ j).card : ℝ)
  | 0 => by simp [activeDescendantTree]
  | j + 1 => by
    have hdisj : Set.PairwiseDisjoint (activeDescendantTree E k m₀ j : Set (Fin d → ℤ))
        (activeChildrenFinset E (k + j)) := by
      intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ hne ?_
      have h1 := mem_dyadicChildren_iff.mp (mem_activeChildrenFinset_iff.mp hm₁).1
      have h2 := mem_dyadicChildren_iff.mp (mem_activeChildrenFinset_iff.mp hm₂).1
      exact h1.symm.trans h2
    have hcard_eq : (activeDescendantTree E k m₀ (j + 1)).card =
        ∑ p ∈ activeDescendantTree E k m₀ j, activeChildCount E (k + j) p := by
      rw [activeDescendantTree, Finset.card_biUnion hdisj]
      exact Finset.sum_congr rfl fun p _ ↦ (activeChildCount_def E (k + j) p).symm
    have hstep : ∀ p ∈ activeDescendantTree E k m₀ j,
        (2 : ℝ) ^ s ≤ (activeChildCount E (k + j) p : ℝ) := fun p hp ↦ by
      have hp_act := (activeDescendantTree_spec hE hm₀ j p hp).1
      exact (hbranch (k + j) (Nat.le_add_right k j)).trans
        (by exact_mod_cast dyadicMinBranching_le_activeChildCount hp_act)
    calc
      ((2 : ℝ) ^ s) ^ (j + 1) = ((2 : ℝ) ^ s) ^ j * (2 : ℝ) ^ s := pow_succ _ j
      _ ≤ ((activeDescendantTree E k m₀ j).card : ℝ) * (2 : ℝ) ^ s :=
        mul_le_mul_of_nonneg_right (card_activeDescendantTree_ge hE hm₀ hbranch j) (by positivity)
      _ = ∑ _p ∈ activeDescendantTree E k m₀ j, (2 : ℝ) ^ s := by simp
      _ ≤ ∑ p ∈ activeDescendantTree E k m₀ j, (activeChildCount E (k + j) p : ℝ) :=
        Finset.sum_le_sum hstep
      _ = ((activeDescendantTree E k m₀ (j + 1)).card : ℝ) := by exact_mod_cast hcard_eq.symm

/-- **Section 3 Dyadic Dimension vs. Lower Dimension** (Section 3, lines 397–400): for every
compact set `E ⊆ ℝ^d`, `\mathcal{D}(E) \le \dim_L E`. -/
theorem dyadicDim_le_lowerDim {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} (hE : IsCompact E) :
    ENNReal.ofReal (dyadicDim E) ≤ Metric.lowerDim E := by
  by_cases hpos : dyadicDim E ≤ 0
  · simp [ENNReal.ofReal_eq_zero.mpr hpos]
  push Not at hpos
  have hne : E.Nonempty := by
    rcases E.eq_empty_or_nonempty with rfl | hne
    · have h0 : ∀ n : ℕ, dyadicMinBranching (∅ : Set (EuclideanSpace ℝ (Fin d))) n = 0 := fun n ↦ by
        have hem : activeDyadicCubes (∅ : Set (EuclideanSpace ℝ (Fin d))) n = ∅ := by
          ext m; simp [mem_activeDyadicCubes_iff Bornology.isBounded_empty]
        simp [dyadicMinBranching_def, hem]
      have hdim0 : dyadicDim (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
        simp [dyadicDim_def, h0, liminf_const]
      linarith
    · exact hne
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ Real.log (dyadicMinBranching E n : ℝ) / Real.log 2) := by
    refine isBoundedUnder_of ⟨0, fun n ↦ ?_⟩
    have h1 := (dyadicMinBranching_pos_and_le hE.isBounded hne n).1
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast h1)) (Real.log_nonneg (by norm_num))
  have hd : 0 < d := by
    by_contra! hd0
    obtain rfl : d = 0 := Nat.le_zero.mp hd0
    have hle1 : ∀ n : ℕ, Real.log (dyadicMinBranching E n : ℝ) / Real.log 2 ≤ 0 := fun n ↦ by
      have h1 := dyadicMinBranching_pos_and_le hE.isBounded hne n
      have heq1 : dyadicMinBranching E n = 1 := by omega
      simp [heq1]
    have hdim_le0 : dyadicDim E ≤ 0 := by
      rw [dyadicDim_def]
      exact liminf_le_of_frequently_le
        (Filter.Eventually.frequently (Filter.Eventually.of_forall hle1)) hbdd_below
    linarith
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  suffices hforall : ∀ s : ℝ, 0 < s → s < dyadicDim E → ENNReal.ofReal s ≤ Metric.lowerDim E by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_real : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    by_cases hlt : (ε : ℝ) < dyadicDim E
    · have h1 := hforall (dyadicDim E - (ε : ℝ)) (sub_pos.mpr hlt) (by linarith)
      calc
        ENNReal.ofReal (dyadicDim E)
          = ENNReal.ofReal (dyadicDim E - (ε : ℝ)) + ENNReal.ofReal (ε : ℝ) := by
          rw [← ENNReal.ofReal_add (sub_nonneg.mpr hlt.le) ε.coe_nonneg, sub_add_cancel]
        _ ≤ Metric.lowerDim E + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add_left h1 _
    · push Not at hlt
      exact (ENNReal.ofReal_le_ofReal hlt).trans
        (by rw [ENNReal.ofReal_coe_nnreal]; exact le_add_self)
  intro s hs0 hs_lt
  rw [dyadicDim_def] at hs_lt
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hs_lt hbdd_below)
  have hbranch : ∀ n : ℕ, N₀ ≤ n → (2 : ℝ) ^ s ≤ (dyadicMinBranching E n : ℝ) := fun n hn ↦ by
    have hlt : s < Real.log (dyadicMinBranching E n : ℝ) / Real.log 2 := hN₀ n hn
    have hpos_n := (dyadicMinBranching_pos_and_le hE.isBounded hne n).1
    rw [lt_div_iff₀ (Real.log_pos (by norm_num))] at hlt
    rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
    exact (Real.exp_lt_exp.mpr hlt).le.trans_eq (Real.exp_log (by exact_mod_cast hpos_n))
  let ρ₀ : ℝ≥0 := Real.toNNReal (Real.sqrt d * (2 : ℝ) ^ (-(N₀ : ℤ)))
  have hρ₀_pos : 0 < ρ₀ := Real.toNNReal_pos.mpr (by positivity)
  rw [Metric.lowerDim_eq_iSup_scaleCutoff hρ₀_pos E]
  let s_nn : ℝ≥0 := ⟨s, hs0.le⟩
  let c : ℝ≥0 := Real.toNNReal ((5 ^ d : ℝ)⁻¹ * (4 * Real.sqrt d) ^ (-s))
  have hc_pos : 0 < c := Real.toNNReal_pos.mpr (by positivity)
  rw [ENNReal.ofReal_eq_coe_nnreal hs0.le]
  refine le_iSup₂_of_le s_nn ⟨c, hne, hc_pos, fun x hx ε ρ hε0 _ hρ0 hρ_lt ↦ ?_⟩ le_rfl
  have hρ_real_lt : (ρ : ℝ) < Real.sqrt d * (2 : ℝ) ^ (-(N₀ : ℤ)) := by
    have h1 := NNReal.coe_lt_coe.mpr hρ_lt
    rwa [Real.coe_toNNReal _ (by positivity)] at h1
  have hρ_real_pos : 0 < (ρ : ℝ) := NNReal.coe_pos.mpr hρ0
  have hε_real_pos : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε0
  let u : ℝ := Real.log (Real.sqrt d / (ρ : ℝ)) / Real.log 2
  have hu_gt : (N₀ : ℝ) < u := by
    dsimp only [u]; rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
    have hdiv : (2 : ℝ) ^ (N₀ : ℤ) < Real.sqrt d / (ρ : ℝ) := by
      rw [lt_div_iff₀ hρ_real_pos]
      have hmul := mul_lt_mul_of_pos_left hρ_real_lt
        (show (0 : ℝ) < (2 : ℝ) ^ (N₀ : ℤ) by positivity)
      have hcancel :
          (2 : ℝ) ^ (N₀ : ℤ) * (Real.sqrt d * (2 : ℝ) ^ (-(N₀ : ℤ))) = Real.sqrt d := by
        rw [mul_left_comm, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, mul_one]
      rwa [hcancel] at hmul
    calc
      (N₀ : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (N₀ : ℤ)) := by rw [Real.log_zpow]; norm_cast
      _ < Real.log (Real.sqrt d / (ρ : ℝ)) := Real.log_lt_log (by positivity) hdiv
  have hu_pos : 0 < u := (Nat.cast_nonneg N₀).trans_lt hu_gt
  let k : ℕ := ⌊u⌋₊ + 1
  have hk_ge_N₀ : N₀ ≤ k := Nat.le_succ_of_le (Nat.le_floor hu_gt.le)
  have hu_lt_k : u < (k : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one u
  have hk_le_u : (k : ℝ) ≤ u + 1 := by dsimp only [k]; push_cast; linarith [Nat.floor_le hu_pos.le]
  have h2u : (2 : ℝ) ^ u = Real.sqrt d / (ρ : ℝ) := by
    dsimp only [u]
    rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
      Real.exp_log (div_pos hsqrt_pos hρ_real_pos)]
  have hk_ball : Real.sqrt d * (2 : ℝ) ^ (-(k : ℤ)) < (ρ : ℝ) := by
    have hlt : Real.sqrt d / (ρ : ℝ) < (2 : ℝ) ^ (k : ℤ) := by
      rw [← h2u, ← Real.rpow_intCast]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by exact_mod_cast hu_lt_k)
    rw [div_lt_iff₀ hρ_real_pos] at hlt
    rw [zpow_neg, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]; linarith
  have hρ_le_k : (ρ : ℝ) ≤ 2 * Real.sqrt d * (2 : ℝ) ^ (-(k : ℤ)) := by
    have hle : (2 : ℝ) ^ (k : ℤ) ≤ 2 * (Real.sqrt d / (ρ : ℝ)) := by
      rw [← h2u, ← Real.rpow_intCast]
      calc
        (2 : ℝ) ^ ((k : ℤ) : ℝ) ≤ (2 : ℝ) ^ (u + 1) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast hk_le_u)
        _ = 2 * (2 : ℝ) ^ u := by rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
    rw [zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hle hρ_real_pos.le
    have hcancel : 2 * (Real.sqrt d / (ρ : ℝ)) * (ρ : ℝ) = 2 * Real.sqrt d := by
      rw [mul_assoc, div_mul_cancel₀ _ hρ_real_pos.ne']
    linarith
  let m₀ : Fin d → ℤ := dyadicCoord k x
  have hm₀_act : m₀ ∈ activeDyadicCubes E k :=
    (mem_activeDyadicCubes_iff hE.isBounded).mpr ⟨x, hx, mem_dyadicCubeSet_dyadicCoord k x⟩
  have hm₀_sub : dyadicCubeSet k m₀ ⊆ Metric.ball x (ρ : ℝ) :=
    dyadicCubeSet_dyadicCoord_subset_ball k x hk_ball
  let v : ℝ := Real.log ((2 : ℝ) ^ (-(k : ℤ)) / ((ε * ρ : ℝ≥0) : ℝ)) / Real.log 2
  let j : ℕ := ⌊v⌋₊
  have h2v : (2 : ℝ) ^ v = (2 : ℝ) ^ (-(k : ℤ)) / ((ε * ρ : ℝ≥0) : ℝ) := by
    dsimp only [v]
    rw [Real.rpow_def_of_pos zero_lt_two, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
      Real.exp_log (by positivity)]
  have hj_scale : ((ε * ρ : ℝ≥0) : ℝ) ≤ (2 : ℝ) ^ (-((k + j : ℕ) : ℤ)) ∨ j = 0 := by
    by_cases hv : 0 ≤ v
    · left
      have hpow_le : (2 : ℝ) ^ (j : ℤ) ≤ (2 : ℝ) ^ (-(k : ℤ)) / ((ε * ρ : ℝ≥0) : ℝ) := by
        rw [← h2v, ← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Nat.floor_le hv)
      rw [le_div_iff₀ (by positivity)] at hpow_le
      have hadd : (-((k + j : ℕ) : ℤ)) = -(k : ℤ) - (j : ℤ) := by omega
      rw [hadd, zpow_sub₀ (by norm_num), le_div_iff₀ (by positivity)]; linarith
    · exact Or.inr (Nat.floor_of_nonpos (le_of_not_ge hv))
  have h2j_ge : (4 * Real.sqrt d) ^ (-s) * (ε : ℝ)⁻¹ ^ s ≤ ((2 : ℝ) ^ s) ^ j := by
    have hv_lt : v < (j : ℝ) + 1 := Nat.lt_floor_add_one v
    have hbase : (4 * Real.sqrt d)⁻¹ * (ε : ℝ)⁻¹ ≤ (2 : ℝ) ^ (j : ℝ) := by
      have h1 : (2 * Real.sqrt d)⁻¹ * (ε : ℝ)⁻¹ ≤ (2 : ℝ) ^ v := by
        rw [h2v, NNReal.coe_mul, ← mul_inv, le_div_iff₀ (by positivity),
          inv_mul_le_iff₀ (by positivity)]
        calc
          (ε : ℝ) * (ρ : ℝ) ≤ (ε : ℝ) * (2 * Real.sqrt d * (2 : ℝ) ^ (-(k : ℤ))) :=
            mul_le_mul_of_nonneg_left hρ_le_k hε_real_pos.le
          _ = (2 * Real.sqrt d * (ε : ℝ)) * (2 : ℝ) ^ (-(k : ℤ)) := by ring
      have h2 : (2 : ℝ) ^ v < 2 * (2 : ℝ) ^ (j : ℝ) := by
        calc
          (2 : ℝ) ^ v < (2 : ℝ) ^ ((j : ℝ) + 1) :=
            Real.rpow_lt_rpow_of_exponent_lt one_lt_two hv_lt
          _ = 2 * (2 : ℝ) ^ (j : ℝ) := by rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm]
      have h4 : (4 * Real.sqrt d)⁻¹ * (ε : ℝ)⁻¹ =
          ((2 * Real.sqrt d)⁻¹ * (ε : ℝ)⁻¹) / 2 := by ring
      rw [h4, div_le_iff₀' zero_lt_two]; exact h1.trans h2.le
    calc
      (4 * Real.sqrt d) ^ (-s) * (ε : ℝ)⁻¹ ^ s = ((4 * Real.sqrt d)⁻¹ * (ε : ℝ)⁻¹) ^ s := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
          ← Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ ((2 : ℝ) ^ (j : ℝ)) ^ s := Real.rpow_le_rpow (by positivity) hbase hs0.le
      _ = ((2 : ℝ) ^ s) ^ j := by
        rw [← Real.rpow_mul zero_le_two, mul_comm, Real.rpow_mul zero_le_two, Real.rpow_natCast]
  have hcov_bound : ∀ C : Set (EuclideanSpace ℝ (Fin d)),
      Metric.IsCover (ε * ρ) (E ∩ Metric.ball x (ρ : ℝ)) C →
      ↑(c * ε⁻¹ ^ (s_nn : ℝ)) ≤ (C.encard : ℝ≥0∞) := by
    intro C hC
    by_cases hC_fin : C.Finite
    · rw [hC_fin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.coe_natCast,
        ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast; rw [Real.coe_toNNReal _ (by positivity)]
      rcases hj_scale with hj_le | hj0
      · have htree_le : (activeDescendantTree E k m₀ j).card ≤
            hC_fin.toFinset.card * 5 ^ d := by
          have hsub : activeDescendantTree E k m₀ j ⊆
              hC_fin.toFinset.biUnion (nearbyDyadicCubes (k + j)) := by
            intro m hm
            obtain ⟨hm_act, hm_sub⟩ := activeDescendantTree_spec hE.isBounded hm₀_act j m hm
            obtain ⟨p, hpE, hpm⟩ := (mem_activeDyadicCubes_iff hE.isBounded).mp hm_act
            rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC
            rcases mem_iUnion₂.mp (hC ⟨hpE, hm₀_sub (hm_sub hpm)⟩) with ⟨z, hzC, hpz⟩
            have hp_ball : p ∈ Metric.ball z (2 * ((ε * ρ : ℝ≥0) : ℝ)) :=
              Metric.closedBall_subset_ball
                (by linarith [show (0 : ℝ) < ((ε * ρ : ℝ≥0) : ℝ) by positivity]) hpz
            have h2_le : 2 * ((ε * ρ : ℝ≥0) : ℝ) ≤ 2 * (2 : ℝ) ^ (-((k + j : ℕ) : ℤ)) :=
              mul_le_mul_of_nonneg_left hj_le zero_le_two
            rcases mem_iUnion₂.mp
              (ball_subset_biUnion_nearbyDyadicCubes (k + j) z h2_le hp_ball) with
              ⟨m', hm'_near, hpm'⟩
            have hmm' : m = m' :=
              (mem_dyadicCubeSet_iff.mp hpm).symm.trans (mem_dyadicCubeSet_iff.mp hpm')
            subst hmm'
            exact Finset.mem_biUnion.mpr ⟨z, hC_fin.mem_toFinset.mpr hzC, hm'_near⟩
          calc
            (activeDescendantTree E k m₀ j).card
              ≤ (hC_fin.toFinset.biUnion (nearbyDyadicCubes (k + j))).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ z ∈ hC_fin.toFinset, (nearbyDyadicCubes (k + j) z).card :=
              Finset.card_biUnion_le
            _ = hC_fin.toFinset.card * 5 ^ d := by simp [card_nearbyDyadicCubes]
        have htree_ge := card_activeDescendantTree_ge hE.isBounded hm₀_act
          (fun n hn ↦ hbranch n (hk_ge_N₀.trans hn)) j
        have hcomb : (4 * Real.sqrt d) ^ (-s) * (ε : ℝ)⁻¹ ^ s ≤
            (hC_fin.toFinset.card : ℝ) * (5 ^ d : ℝ) :=
          (h2j_ge.trans htree_ge).trans (by exact_mod_cast htree_le)
        change ((5 ^ d : ℝ)⁻¹ * (4 * Real.sqrt d) ^ (-s)) * (ε : ℝ)⁻¹ ^ s ≤
          (hC_fin.toFinset.card : ℝ)
        rw [mul_assoc, inv_mul_le_iff₀ (by positivity), mul_comm (5 ^ d : ℝ)]
        exact hcomb
      · rw [hj0, pow_zero] at h2j_ge
        have hC_pos : 1 ≤ hC_fin.toFinset.card := by
          rw [Finset.one_le_card]; rw [Metric.isCover_iff_subset_iUnion_closedBall] at hC
          rcases mem_iUnion₂.mp (hC ⟨hx, Metric.mem_ball_self hρ_real_pos⟩) with ⟨z, hzC, _⟩
          exact ⟨z, hC_fin.mem_toFinset.mpr hzC⟩
        have h5 : (5 ^ d : ℝ)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_pow d 5 (by norm_num))
        change ((5 ^ d : ℝ)⁻¹ * (4 * Real.sqrt d) ^ (-s)) * (ε : ℝ)⁻¹ ^ s ≤
          (hC_fin.toFinset.card : ℝ)
        calc
          ((5 ^ d : ℝ)⁻¹ * (4 * Real.sqrt d) ^ (-s)) * (ε : ℝ)⁻¹ ^ s
            ≤ 1 * ((4 * Real.sqrt d) ^ (-s) * (ε : ℝ)⁻¹ ^ s) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h5 (by positivity)
          _ ≤ 1 := by linarith
          _ ≤ (hC_fin.toFinset.card : ℝ) := by exact_mod_cast hC_pos
    · rw [Set.Infinite.encard_eq hC_fin]; exact le_top
  by_cases htop : Metric.externalCoveringNumber (ε * ρ) (E ∩ Metric.ball x (ρ : ℝ)) = ⊤
  · rw [htop, ENat.toENNReal_top]; exact le_top
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
    have hlt_succ : Metric.externalCoveringNumber (ε * ρ) (E ∩ Metric.ball x (ρ : ℝ)) <
        ((n + 1 : ℕ) : ℕ∞) := hn ▸ by exact_mod_cast Nat.lt_succ_self n
    simp only [Metric.externalCoveringNumber, iInf_lt_iff] at hlt_succ
    rcases hlt_succ with ⟨C, hC, hC_lt⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hC_lt.ne_top
    rw [← hm] at hC_lt
    have hC_lt' : m < n + 1 := by exact_mod_cast hC_lt
    have hmn : (C.encard : ℝ≥0∞) ≤
        (Metric.externalCoveringNumber (ε * ρ) (E ∩ Metric.ball x (ρ : ℝ)) : ℝ≥0∞) := by
      rw [← hm, ← hn]; exact_mod_cast Nat.le_of_lt_succ hC_lt'
    exact (hcov_bound C hC).trans hmn

/-- In dimension `d = 1`, for any real number `a : ℝ` and any `N : ℕ`, there exists `n ≥ N` such
that `⌊a / 2^{-(n+1)}⌋ = 2 * ⌊a / 2^{-n}⌋`. -/
private lemma exists_dyadic_left_child_step (a : ℝ) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧
      ⌊a / (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))⌋ = 2 * ⌊a / (2 : ℝ) ^ (-(n : ℤ))⌋ := by
  by_contra! h
  let U : ℕ → ℝ := fun n ↦ ((⌊a / (2 : ℝ) ^ (-(n : ℤ))⌋ : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℤ))
  have hstep : ∀ n : ℕ, N ≤ n →
      ⌊a / (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))⌋ = 2 * ⌊a / (2 : ℝ) ^ (-(n : ℤ))⌋ + 1 := fun n hn ↦ by
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ a)
    have hanc : dyadicCoord n x 0 = dyadicCoord (n + 1) x 0 / 2 := by
      have h1 := congrFun (dyadicCoord_sub (Nat.le_add_left 1 n) x) 0
      rw [Nat.add_sub_cancel] at h1; simpa using h1
    simp only [dyadicCoord_apply] at hanc
    change ⌊a / (2 : ℝ) ^ (-(n : ℤ))⌋ = ⌊a / (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))⌋ / 2 at hanc
    have hne := h n hn; omega
  have hU_eq : ∀ j : ℕ, U (N + j) = U N := by
    intro j; induction j with
    | zero => rfl
    | succ j ih =>
      have h1' : (⌊a / (2 : ℝ) ^ (-((N + j + 1 : ℕ) : ℤ))⌋ : ℝ) =
          2 * (⌊a / (2 : ℝ) ^ (-((N + j : ℕ) : ℤ))⌋ : ℝ) + 1 := by
        exact_mod_cast hstep (N + j) (Nat.le_add_right N j)
      have hpow : (2 : ℝ) ^ (-((N + j + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-((N + j : ℕ) : ℤ)) / 2 := by
        have hsub : (-((N + j + 1 : ℕ) : ℤ)) = (-((N + j : ℕ) : ℤ)) - 1 := by omega
        rw [hsub, zpow_sub₀ (by norm_num), zpow_one]
      have hadd : N + (j + 1) = N + j + 1 := by omega
      change U (N + (j + 1)) = U N
      rw [hadd]; dsimp only [U] at ih ⊢; rw [h1', hpow]; linarith
  have hUN_gt : 0 < U N - a := by
    dsimp only [U]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(N : ℤ)) := by positivity
    have hmul := (div_lt_iff₀ hpow).mp (Int.lt_floor_add_one (a / (2 : ℝ) ^ (-(N : ℤ))))
    linarith
  have hU_diff : ∀ n : ℕ, U n - a ≤ (2 : ℝ) ^ (-(n : ℤ)) := fun n ↦ by
    dsimp only [U]
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have hmul := (le_div_iff₀ hpow).mp (Int.floor_le (a / (2 : ℝ) ^ (-(n : ℤ))))
    linarith
  have htend : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (-((N + j : ℕ) : ℤ))) atTop (𝓝 0) := by
    have heq : (fun j : ℕ ↦ (2 : ℝ) ^ (-((N + j : ℕ) : ℤ))) =
        fun j : ℕ ↦ (2 : ℝ) ^ (-(N : ℤ)) * ((2 : ℝ)⁻¹ ^ j) := by
      ext j
      have hsub : (-((N + j : ℕ) : ℤ)) = -(N : ℤ) - (j : ℤ) := by omega
      rw [hsub, zpow_sub₀ (by norm_num), zpow_natCast, div_eq_mul_inv, ← inv_pow]
    rw [heq]
    have hpow_tend : Tendsto (fun j : ℕ ↦ ((2 : ℝ)⁻¹) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    simpa using Tendsto.const_mul ((2 : ℝ) ^ (-(N : ℤ))) hpow_tend
  obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hUN_gt)).exists
  have hle := hU_diff (N + j); rw [hU_eq j] at hle; linarith

/-- In dimension `d = 1`, every compact set `E ⊆ EuclideanSpace ℝ (Fin 1)` has dyadic dimension
`\mathcal{D}(E) = 0`. -/
theorem dyadicDim_eq_zero_of_isCompact_dim_one {E : Set (EuclideanSpace ℝ (Fin 1))}
    (hE : IsCompact E) :
    dyadicDim E = 0 := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have h0 : ∀ n : ℕ, dyadicMinBranching (∅ : Set (EuclideanSpace ℝ (Fin 1))) n = 0 := fun n ↦ by
      have hem : activeDyadicCubes (∅ : Set (EuclideanSpace ℝ (Fin 1))) n = ∅ := by
        ext m; simp [mem_activeDyadicCubes_iff Bornology.isBounded_empty]
      simp [dyadicMinBranching_def, hem]
    simp [dyadicDim_def, h0, liminf_const]
  · obtain ⟨x_max, hx_mem, hx_max⟩ :=
      hE.exists_isMaxOn hne (EuclideanSpace.proj 0).continuous.continuousOn
    have hnonneg : ∀ n : ℕ, 0 ≤ Real.log (dyadicMinBranching E n : ℝ) / Real.log 2 := fun n ↦ by
      have h1 := (dyadicMinBranching_pos_and_le hE.isBounded hne n).1
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h1)) (Real.log_nonneg (by norm_num))
    have hle1 : ∀ n : ℕ, Real.log (dyadicMinBranching E n : ℝ) / Real.log 2 ≤ 1 := fun n ↦ by
      have hle := (dyadicMinBranching_pos_and_le hE.isBounded hne n).2
      have hpos := (dyadicMinBranching_pos_and_le hE.isBounded hne n).1
      rw [div_le_one (Real.log_pos (by norm_num))]
      exact Real.log_le_log (by exact_mod_cast hpos) (by simpa using hle)
    have hbdd_below : IsBoundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ Real.log (dyadicMinBranching E n : ℝ) / Real.log 2) :=
      isBoundedUnder_of ⟨0, hnonneg⟩
    have hcobdd_ge : IsCoboundedUnder (· ≥ ·) atTop
        (fun n : ℕ ↦ Real.log (dyadicMinBranching E n : ℝ) / Real.log 2) :=
      isCoboundedUnder_ge_of_le atTop hle1
    have hfreq : ∃ᶠ n in atTop,
        Real.log (dyadicMinBranching E n : ℝ) / Real.log 2 ≤ 0 := by
      rw [Filter.frequently_atTop]; intro N
      obtain ⟨n, hnN, hleft⟩ := exists_dyadic_left_child_step (x_max 0) N
      refine ⟨n, hnN, ?_⟩
      let m_n : Fin 1 → ℤ := dyadicCoord n x_max
      have hm_act : m_n ∈ activeDyadicCubes E n :=
        (mem_activeDyadicCubes_iff hE.isBounded).mpr
          ⟨x_max, hx_mem, mem_dyadicCubeSet_dyadicCoord n x_max⟩
      have hchild_sub : activeChildrenFinset E n m_n ⊆ {dyadicCoord (n + 1) x_max} := by
        intro m' hm'
        rw [Finset.mem_singleton]; rw [mem_activeChildrenFinset_iff] at hm'
        obtain ⟨hchild, y, hyE, hym'⟩ := hm'
        have hi : m' 0 ∈ Finset.Icc (2 * m_n 0) (2 * m_n 0 + 1) := by
          rw [dyadicChildren_def, Fintype.mem_piFinset] at hchild; exact hchild 0
        rw [Finset.mem_Icc] at hi
        have hy_coord : m' 0 ≤ dyadicCoord (n + 1) x_max 0 := by
          rw [← mem_dyadicCubeSet_iff.mp hym', dyadicCoord_apply, dyadicCoord_apply]
          exact Int.floor_le_floor (div_le_div_of_nonneg_right (hx_max hyE) (by positivity))
        have hleft' : dyadicCoord (n + 1) x_max 0 = 2 * m_n 0 := by
          simpa [m_n, dyadicCoord_apply] using hleft
        have hm'0 : m' 0 = dyadicCoord (n + 1) x_max 0 := by omega
        ext i; rw [Subsingleton.elim i 0, hm'0]
      have hcount_le1 : activeChildCount E n m_n ≤ 1 := by
        rw [activeChildCount_def]
        exact (Finset.card_le_card hchild_sub).trans_eq
          (Finset.card_singleton (dyadicCoord (n + 1) x_max))
      have hbranch_le1 : dyadicMinBranching E n ≤ 1 :=
        (dyadicMinBranching_le_activeChildCount hm_act).trans hcount_le1
      have hbranch_pos := (dyadicMinBranching_pos_and_le hE.isBounded hne n).1
      have hbranch_eq1 : dyadicMinBranching E n = 1 := by omega
      simp [hbranch_eq1]
    rw [dyadicDim_def]
    exact le_antisymm (liminf_le_of_frequently_le hfreq hbdd_below)
      (le_liminf_of_le hcobdd_ge (Filter.Eventually.of_forall hnonneg))

/-- **Strict Separation Between Dyadic Dimension and Lower Dimension** (Section 3, line 402):
for the unit interval `[0, 1] ⊆ EuclideanSpace ℝ (Fin 1)`, `\mathcal{D}([0, 1]) = 0` whereas
`\dim_L([0, 1]) = 1`. -/
theorem dyadicDim_lt_lowerDim_unitCube_one :
    dyadicDim {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 0 ∧
      Metric.lowerDim {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Icc (0 : ℝ) 1} = 1 := by
  have hcube : {x : EuclideanSpace ℝ (Fin 1) | ∀ i, x i ∈ Icc (0 : ℝ) 1} =
      closedAxisCube (0 : Fin 1 → ℝ) 1 := by ext x; simp [closedAxisCube]
  refine ⟨?_, ?_⟩
  · rw [hcube]
    exact dyadicDim_eq_zero_of_isCompact_dim_one (isCompact_closedAxisCube 0 1)
  · simpa using Metric.lowerDim_euclideanUnitCube 1

end Papers.arxiv_2511_04302
