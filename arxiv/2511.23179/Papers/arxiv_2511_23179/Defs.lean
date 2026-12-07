module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kulbatov, Jan Lang, Cornelia
   Schneider, Jan Vybíral, "Bases of Lebesgue spaces formed by neural networks",
   arXiv:2511.23179v1, https://arxiv.org/abs/2511.23179v1, DOI:
   https://doi.org/10.1007/s00041-026-10308-5. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralBarron.CosineModes
public import PaperLib.MeasureTheory.Integral.PeriodicCube
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.Monoid

/-!
# Core Definitions for ReLU Neural-Network Bases in $L^q$

Core function systems, measures, $L^q$ embeddings, and index sets for Kulbatov, Lang, Schneider,
and Vybíral, *"Bases of Lebesgue spaces formed by neural networks"*, using canonical
`Mathlib` / `PaperLib` carriers (`unitIooMeasure`, `SpectralBarron.unitOpenCube`,
`MeasureTheory.unitCubeIco`, and `Lp ℝ q`).

## Main declarations

- `unitIooMeasure`, `mvMeasure`: canonical probability measures on $(0, 1) \subset \mathbb{R}$
  and $(0, 1)^n \subset \mathbb{R}^n$, with bridges to `Ioc`, `Ico`, `Icc`, `unitCubeIcc`,
  `unitCubeIco`, interval integrals, and `Lp` embeddings.
- `calC`, `calS`, `hatFun`: the $1$-periodic piecewise-linear sawtooth functions $\mathcal{C}$,
  $\mathcal{S}$ and the $2$-periodic hat function $S$, with integer dilates `calCDilate`,
  `calSDilate`, `hatDilate`, `hatDilate_two_mul` ($S_{2m} = \mathcal{S}_m$), and `Lp` wrappers
  `calCLp`, `calSLp`, `hatDilateLp`, `oneLp1D`.
- `sineMode`, `sineModeLp`, `tau`, `cosMode`, `sin2PiMode`: the sine orthonormal system
  $e_j(t) = \sqrt{2}\sin(j\pi t)$, Fourier sine coefficients $\tau_k$, and $1$-periodic
  trigonometric modes.
- `mvProd`, `mvHatFun`, `mvSineFun`, `mvTau`, `mvInnerCos`, `mvInnerSin`, `mvCalC`, `mvCalS`,
  and their `Lp` wrappers on `mvMeasure n`.
- `PosLex`, `R1Index`, `r1Family`, `RnIndex`, `rnFamily`, `trigInnerFamily`: the first-nonzero-
  positive ordering $\mathbf{k} +> 0$ on $\mathbb{Z}^n$ and the univariate/multivariate basis
  families $\mathcal{R}_1$, $\mathcal{R}_n$, and trigonometric inner-product systems.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_23179

noncomputable section

/-! ### 1. Univariate and Multivariate Domain Measures & $L^q$ Bridges -/

section DomainMeasures

/-- Lebesgue measure restricted to the open unit interval $(0, 1) \subset \mathbb{R}$. -/
abbrev unitIooMeasure : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

/-- Definitional expansion of `unitIooMeasure`. -/
lemma unitIooMeasure_def : unitIooMeasure = volume.restrict (Set.Ioo (0 : ℝ) 1) := rfl

/-- `unitIooMeasure` is a probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureUnitIooMeasure : IsProbabilityMeasure unitIooMeasure where
  measure_univ := by simp

/-- `unitIooMeasure` coincides with Lebesgue measure restricted to $(0, 1]$. -/
lemma unitIooMeasure_eq_Ioc : unitIooMeasure = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- `unitIooMeasure` coincides with Lebesgue measure restricted to $[0, 1)$. -/
lemma unitIooMeasure_eq_Ico : unitIooMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Ico

/-- `unitIooMeasure` coincides with Lebesgue measure restricted to $[0, 1]$. -/
lemma unitIooMeasure_eq_Icc : unitIooMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) :=
  Measure.restrict_congr_set Ioo_ae_eq_Icc

/-- Lebesgue measure restricted to $(0, 1)^n$ in `EuclideanSpace ℝ (Fin n)`. -/
abbrev mvMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.restrict (SpectralBarron.unitOpenCube n)

/-- Definitional expansion of `mvMeasure`. -/
lemma mvMeasure_def (n : ℕ) :
    mvMeasure n = volume.restrict (SpectralBarron.unitOpenCube n) := rfl

/-- The open and closed unit cubes in `EuclideanSpace ℝ (Fin n)` agree almost everywhere. -/
lemma unitOpenCube_ae_eq_unitCube (n : ℕ) :
    SpectralBarron.unitOpenCube n =ᵐ[volume] MeasureTheory.unitCubeIcc n := by
  have hsub : SpectralBarron.unitOpenCube n ⊆ MeasureTheory.unitCubeIcc n := fun _ hx ↦
    MeasureTheory.mem_unitCubeIcc_iff.mpr fun i ↦
      Set.Ioo_subset_Icc_self ((SpectralBarron.mem_unitOpenCube_iff.mp hx) i)
  rw [MeasureTheory.ae_eq_set]
  refine ⟨by simp [Set.sdiff_eq_empty.mpr hsub], ?_⟩
  rw [MeasureTheory.measure_sdiff hsub
    (SpectralBarron.isOpen_unitOpenCube n).measurableSet.nullMeasurableSet (by simp)]
  simp

/-- `mvMeasure n` agrees with Lebesgue measure restricted to $[0, 1]^n$. -/
lemma mvMeasure_eq_restrict_unitCube (n : ℕ) :
    mvMeasure n = volume.restrict (MeasureTheory.unitCubeIcc n) :=
  Measure.restrict_congr_set (unitOpenCube_ae_eq_unitCube n)

/-- `mvMeasure n` agrees with Lebesgue measure restricted to $[0, 1)^n$. -/
lemma mvMeasure_eq_restrict_unitCubeIco (n : ℕ) :
    mvMeasure n = volume.restrict (MeasureTheory.unitCubeIco n) :=
  (mvMeasure_eq_restrict_unitCube n).trans (MeasureTheory.volume_restrict_unitCubeIco_eq n).symm

/-- Interval integration on $[0, 1]$ equals Bochner integration against `unitIooMeasure`. -/
lemma intervalIntegral_eq_integral_unitIoo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitIooMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, unitIooMeasure_eq_Ioc]

private lemma memLp_of_aestronglyMeasurable_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] (q : ℝ≥0∞)
    {f : α → E} (hf : AEStronglyMeasurable f μ) (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    MemLp f q μ :=
  MemLp.of_bound hf C hC

private lemma memLp_of_continuous_bound {α E : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] [SecondCountableTopologyEither α E]
    {μ : Measure α} [IsFiniteMeasure μ]
    (q : ℝ≥0∞) {f : α → E} (hf : Continuous f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    MemLp f q μ :=
  MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Any map continuous on $[0, 1]$ belongs to `MemLp` on `unitIooMeasure`. -/
lemma memLp_unitIoo_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (q : ℝ≥0∞)
    {f : ℝ → E} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1)) : MemLp f q unitIooMeasure := by
  have hm : AEStronglyMeasurable f unitIooMeasure := by
    rw [unitIooMeasure_eq_Icc]
    exact hf.aestronglyMeasurable measurableSet_Icc
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  refine MemLp.of_bound hm C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩

/-- Any continuous map on $\mathbb{R}$ belongs to `MemLp` on `unitIooMeasure`. -/
lemma memLp_unitIoo_of_continuous {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] (q : ℝ≥0∞)
    {f : ℝ → E} (hf : Continuous f) : MemLp f q unitIooMeasure :=
  memLp_unitIoo_of_continuousOn q hf.continuousOn

/-- Any map continuous on $[0, 1]^n$ belongs to `MemLp` on `mvMeasure n`. -/
lemma memLp_mvMeasure_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {n : ℕ} (q : ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : ContinuousOn f (MeasureTheory.unitCubeIcc n)) :
    MemLp f q (mvMeasure n) := by
  have hm : AEStronglyMeasurable f (mvMeasure n) := by
    rw [mvMeasure_eq_restrict_unitCube]
    exact hf.aestronglyMeasurable (MeasureTheory.measurableSet_unitCubeIcc n)
  obtain ⟨C, hC⟩ := ((MeasureTheory.isCompact_unitCubeIcc n).image_of_continuousOn hf.norm).bddAbove
  refine MemLp.of_bound hm C ?_
  filter_upwards [ae_restrict_mem (SpectralBarron.isOpen_unitOpenCube n).measurableSet] with x hx
  exact hC ⟨x, MeasureTheory.mem_unitCubeIcc_iff.mpr fun i ↦
    Set.Ioo_subset_Icc_self ((SpectralBarron.mem_unitOpenCube_iff.mp hx) i), rfl⟩

/-- Any continuous map on `EuclideanSpace ℝ (Fin n)` belongs to `MemLp` on `mvMeasure n`. -/
lemma memLp_mvMeasure_of_continuous {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {n : ℕ} (q : ℝ≥0∞)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : Continuous f) : MemLp f q (mvMeasure n) :=
  memLp_mvMeasure_of_continuousOn q hf.continuousOn

/-- Embed a bounded continuous function on a finite measure space into `Lp ℝ q μ`. -/
def memLp_toLp_of_continuous {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopologyEither α ℝ] (μ : Measure α)
    [IsFiniteMeasure μ] (q : ℝ≥0∞)
    (f : α → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Lp ℝ q μ :=
  (memLp_of_continuous_bound q hf C fun x ↦ by simpa [Real.norm_eq_abs] using hC x).toLp f

/-- Almost-everywhere representative of `memLp_toLp_of_continuous`. -/
lemma coeFn_memLp_toLp_of_continuous {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopologyEither α ℝ] (μ : Measure α)
    [IsFiniteMeasure μ] (q : ℝ≥0∞)
    (f : α → ℝ) (hf : Continuous f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    ⇑(memLp_toLp_of_continuous μ q f hf C hC) =ᵐ[μ] f :=
  MemLp.coeFn_toLp _

/-- Embed a continuous function on $\mathbb{R}$ into `Lp ℝ q unitIooMeasure`. -/
def memLp_toLp_unitIoo (q : ℝ≥0∞) (f : ℝ → ℝ) (hf : Continuous f) : Lp ℝ q unitIooMeasure :=
  (memLp_unitIoo_of_continuous q hf).toLp f

/-- Almost-everywhere representative of `memLp_toLp_unitIoo`. -/
lemma coeFn_memLp_toLp_unitIoo (q : ℝ≥0∞) (f : ℝ → ℝ) (hf : Continuous f) :
    ⇑(memLp_toLp_unitIoo q f hf) =ᵐ[unitIooMeasure] f :=
  MemLp.coeFn_toLp _

/-- Embed a continuous function on `EuclideanSpace ℝ (Fin n)` into `Lp ℝ q (mvMeasure n)`. -/
def memLp_toLp_mvMeasure (q : ℝ≥0∞) {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous f) : Lp ℝ q (mvMeasure n) :=
  (memLp_mvMeasure_of_continuous q hf).toLp f

/-- Almost-everywhere representative of `memLp_toLp_mvMeasure`. -/
lemma coeFn_memLp_toLp_mvMeasure (q : ℝ≥0∞) {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : Continuous f) : ⇑(memLp_toLp_mvMeasure q f hf) =ᵐ[mvMeasure n] f :=
  MemLp.coeFn_toLp _

end DomainMeasures

/-! ### 2. Piecewise-Linear Periodic Functions $\mathcal{C}, \mathcal{S}, S$ and Dilates -/

section SawtoothAndHat

/-- The $1$-periodic cosine-like sawtooth function $\mathcal{C}(x) = 4|\{x\} - 1/2| - 1$. -/
def calC (x : ℝ) : ℝ := 4 * |Int.fract x - 1 / 2| - 1
/-- Definitional expansion of `calC`. -/
lemma calC_def : calC = fun x : ℝ ↦ 4 * |Int.fract x - 1 / 2| - 1 := by rfl
/-- Pointwise evaluation of `calC`. -/
@[grind =] lemma calC_apply (x : ℝ) : calC x = 4 * |Int.fract x - 1 / 2| - 1 := by rfl

/-- On $[0, 1]$, $\mathcal{C}(x) = 4|x - 1/2| - 1$. -/
lemma calC_eq_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    calC x = 4 * |x - 1 / 2| - 1 := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · simp [calC_apply]; norm_num
  · rw [calC_apply, Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

/-- $1$-periodicity of $\mathcal{C}$: $\mathcal{C}(x + k) = \mathcal{C}(x)$
for $k \in \mathbb{Z}$. -/
lemma calC_periodic (k : ℤ) (x : ℝ) : calC (x + k) = calC x := by
  simp only [calC_apply, Int.fract_add_intCast]

/-- Integer subtraction invariance of $\mathcal{C}$. -/
lemma calC_sub_int (k : ℤ) (x : ℝ) : calC (x - k) = calC x := by
  simp only [calC_apply, Int.fract_sub_intCast]

/-- Value of `calC` at $0$. -/
@[simp] lemma calC_zero : calC 0 = 1 := by simp [calC_apply]; norm_num
/-- Value of `calC` at $1$. -/
@[simp] lemma calC_one : calC 1 = 1 := by simp [calC_apply]; norm_num

/-- Half-period sign flip: $\mathcal{C}(x + 1/2) = -\mathcal{C}(x)$. -/
lemma calC_add_half (x : ℝ) : calC (x + 1 / 2) = -calC x := by
  have hred : calC (x + 1 / 2) = calC (Int.fract x + 1 / 2) := by
    have hx : x + 1 / 2 = (Int.fract x + 1 / 2) + (⌊x⌋ : ℝ) := by
      linarith [Int.floor_add_fract x]
    rw [hx, calC_periodic ⌊x⌋ (Int.fract x + 1 / 2)]
  rw [hred, calC_apply, calC_apply]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases hh : Int.fract x < 1 / 2
  · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
      abs_of_nonneg (by linarith), abs_of_neg (by linarith)]
    ring
  · have hh' : 1 / 2 ≤ Int.fract x := not_lt.mp hh
    have hfl : Int.fract (Int.fract x + 1 / 2) = Int.fract x - 1 / 2 := by
      have : Int.fract x + 1 / 2 = (Int.fract x - 1 / 2) + (1 : ℤ) := by push_cast; ring
      rw [this, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfl, abs_of_neg (by linarith), abs_of_nonneg (by linarith)]
    ring

/-- Evenness of $\mathcal{C}$: $\mathcal{C}(-x) = \mathcal{C}(x)$. -/
lemma calC_neg (x : ℝ) : calC (-x) = calC x := by
  rw [calC_apply, calC_apply]
  by_cases h0 : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h0, h0]
  · rw [Int.fract_neg h0]
    congr 2
    rw [show (1 - Int.fract x) - 1 / 2 = -(Int.fract x - 1 / 2) by ring, abs_neg]

/-- Reflection symmetry of $\mathcal{C}$ around $1/2$: $\mathcal{C}(1 - x) = \mathcal{C}(x)$. -/
lemma calC_one_sub (x : ℝ) : calC (1 - x) = calC x := by
  rw [show (1 : ℝ) - x = -x + ((1 : ℤ) : ℝ) by push_cast; ring, calC_periodic 1 (-x), calC_neg]

/-- Uniform bound $|\mathcal{C}(x)| \le 1$. -/
lemma abs_calC_le_one (x : ℝ) : |calC x| ≤ 1 := by
  rw [calC_apply]
  have habs : |Int.fract x - 1 / 2| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
  exact abs_le.mpr ⟨by linarith [abs_nonneg (Int.fract x - 1 / 2)], by linarith⟩

/-- Continuity of $\mathcal{C}$ on $\mathbb{R}$. -/
lemma continuous_calC : Continuous calC := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set k : ℤ := ⌊x₀⌋
  by_cases hx : x₀ = (k : ℝ)
  · have hnhds : Set.Ioo ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 - 4 * |x - (k : ℝ)|) x₀ :=
      (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const).abs))
        |>.continuousAt
    refine hcont.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun x hxI ↦ ?_)
    dsimp only
    rw [calC_apply]
    by_cases hkx : (k : ℝ) ≤ x
    · have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hkx, by linarith [hxI.2]⟩
      have hfr : Int.fract x = x - (k : ℝ) := by simp [Int.fract, hfl]
      rw [hfr, abs_of_neg (by linarith [hxI.2]), abs_of_nonneg (by linarith)]
      ring
    · have hkx' : x < (k : ℝ) := not_le.mp hkx
      have hfl : ⌊x⌋ = k - 1 := Int.floor_eq_iff.mpr
        ⟨by push_cast; linarith [hxI.1], by push_cast; linarith⟩
      have hfr : Int.fract x = x - ((k - 1 : ℤ) : ℝ) := by simp [Int.fract, hfl]
      have hfr' : Int.fract x = x - (k : ℝ) + 1 := by rw [hfr]; push_cast; ring
      rw [hfr', abs_of_nonneg (by linarith [hxI.1]), abs_of_neg (by linarith)]
      ring
  · have hlt : (k : ℝ) < x₀ := lt_of_le_of_ne (Int.floor_le x₀) (Ne.symm hx)
    have hnhds : Set.Ioo (k : ℝ) ((k : ℝ) + 1) ∈ 𝓝 x₀ :=
      Ioo_mem_nhds hlt (Int.lt_floor_add_one x₀)
    have hcont : ContinuousAt (fun x : ℝ ↦ 4 * |(x - (k : ℝ)) - 1 / 2| - 1) x₀ :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).sub continuous_const).abs).sub
        continuous_const).continuousAt
    refine hcont.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun x hxI ↦ ?_)
    have hfl : ⌊x⌋ = k := Int.floor_eq_iff.mpr ⟨hxI.1.le, hxI.2⟩
    have hfr : Int.fract x = x - (k : ℝ) := by simp [Int.fract, hfl]
    dsimp only
    rw [calC_apply, hfr]

/-- The $1$-periodic sine-like sawtooth function
$\mathcal{S}(x) = |2 - 4|\{x\} - 1/4|| - 1$. -/
def calS (x : ℝ) : ℝ := |2 - 4 * abs (Int.fract x - 1 / 4)| - 1
/-- Definitional expansion of `calS`. -/
lemma calS_def : calS = fun x : ℝ ↦ |2 - 4 * abs (Int.fract x - 1 / 4)| - 1 := by rfl
/-- Pointwise evaluation of `calS`. -/
@[grind =] lemma calS_apply (x : ℝ) : calS x = |2 - 4 * abs (Int.fract x - 1 / 4)| - 1 := by rfl

/-- On $[0, 1]$, $\mathcal{S}(x) = |2 - 4|x - 1/4|| - 1$. -/
lemma calS_eq_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    calS x = |2 - 4 * abs (x - 1 / 4)| - 1 := by
  rcases hx.2.eq_or_lt with rfl | hlt
  · simp [calS_apply]; norm_num
  · rw [calS_apply, Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

/-- Phase shift identity $\mathcal{S}(x) = \mathcal{C}(x - 1/4)$ for all $x \in \mathbb{R}$. -/
lemma calS_eq_calC_sub_quarter (x : ℝ) : calS x = calC (x - 1 / 4) := by
  have h1 : calS x = calS (Int.fract x) := by
    rw [calS_apply, calS_apply, Int.fract_fract]
  have h2 : calC (x - 1 / 4) = calC (Int.fract x - 1 / 4) := by
    have hx : x - 1 / 4 = (Int.fract x - 1 / 4) + (⌊x⌋ : ℝ) := by
      linarith [Int.floor_add_fract x]
    rw [hx, calC_periodic ⌊x⌋ (Int.fract x - 1 / 4)]
  rw [h1, h2, calS_apply, calC_apply, Int.fract_fract]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1' : Int.fract x < 1 := Int.fract_lt_one x
  by_cases hq : Int.fract x < 1 / 4
  · have hfr : Int.fract (Int.fract x - 1 / 4) = Int.fract x + 3 / 4 := by
      have : Int.fract x - 1 / 4 = (Int.fract x + 3 / 4) - (1 : ℤ) := by push_cast; ring
      rw [this, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hfr, abs_of_neg (show Int.fract x - 1 / 4 < 0 by linarith),
      abs_of_nonneg (show 0 ≤ 2 - 4 * -(Int.fract x - 1 / 4) by linarith),
      abs_of_nonneg (show 0 ≤ Int.fract x + 3 / 4 - 1 / 2 by linarith)]
    ring
  · have hq' : 1 / 4 ≤ Int.fract x := not_lt.mp hq
    have hfr : Int.fract (Int.fract x - 1 / 4) = Int.fract x - 1 / 4 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr, abs_of_nonneg (show 0 ≤ Int.fract x - 1 / 4 by linarith)]
    by_cases h34 : Int.fract x < 3 / 4
    · rw [abs_of_nonneg (show 0 ≤ 2 - 4 * (Int.fract x - 1 / 4) by linarith),
        abs_of_neg (show Int.fract x - 1 / 4 - 1 / 2 < 0 by linarith)]
      ring
    · have h34' : 3 / 4 ≤ Int.fract x := not_lt.mp h34
      rw [abs_of_nonpos (show 2 - 4 * (Int.fract x - 1 / 4) ≤ 0 by linarith),
        abs_of_nonneg (show 0 ≤ Int.fract x - 1 / 4 - 1 / 2 by linarith)]
      ring

/-- $1$-periodicity of $\mathcal{S}$: $\mathcal{S}(x + k) = \mathcal{S}(x)$
for $k \in \mathbb{Z}$. -/
lemma calS_periodic (k : ℤ) (x : ℝ) : calS (x + k) = calS x := by
  simp only [calS_apply, Int.fract_add_intCast]

/-- Integer subtraction invariance of $\mathcal{S}$. -/
lemma calS_sub_int (k : ℤ) (x : ℝ) : calS (x - k) = calS x := by
  simp only [calS_apply, Int.fract_sub_intCast]

/-- Half-period sign flip: $\mathcal{S}(x + 1/2) = -\mathcal{S}(x)$. -/
lemma calS_add_half (x : ℝ) : calS (x + 1 / 2) = -calS x := by
  rw [calS_eq_calC_sub_quarter, calS_eq_calC_sub_quarter,
    show x + 1 / 2 - 1 / 4 = (x - 1 / 4) + 1 / 2 by ring, calC_add_half]

/-- Antisymmetry of $\mathcal{S}$ around $1/2$: $\mathcal{S}(1 - x) = -\mathcal{S}(x)$. -/
lemma calS_one_sub (x : ℝ) : calS (1 - x) = -calS x := by
  rw [calS_eq_calC_sub_quarter, calS_eq_calC_sub_quarter,
    show 1 - x - 1 / 4 = (1 / 4 - x) + 1 / 2 by ring, calC_add_half,
    show (1 / 4 : ℝ) - x = -(x - 1 / 4) by ring, calC_neg]

/-- Oddness of $\mathcal{S}$: $\mathcal{S}(-x) = -\mathcal{S}(x)$. -/
lemma calS_neg (x : ℝ) : calS (-x) = -calS x := by
  rw [show -x = (1 - x) + ((-1 : ℤ) : ℝ) by push_cast; ring,
    calS_periodic (-1) (1 - x), calS_one_sub]

/-- Value of `calS` at $0$. -/
@[simp] lemma calS_zero : calS 0 = 0 := by simp [calS_apply]; norm_num
/-- Value of `calS` at $1$. -/
@[simp] lemma calS_one : calS 1 = 0 := by simp [calS_apply]; norm_num

/-- Uniform bound $|\mathcal{S}(x)| \le 1$. -/
lemma abs_calS_le_one (x : ℝ) : |calS x| ≤ 1 := by
  rw [calS_eq_calC_sub_quarter]; exact abs_calC_le_one _

/-- Continuity of $\mathcal{S}$ on $\mathbb{R}$. -/
lemma continuous_calS : Continuous calS := by
  rw [show calS = fun x : ℝ ↦ calC (x - 1 / 4) from funext calS_eq_calC_sub_quarter]
  exact continuous_calC.comp (continuous_id.sub continuous_const)

/-- The $2$-periodic piecewise-linear hat function $S(t) = \mathcal{S}(t / 2)$. -/
def hatFun (t : ℝ) : ℝ := calS (t / 2)
/-- Definitional expansion of `hatFun`. -/
lemma hatFun_def : hatFun = fun t : ℝ ↦ calS (t / 2) := by rfl
/-- Pointwise evaluation of `hatFun`. -/
@[grind =] lemma hatFun_apply (t : ℝ) : hatFun t = calS (t / 2) := by rfl

/-- On $[0, 1]$, $S(t) = 2t$ for $t \le 1/2$ and $S(t) = 2(1 - t)$ for $1/2 < t \le 1$. -/
lemma hatFun_eq_piecewise_zero_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    hatFun t = if t ≤ 1 / 2 then 2 * t else 2 * (1 - t) := by
  rw [hatFun_apply, calS_eq_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  split_ifs with h
  · rw [abs_of_nonpos (show t / 2 - 1 / 4 ≤ 0 by linarith),
      abs_of_nonneg (show 0 ≤ 2 - 4 * -(t / 2 - 1 / 4) by linarith [ht.1])]
    ring
  · rw [abs_of_nonneg (show 0 ≤ t / 2 - 1 / 4 by linarith),
      abs_of_nonneg (show 0 ≤ 2 - 4 * (t / 2 - 1 / 4) by linarith [ht.2])]
    ring

/-- Odd-reflection formula $S(t) = (-1)^{\lfloor t \rfloor} S(\{t\})$ for all $t \in \mathbb{R}$. -/
lemma hatFun_eq_reflect_fract (t : ℝ) :
    hatFun t = (-1 : ℝ) ^ ⌊t⌋ * hatFun (Int.fract t) := by
  rw [hatFun_apply, hatFun_apply]
  have ht : t / 2 = Int.fract t / 2 + (⌊t⌋ : ℝ) / 2 := by linarith [Int.floor_add_fract t]
  rw [ht]
  rcases Int.even_or_odd ⌊t⌋ with ⟨m, hm⟩ | ⟨m, hm⟩
  · have h2 : (⌊t⌋ : ℝ) / 2 = (m : ℝ) := by
      have : (⌊t⌋ : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : ⌊t⌋ = 2 * m)
      linarith
    have hp : (-1 : ℝ) ^ ⌊t⌋ = 1 := by
      have : ⌊t⌋ = 2 * m := by omega
      rw [this, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    rw [h2, calS_periodic m, hp, one_mul]
  · have h2 : Int.fract t / 2 + (⌊t⌋ : ℝ) / 2 = (Int.fract t / 2 + 1 / 2) + (m : ℝ) := by
      have : (⌊t⌋ : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : ⌊t⌋ = 2 * m + 1)
      linarith
    have hp : (-1 : ℝ) ^ ⌊t⌋ = -1 := by
      have : ⌊t⌋ = 2 * m + 1 := by omega
      rw [this, zpow_add₀ (by norm_num), zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one, one_mul]
    rw [h2, calS_periodic m, calS_add_half, hp, neg_one_mul]

/-- $2$-periodicity of $S$: $S(t + 2k) = S(t)$ for $k \in \mathbb{Z}$. -/
lemma hatFun_periodic_two (k : ℤ) (t : ℝ) : hatFun (t + 2 * k) = hatFun t := by
  rw [hatFun_apply, hatFun_apply, show (t + 2 * (k : ℝ)) / 2 = t / 2 + (k : ℝ) by ring,
    calS_periodic k]

/-- Half-period sign flip: $S(t + 1) = -S(t)$. -/
lemma hatFun_add_one (t : ℝ) : hatFun (t + 1) = -hatFun t := by
  rw [hatFun_apply, hatFun_apply, show (t + 1) / 2 = t / 2 + 1 / 2 by ring, calS_add_half]

/-- Oddness of $S$: $S(-t) = -S(t)$. -/
lemma hatFun_neg (t : ℝ) : hatFun (-t) = -hatFun t := by
  rw [hatFun_apply, hatFun_apply, neg_div, calS_neg]

/-- Symmetry of $S$ around $1/2$: $S(1 - t) = S(t)$. -/
lemma hatFun_one_sub (t : ℝ) : hatFun (1 - t) = hatFun t := by
  rw [show (1 : ℝ) - t = (-t) + 1 by ring, hatFun_add_one, hatFun_neg, neg_neg]

/-- Value of `hatFun` at $0$. -/
@[simp] lemma hatFun_zero : hatFun 0 = 0 := by simp [hatFun_apply]
/-- Value of `hatFun` at $1$. -/
@[simp] lemma hatFun_one : hatFun 1 = 0 := by
  rw [hatFun_eq_piecewise_zero_one ⟨zero_le_one, le_rfl⟩]; norm_num
/-- Value of `hatFun` at $1/2$. -/
lemma hatFun_half : hatFun (1 / 2) = 1 := by
  rw [hatFun_eq_piecewise_zero_one ⟨by norm_num, by norm_num⟩]; norm_num
/-- Simp-normal-form value of `hatFun` at $2^{-1}$. -/
@[simp] lemma hatFun_inv_two : hatFun (2⁻¹) = 1 := by
  rw [← one_div]; exact hatFun_half

/-- Nonnegativity of `hatFun` on $[0, 1]$. -/
lemma hatFun_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ hatFun t := by
  rw [hatFun_eq_piecewise_zero_one ht]
  split_ifs <;> linarith [ht.1, ht.2]

/-- Uniform bound $|S(t)| \le 1$. -/
lemma abs_hatFun_le_one (t : ℝ) : |hatFun t| ≤ 1 := by
  rw [hatFun_apply]; exact abs_calS_le_one _

/-- Continuity of $S$ on $\mathbb{R}$. -/
lemma continuous_hatFun : Continuous hatFun := by
  rw [show hatFun = fun t : ℝ ↦ calS (t / 2) from funext hatFun_apply]
  exact continuous_calS.comp (continuous_id.div_const 2)

/-- Integer dilate $\mathcal{C}_k(x) = \mathcal{C}(kx)$ for $k \in \mathbb{N}^+$. -/
def calCDilate (k : ℕ+) (x : ℝ) : ℝ := calC ((k : ℝ) * x)
/-- Definitional expansion of `calCDilate`. -/
lemma calCDilate_def (k : ℕ+) : calCDilate k = fun x : ℝ ↦ calC ((k : ℝ) * x) := by rfl
/-- Pointwise evaluation of `calCDilate`. -/
@[simp, grind =] lemma calCDilate_apply (k : ℕ+) (x : ℝ) :
    calCDilate k x = calC ((k : ℝ) * x) := by rfl

/-- Uniform bound $|\mathcal{C}_k(x)| \le 1$. -/
lemma abs_calCDilate_le_one (k : ℕ+) (x : ℝ) : |calCDilate k x| ≤ 1 := by
  simpa using abs_calC_le_one ((k : ℝ) * x)

/-- Continuity of `calCDilate k`. -/
lemma continuous_calCDilate (k : ℕ+) : Continuous (calCDilate k) :=
  continuous_calC.comp (continuous_const.mul continuous_id)

/-- Evenness of `calCDilate k`. -/
lemma calCDilate_neg (k : ℕ+) (x : ℝ) : calCDilate k (-x) = calCDilate k x := by
  simp [mul_neg, calC_neg]

/-- Reflection symmetry around $1/2$: $\mathcal{C}_k(1 - x) = \mathcal{C}_k(x)$. -/
lemma calCDilate_one_sub (k : ℕ+) (x : ℝ) : calCDilate k (1 - x) = calCDilate k x := by
  simp only [calCDilate_apply, mul_sub, mul_one]
  rw [show (k : ℝ) - (k : ℝ) * x = -((k : ℝ) * x) + ((k : ℤ) : ℝ) by push_cast; ring,
    calC_periodic (k : ℤ), calC_neg]

/-- $1$-periodicity of `calCDilate k`. -/
lemma calCDilate_periodic (k : ℕ+) (m : ℤ) (x : ℝ) : calCDilate k (x + m) = calCDilate k x := by
  simp only [calCDilate_apply]
  rw [show (k : ℝ) * (x + (m : ℝ)) = (k : ℝ) * x + (((k : ℤ) * m : ℤ) : ℝ) by push_cast; ring,
    calC_periodic]

/-- Integer dilate $\mathcal{S}_k(x) = \mathcal{S}(kx)$ for $k \in \mathbb{N}^+$. -/
def calSDilate (k : ℕ+) (x : ℝ) : ℝ := calS ((k : ℝ) * x)
/-- Definitional expansion of `calSDilate`. -/
lemma calSDilate_def (k : ℕ+) : calSDilate k = fun x : ℝ ↦ calS ((k : ℝ) * x) := by rfl
/-- Pointwise evaluation of `calSDilate`. -/
@[simp, grind =] lemma calSDilate_apply (k : ℕ+) (x : ℝ) :
    calSDilate k x = calS ((k : ℝ) * x) := by rfl

/-- Uniform bound $|\mathcal{S}_k(x)| \le 1$. -/
lemma abs_calSDilate_le_one (k : ℕ+) (x : ℝ) : |calSDilate k x| ≤ 1 := by
  simpa using abs_calS_le_one ((k : ℝ) * x)

/-- Continuity of `calSDilate k`. -/
lemma continuous_calSDilate (k : ℕ+) : Continuous (calSDilate k) :=
  continuous_calS.comp (continuous_const.mul continuous_id)

/-- Oddness of `calSDilate k`. -/
lemma calSDilate_neg (k : ℕ+) (x : ℝ) : calSDilate k (-x) = -calSDilate k x := by
  simp [mul_neg, calS_neg]

/-- Antisymmetry around $1/2$: $\mathcal{S}_k(1 - x) = -\mathcal{S}_k(x)$. -/
lemma calSDilate_one_sub (k : ℕ+) (x : ℝ) : calSDilate k (1 - x) = -calSDilate k x := by
  simp only [calSDilate_apply, mul_sub, mul_one]
  rw [show (k : ℝ) - (k : ℝ) * x = -((k : ℝ) * x) + ((k : ℤ) : ℝ) by push_cast; ring,
    calS_periodic (k : ℤ), calS_neg]

/-- $1$-periodicity of `calSDilate k`. -/
lemma calSDilate_periodic (k : ℕ+) (m : ℤ) (x : ℝ) : calSDilate k (x + m) = calSDilate k x := by
  simp only [calSDilate_apply]
  rw [show (k : ℝ) * (x + (m : ℝ)) = (k : ℝ) * x + (((k : ℤ) * m : ℤ) : ℝ) by push_cast; ring,
    calS_periodic]

/-- Integer dilate $S_j(t) = S(jt)$ for $j \in \mathbb{N}^+$. -/
def hatDilate (j : ℕ+) (t : ℝ) : ℝ := hatFun ((j : ℝ) * t)
/-- Definitional expansion of `hatDilate`. -/
lemma hatDilate_def (j : ℕ+) : hatDilate j = fun t : ℝ ↦ hatFun ((j : ℝ) * t) := by rfl
/-- Pointwise evaluation of `hatDilate`. -/
@[simp, grind =] lemma hatDilate_apply (j : ℕ+) (t : ℝ) :
    hatDilate j t = hatFun ((j : ℝ) * t) := by rfl

/-- Uniform bound $|S_j(t)| \le 1$. -/
lemma abs_hatDilate_le_one (j : ℕ+) (t : ℝ) : |hatDilate j t| ≤ 1 := by
  simpa using abs_hatFun_le_one ((j : ℝ) * t)

/-- Continuity of `hatDilate j`. -/
lemma continuous_hatDilate (j : ℕ+) : Continuous (hatDilate j) :=
  continuous_hatFun.comp (continuous_const.mul continuous_id)

/-- Oddness of `hatDilate j`. -/
lemma hatDilate_neg (j : ℕ+) (t : ℝ) : hatDilate j (-t) = -hatDilate j t := by
  simp [mul_neg, hatFun_neg]

/-- $2$-periodicity of `hatDilate j`. -/
lemma hatDilate_periodic_two (j : ℕ+) (m : ℤ) (t : ℝ) :
    hatDilate j (t + 2 * m) = hatDilate j t := by
  simp only [hatDilate_apply]
  rw [show (j : ℝ) * (t + 2 * (m : ℝ)) = (j : ℝ) * t + 2 * (((j : ℤ) * m : ℤ) : ℝ) by
      push_cast; ring,
    hatFun_periodic_two]

/-- Coincidence between even-indexed hat dilates and sine sawtooth dilates:
$S_{2m}(t) = \mathcal{S}_m(t)$. -/
lemma hatDilate_two_mul (m : ℕ+) (t : ℝ) : hatDilate (2 * m) t = calSDilate m t := by
  rw [hatDilate_apply, calSDilate_apply, hatFun_apply, PNat.mul_coe]
  push_cast
  ring_nf

/-- $L^q(0, 1)$ embedding of $\mathcal{C}_k$. -/
def calCLp (q : ℝ≥0∞) (k : ℕ+) : Lp ℝ q unitIooMeasure :=
  memLp_toLp_unitIoo q (calCDilate k) (continuous_calCDilate k)
/-- Definitional expansion of `calCLp`. -/
lemma calCLp_def (q : ℝ≥0∞) (k : ℕ+) :
    calCLp q k = memLp_toLp_unitIoo q (calCDilate k) (continuous_calCDilate k) := by rfl
/-- Almost-everywhere representative of `calCLp`. -/
lemma coeFn_calCLp (q : ℝ≥0∞) (k : ℕ+) :
    ⇑(calCLp q k) =ᵐ[unitIooMeasure] calCDilate k :=
  coeFn_memLp_toLp_unitIoo q _ _

/-- $L^q(0, 1)$ embedding of $\mathcal{S}_k$. -/
def calSLp (q : ℝ≥0∞) (k : ℕ+) : Lp ℝ q unitIooMeasure :=
  memLp_toLp_unitIoo q (calSDilate k) (continuous_calSDilate k)
/-- Definitional expansion of `calSLp`. -/
lemma calSLp_def (q : ℝ≥0∞) (k : ℕ+) :
    calSLp q k = memLp_toLp_unitIoo q (calSDilate k) (continuous_calSDilate k) := by rfl
/-- Almost-everywhere representative of `calSLp`. -/
lemma coeFn_calSLp (q : ℝ≥0∞) (k : ℕ+) :
    ⇑(calSLp q k) =ᵐ[unitIooMeasure] calSDilate k :=
  coeFn_memLp_toLp_unitIoo q _ _

/-- $L^q(0, 1)$ embedding of $S_j$. -/
def hatDilateLp (q : ℝ≥0∞) (j : ℕ+) : Lp ℝ q unitIooMeasure :=
  memLp_toLp_unitIoo q (hatDilate j) (continuous_hatDilate j)
/-- Definitional expansion of `hatDilateLp`. -/
lemma hatDilateLp_def (q : ℝ≥0∞) (j : ℕ+) :
    hatDilateLp q j = memLp_toLp_unitIoo q (hatDilate j) (continuous_hatDilate j) := by rfl
/-- Almost-everywhere representative of `hatDilateLp`. -/
lemma coeFn_hatDilateLp (q : ℝ≥0∞) (j : ℕ+) :
    ⇑(hatDilateLp q j) =ᵐ[unitIooMeasure] hatDilate j :=
  coeFn_memLp_toLp_unitIoo q _ _

/-- In $L^q(0, 1)$, $S_{2m} = \mathcal{S}_m$ for every $m \in \mathbb{N}^+$. -/
lemma hatDilateLp_two_mul (q : ℝ≥0∞) (m : ℕ+) :
    hatDilateLp q (2 * m) = calSLp q m := by
  refine Lp.ext ?_
  filter_upwards [coeFn_hatDilateLp q (2 * m), coeFn_calSLp q m] with t ht1 ht2
  rw [ht1, ht2, hatDilate_two_mul]

/-- The constant function $1$ in $L^q(0, 1)$. -/
def oneLp1D (q : ℝ≥0∞) : Lp ℝ q unitIooMeasure :=
  Lp.const q unitIooMeasure (1 : ℝ)
/-- Definitional expansion of `oneLp1D`. -/
lemma oneLp1D_def (q : ℝ≥0∞) :
    oneLp1D q = Lp.const q unitIooMeasure (1 : ℝ) := by rfl
/-- Almost-everywhere representative of `oneLp1D`. -/
lemma coeFn_oneLp1D (q : ℝ≥0∞) :
    ⇑(oneLp1D q) =ᵐ[unitIooMeasure] fun _ : ℝ ↦ (1 : ℝ) :=
  Lp.coeFn_const q unitIooMeasure 1

end SawtoothAndHat

/-! ### 3. Sine Orthonormal System, Fourier Coefficients $\tau_k$, and $1$-Periodic Modes -/

section SineAndTrig1D

/-- The normalized sine mode $e_j(t) = \sqrt{2} \sin(j \pi t)$ for $j \in \mathbb{N}^+$. -/
def sineMode (j : ℕ+) (t : ℝ) : ℝ := Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * t)
/-- Definitional expansion of `sineMode`. -/
lemma sineMode_def (j : ℕ+) :
    sineMode j = fun t : ℝ ↦ Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * t) := by rfl
/-- Pointwise evaluation of `sineMode`. -/
@[grind =] lemma sineMode_apply (j : ℕ+) (t : ℝ) :
    sineMode j t = Real.sqrt 2 * Real.sin ((j : ℝ) * Real.pi * t) := by rfl

/-- Continuity of `sineMode j`. -/
lemma continuous_sineMode (j : ℕ+) : Continuous (sineMode j) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))

/-- Uniform bound $|e_j(t)| \le \sqrt{2}$. -/
lemma abs_sineMode_le_sqrt_two (j : ℕ+) (t : ℝ) : |sineMode j t| ≤ Real.sqrt 2 := by
  rw [sineMode_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- Oddness of `sineMode j`. -/
lemma sineMode_neg (j : ℕ+) (t : ℝ) : sineMode j (-t) = -sineMode j t := by
  simp [sineMode_apply, mul_neg, Real.sin_neg]

/-- $2$-periodicity of `sineMode j`. -/
lemma sineMode_periodic_two (j : ℕ+) (k : ℤ) (t : ℝ) :
    sineMode j (t + 2 * k) = sineMode j t := by
  rw [sineMode_apply, sineMode_apply]
  congr 1
  rw [show (j : ℝ) * Real.pi * (t + 2 * (k : ℝ)) =
      (j : ℝ) * Real.pi * t + (((j : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.sin_add_int_mul_two_pi _ _

/-- Dilation law $e_j(m t) = e_{jm}(t)$ for $j, m \in \mathbb{N}^+$. -/
lemma sineMode_dilate (j m : ℕ+) (t : ℝ) : sineMode j ((m : ℝ) * t) = sineMode (j * m) t := by
  rw [sineMode_apply, sineMode_apply, PNat.mul_coe]
  push_cast
  ring_nf

/-- $L^q(0, 1)$ embedding of $e_j$. -/
def sineModeLp (q : ℝ≥0∞) (j : ℕ+) : Lp ℝ q unitIooMeasure :=
  memLp_toLp_unitIoo q (sineMode j) (continuous_sineMode j)
/-- Definitional expansion of `sineModeLp`. -/
lemma sineModeLp_def (q : ℝ≥0∞) (j : ℕ+) :
    sineModeLp q j = memLp_toLp_unitIoo q (sineMode j) (continuous_sineMode j) := by rfl
/-- Almost-everywhere representative of `sineModeLp`. -/
lemma coeFn_sineModeLp (q : ℝ≥0∞) (j : ℕ+) :
    ⇑(sineModeLp q j) =ᵐ[unitIooMeasure] sineMode j :=
  coeFn_memLp_toLp_unitIoo q _ _

/-- Fourier sine coefficient $\tau_k = \widehat{S}(k) = \int_0^1 S(t) e_k(t)\,dt$. -/
def tau (k : ℕ+) : ℝ := ∫ t in (0 : ℝ)..1, hatFun t * sineMode k t
/-- Definitional expansion of `tau`. -/
lemma tau_def : tau = fun k : ℕ+ ↦ ∫ t in (0 : ℝ)..1, hatFun t * sineMode k t := by rfl
/-- Evaluation of `tau k`. -/
@[grind =] lemma tau_apply (k : ℕ+) :
    tau k = ∫ t in (0 : ℝ)..1, hatFun t * sineMode k t := by rfl

/-- Representation of `tau k` as a Bochner integral with respect to `unitIooMeasure`. -/
lemma tau_eq_integral_unitIoo (k : ℕ+) :
    tau k = ∫ t, hatFun t * sineMode k t ∂unitIooMeasure := by
  rw [tau_apply, intervalIntegral_eq_integral_unitIoo]

/-- The $1$-periodic cosine mode $c_k(t) = \cos(2\pi k t)$ for $k \in \mathbb{N}^+$. -/
def cosMode (k : ℕ+) (t : ℝ) : ℝ := Real.cos (2 * Real.pi * (k : ℝ) * t)
/-- Definitional expansion of `cosMode`. -/
lemma cosMode_def (k : ℕ+) :
    cosMode k = fun t : ℝ ↦ Real.cos (2 * Real.pi * (k : ℝ) * t) := by rfl
/-- Pointwise evaluation of `cosMode`. -/
@[simp, grind =] lemma cosMode_apply (k : ℕ+) (t : ℝ) :
    cosMode k t = Real.cos (2 * Real.pi * (k : ℝ) * t) := by rfl

/-- Continuity of `cosMode k`. -/
lemma continuous_cosMode (k : ℕ+) : Continuous (cosMode k) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)
/-- Uniform bound $|c_k(t)| \le 1$. -/
lemma abs_cosMode_le_one (k : ℕ+) (t : ℝ) : |cosMode k t| ≤ 1 := Real.abs_cos_le_one _

/-- $1$-periodicity of `cosMode k`. -/
lemma cosMode_periodic (k : ℕ+) (m : ℤ) (t : ℝ) : cosMode k (t + m) = cosMode k t := by
  rw [cosMode_apply, cosMode_apply,
    show 2 * Real.pi * (k : ℝ) * (t + (m : ℝ)) =
      2 * Real.pi * (k : ℝ) * t + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.cos_add_int_mul_two_pi _ _

/-- Evenness of `cosMode k`. -/
lemma cosMode_neg (k : ℕ+) (t : ℝ) : cosMode k (-t) = cosMode k t := by
  simp [cosMode_apply, mul_neg]

/-- The $1$-periodic sine mode $s_k(t) = \sin(2\pi k t)$ for $k \in \mathbb{N}^+$. -/
def sin2PiMode (k : ℕ+) (t : ℝ) : ℝ := Real.sin (2 * Real.pi * (k : ℝ) * t)
/-- Definitional expansion of `sin2PiMode`. -/
lemma sin2PiMode_def (k : ℕ+) :
    sin2PiMode k = fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) := by rfl
/-- Pointwise evaluation of `sin2PiMode`. -/
@[simp, grind =] lemma sin2PiMode_apply (k : ℕ+) (t : ℝ) :
    sin2PiMode k t = Real.sin (2 * Real.pi * (k : ℝ) * t) := by rfl

/-- Continuity of `sin2PiMode k`. -/
lemma continuous_sin2PiMode (k : ℕ+) : Continuous (sin2PiMode k) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)
/-- Uniform bound $|s_k(t)| \le 1$. -/
lemma abs_sin2PiMode_le_one (k : ℕ+) (t : ℝ) : |sin2PiMode k t| ≤ 1 := Real.abs_sin_le_one _

/-- $1$-periodicity of `sin2PiMode k`. -/
lemma sin2PiMode_periodic (k : ℕ+) (m : ℤ) (t : ℝ) :
    sin2PiMode k (t + m) = sin2PiMode k t := by
  rw [sin2PiMode_apply, sin2PiMode_apply,
    show 2 * Real.pi * (k : ℝ) * (t + (m : ℝ)) =
      2 * Real.pi * (k : ℝ) * t + (((k : ℤ) * m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
  exact Real.sin_add_int_mul_two_pi _ _

/-- Oddness of `sin2PiMode k`. -/
lemma sin2PiMode_neg (k : ℕ+) (t : ℝ) : sin2PiMode k (-t) = -sin2PiMode k t := by
  simp [sin2PiMode_apply, mul_neg]

end SineAndTrig1D

/-! ### 4. Multivariate Tensor-Product & Inner-Product Functions and $L^q$ Elements -/

section MultivariateObjects

/-- Tensor-product dilation $\varphi_{\mathbf{m}}(x) = \prod_{i=1}^n \varphi(m_i x_i)$ on
`EuclideanSpace ℝ (Fin n)`. -/
def mvProd {n : ℕ} (φ : ℝ → ℝ) (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, φ ((m i : ℝ) * x i)
/-- Definitional expansion of `mvProd`. -/
lemma mvProd_def {n : ℕ} (φ : ℝ → ℝ) (m : Fin n → ℕ+) :
    mvProd φ m = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, φ ((m i : ℝ) * x i) := by rfl
/-- Pointwise evaluation of `mvProd`. -/
@[simp, grind =] lemma mvProd_apply {n : ℕ} (φ : ℝ → ℝ) (m : Fin n → ℕ+)
    (x : EuclideanSpace ℝ (Fin n)) : mvProd φ m x = ∏ i : Fin n, φ ((m i : ℝ) * x i) := by rfl

/-- Continuity of `mvProd φ m` when `φ` is continuous. -/
lemma continuous_mvProd {n : ℕ} {φ : ℝ → ℝ} (hφ : Continuous φ) (m : Fin n → ℕ+) :
    Continuous (mvProd φ m) := by
  rw [mvProd_def]
  exact continuous_finsetProd _ fun i _ ↦
    hφ.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i))

/-- Tensor-product hat function $S_{\mathbf{m}}(x) = \prod_{i=1}^n S(m_i x_i)$. -/
def mvHatFun {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  mvProd hatFun m x
/-- Definitional expansion of `mvHatFun`. -/
lemma mvHatFun_def {n : ℕ} (m : Fin n → ℕ+) :
    mvHatFun m = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, hatFun ((m i : ℝ) * x i) := by
  rfl
/-- Equivalence between `mvHatFun` and `mvProd hatFun`. -/
lemma mvHatFun_eq_mvProd {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    mvHatFun m x = mvProd hatFun m x := by rfl
/-- Pointwise evaluation of `mvHatFun`. -/
@[simp, grind =] lemma mvHatFun_apply {n : ℕ} (m : Fin n → ℕ+)
    (x : EuclideanSpace ℝ (Fin n)) : mvHatFun m x = ∏ i : Fin n, hatFun ((m i : ℝ) * x i) := by
  rfl

/-- Continuity of `mvHatFun m`. -/
lemma continuous_mvHatFun {n : ℕ} (m : Fin n → ℕ+) : Continuous (mvHatFun m) :=
  continuous_mvProd continuous_hatFun m

/-- Uniform bound $|S_{\mathbf{m}}(x)| \le 1$. -/
lemma abs_mvHatFun_le_one {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    |mvHatFun m x| ≤ 1 := by
  rw [mvHatFun_apply, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ abs_hatFun_le_one _

/-- Product factorization of `mvHatFun` in terms of `hatDilate`. -/
lemma mvHatFun_eq_prod_hatDilate {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    mvHatFun m x = ∏ i : Fin n, hatDilate (m i) (x i) := by
  simp [hatDilate_apply]

/-- Tensor-product sine basis element $e_{\mathbf{m}}(x) = \prod_{i=1}^n e_{m_i}(x_i)$. -/
def mvSineFun {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i : Fin n, sineMode (m i) (x i)
/-- Definitional expansion of `mvSineFun`. -/
lemma mvSineFun_def {n : ℕ} (m : Fin n → ℕ+) :
    mvSineFun m = fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, sineMode (m i) (x i) := by
  rfl
/-- Pointwise evaluation of `mvSineFun`. -/
@[simp, grind =] lemma mvSineFun_apply {n : ℕ} (m : Fin n → ℕ+)
    (x : EuclideanSpace ℝ (Fin n)) : mvSineFun m x = ∏ i : Fin n, sineMode (m i) (x i) := by
  rfl

/-- Expression of `mvSineFun` as `mvProd (sineMode 1)`. -/
lemma mvSineFun_eq_mvProd {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    mvSineFun m x = mvProd (sineMode 1) m x := by
  rw [mvSineFun_apply, mvProd_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [sineMode_apply]
  congr 1
  push_cast
  ring

/-- Continuity of `mvSineFun m`. -/
lemma continuous_mvSineFun {n : ℕ} (m : Fin n → ℕ+) : Continuous (mvSineFun m) := by
  rw [mvSineFun_def]
  exact continuous_finsetProd _ fun i _ ↦
    (continuous_sineMode (m i)).comp (PiLp.continuous_apply 2 _ i)

/-- Uniform bound $|e_{\mathbf{m}}(x)| \le (\sqrt{2})^n$. -/
lemma abs_mvSineFun_le {n : ℕ} (m : Fin n → ℕ+) (x : EuclideanSpace ℝ (Fin n)) :
    |mvSineFun m x| ≤ (Real.sqrt 2) ^ n := by
  rw [mvSineFun_apply, Finset.abs_prod]
  have hle : (∏ i : Fin n, |sineMode (m i) (x i)|) ≤ ∏ _i : Fin n, Real.sqrt 2 :=
    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
      fun i _ ↦ abs_sineMode_le_sqrt_two (m i) (x i)
  simpa using hle

/-- Multivariate Fourier sine coefficient $\tau_{\mathbf{m}} = \prod_{i=1}^n \tau_{m_i}$. -/
def mvTau {n : ℕ} (m : Fin n → ℕ+) : ℝ := ∏ i : Fin n, tau (m i)
/-- Definitional expansion of `mvTau`. -/
lemma mvTau_def {n : ℕ} : mvTau = fun m : Fin n → ℕ+ ↦ ∏ i : Fin n, tau (m i) := by rfl
/-- Pointwise evaluation of `mvTau`. -/
@[simp, grind =] lemma mvTau_apply {n : ℕ} (m : Fin n → ℕ+) :
    mvTau m = ∏ i : Fin n, tau (m i) := by rfl

/-- $L^q((0, 1)^n)$ embedding of $S_{\mathbf{m}}$. -/
def mvHatLp (q : ℝ≥0∞) {n : ℕ} (m : Fin n → ℕ+) : Lp ℝ q (mvMeasure n) :=
  memLp_toLp_mvMeasure q (mvHatFun m) (continuous_mvHatFun m)
/-- Definitional expansion of `mvHatLp`. -/
lemma mvHatLp_def (q : ℝ≥0∞) {n : ℕ} (m : Fin n → ℕ+) :
    mvHatLp q m = memLp_toLp_mvMeasure q (mvHatFun m) (continuous_mvHatFun m) := by rfl
/-- Almost-everywhere representative of `mvHatLp`. -/
lemma coeFn_mvHatLp (q : ℝ≥0∞) {n : ℕ} (m : Fin n → ℕ+) :
    ⇑(mvHatLp q m) =ᵐ[mvMeasure n] mvHatFun m :=
  coeFn_memLp_toLp_mvMeasure q _ _

/-- $L^q((0, 1)^n)$ embedding of $e_{\mathbf{m}}$. -/
def mvSineLp (q : ℝ≥0∞) {n : ℕ} (m : Fin n → ℕ+) : Lp ℝ q (mvMeasure n) :=
  memLp_toLp_mvMeasure q (mvSineFun m) (continuous_mvSineFun m)
/-- Definitional expansion of `mvSineLp`. -/
lemma mvSineLp_def (q : ℝ≥0∞) {n : ℕ} (m : Fin n → ℕ+) :
    mvSineLp q m = memLp_toLp_mvMeasure q (mvSineFun m) (continuous_mvSineFun m) := by rfl
/-- Almost-everywhere representative of `mvSineLp`. -/
lemma coeFn_mvSineLp (q : ℝ≥0∞) {n : ℕ} (m : Fin n → ℕ+) :
    ⇑(mvSineLp q m) =ᵐ[mvMeasure n] mvSineFun m :=
  coeFn_memLp_toLp_mvMeasure q _ _

/-- The constant function $1$ in $L^q((0, 1)^n)$. -/
def oneLpMV (q : ℝ≥0∞) (n : ℕ) : Lp ℝ q (mvMeasure n) :=
  Lp.const q (mvMeasure n) (1 : ℝ)
/-- Definitional expansion of `oneLpMV`. -/
lemma oneLpMV_def (q : ℝ≥0∞) (n : ℕ) :
    oneLpMV q n = Lp.const q (mvMeasure n) (1 : ℝ) := by rfl
/-- Almost-everywhere representative of `oneLpMV`. -/
lemma coeFn_oneLpMV (q : ℝ≥0∞) (n : ℕ) :
    ⇑(oneLpMV q n) =ᵐ[mvMeasure n] fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ) :=
  Lp.coeFn_const q (mvMeasure n) 1

private lemma continuous_zDot {n : ℕ} (k : Fin n → ℤ) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (k i : ℝ) * x i :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ i)

private lemma zDot_add_zLattice {n : ℕ} (k l : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, (k i : ℝ) * (x + WithLp.toLp 2 (fun i ↦ (l i : ℝ))) i) =
      (∑ i : Fin n, (k i : ℝ) * x i) + ((∑ i : Fin n, k i * l i : ℤ) : ℝ) := by
  push_cast
  simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Multivariate inner-product cosine function $\sqrt{2} \cos(2\pi \mathbf{k} \cdot x)$. -/
def mvInnerCos {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt 2 * Real.cos (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i)
/-- Definitional expansion of `mvInnerCos`. -/
lemma mvInnerCos_def {n : ℕ} (k : Fin n → ℤ) :
    mvInnerCos k = fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt 2 * Real.cos (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) := by rfl
/-- Pointwise evaluation of `mvInnerCos`. -/
@[simp, grind =] lemma mvInnerCos_apply {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mvInnerCos k x = Real.sqrt 2 * Real.cos (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) := by
  rfl

/-- Continuity of `mvInnerCos k`. -/
lemma continuous_mvInnerCos {n : ℕ} (k : Fin n → ℤ) : Continuous (mvInnerCos k) :=
  continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (continuous_zDot k)))

/-- Uniform bound $|\sqrt{2} \cos(2\pi \mathbf{k} \cdot x)| \le \sqrt{2}$. -/
lemma abs_mvInnerCos_le_sqrt_two {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    |mvInnerCos k x| ≤ Real.sqrt 2 := by
  rw [mvInnerCos_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_cos_le_one _)

/-- $\mathbb{Z}^n$-periodicity of `mvInnerCos k`. -/
lemma isZPeriodic_mvInnerCos {n : ℕ} (k : Fin n → ℤ) :
    MeasureTheory.IsZPeriodic (mvInnerCos k) := by
  intro x l
  rw [mvInnerCos_apply, mvInnerCos_apply, zDot_add_zLattice]
  congr 1
  rw [show 2 * Real.pi * ((∑ i : Fin n, (k i : ℝ) * x i) + ((∑ i : Fin n, k i * l i : ℤ) : ℝ)) =
      2 * Real.pi * (∑ i : Fin n, (k i : ℝ) * x i) +
        ((∑ i : Fin n, k i * l i : ℤ) : ℝ) * (2 * Real.pi) by ring]
  exact Real.cos_add_int_mul_two_pi _ _

/-- Multivariate inner-product sine function $\sqrt{2} \sin(2\pi \mathbf{k} \cdot x)$. -/
def mvInnerSin {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt 2 * Real.sin (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i)
/-- Definitional expansion of `mvInnerSin`. -/
lemma mvInnerSin_def {n : ℕ} (k : Fin n → ℤ) :
    mvInnerSin k = fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.sqrt 2 * Real.sin (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) := by rfl
/-- Pointwise evaluation of `mvInnerSin`. -/
@[simp, grind =] lemma mvInnerSin_apply {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    mvInnerSin k x = Real.sqrt 2 * Real.sin (2 * Real.pi * ∑ i : Fin n, (k i : ℝ) * x i) := by
  rfl

/-- Continuity of `mvInnerSin k`. -/
lemma continuous_mvInnerSin {n : ℕ} (k : Fin n → ℤ) : Continuous (mvInnerSin k) :=
  continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (continuous_zDot k)))

/-- Uniform bound $|\sqrt{2} \sin(2\pi \mathbf{k} \cdot x)| \le \sqrt{2}$. -/
lemma abs_mvInnerSin_le_sqrt_two {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    |mvInnerSin k x| ≤ Real.sqrt 2 := by
  rw [mvInnerSin_apply, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

/-- $\mathbb{Z}^n$-periodicity of `mvInnerSin k`. -/
lemma isZPeriodic_mvInnerSin {n : ℕ} (k : Fin n → ℤ) :
    MeasureTheory.IsZPeriodic (mvInnerSin k) := by
  intro x l
  rw [mvInnerSin_apply, mvInnerSin_apply, zDot_add_zLattice]
  congr 1
  rw [show 2 * Real.pi * ((∑ i : Fin n, (k i : ℝ) * x i) + ((∑ i : Fin n, k i * l i : ℤ) : ℝ)) =
      2 * Real.pi * (∑ i : Fin n, (k i : ℝ) * x i) +
        ((∑ i : Fin n, k i * l i : ℤ) : ℝ) * (2 * Real.pi) by ring]
  exact Real.sin_add_int_mul_two_pi _ _

/-- Multivariate inner-product sawtooth $\mathcal{C}_{\mathbf{k}}(x) =
\mathcal{C}(\mathbf{k} \cdot x)$. -/
def mvCalC {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  calC (∑ i : Fin n, (k i : ℝ) * x i)
/-- Definitional expansion of `mvCalC`. -/
lemma mvCalC_def {n : ℕ} (k : Fin n → ℤ) :
    mvCalC k = fun x : EuclideanSpace ℝ (Fin n) ↦ calC (∑ i : Fin n, (k i : ℝ) * x i) := by rfl
/-- Pointwise evaluation of `mvCalC`. -/
@[simp, grind =] lemma mvCalC_apply {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    mvCalC k x = calC (∑ i : Fin n, (k i : ℝ) * x i) := by rfl

/-- Continuity of `mvCalC k`. -/
lemma continuous_mvCalC {n : ℕ} (k : Fin n → ℤ) : Continuous (mvCalC k) :=
  continuous_calC.comp (continuous_zDot k)
/-- Uniform bound $|\mathcal{C}_{\mathbf{k}}(x)| \le 1$. -/
lemma abs_mvCalC_le_one {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    |mvCalC k x| ≤ 1 := abs_calC_le_one _
/-- $\mathbb{Z}^n$-periodicity of `mvCalC k`. -/
lemma isZPeriodic_mvCalC {n : ℕ} (k : Fin n → ℤ) : MeasureTheory.IsZPeriodic (mvCalC k) := by
  intro x l; rw [mvCalC_apply, mvCalC_apply, zDot_add_zLattice, calC_periodic]

/-- Multivariate inner-product sawtooth $\mathcal{S}_{\mathbf{k}}(x) =
\mathcal{S}(\mathbf{k} \cdot x)$. -/
def mvCalS {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  calS (∑ i : Fin n, (k i : ℝ) * x i)
/-- Definitional expansion of `mvCalS`. -/
lemma mvCalS_def {n : ℕ} (k : Fin n → ℤ) :
    mvCalS k = fun x : EuclideanSpace ℝ (Fin n) ↦ calS (∑ i : Fin n, (k i : ℝ) * x i) := by rfl
/-- Pointwise evaluation of `mvCalS`. -/
@[simp, grind =] lemma mvCalS_apply {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    mvCalS k x = calS (∑ i : Fin n, (k i : ℝ) * x i) := by rfl

/-- Continuity of `mvCalS k`. -/
lemma continuous_mvCalS {n : ℕ} (k : Fin n → ℤ) : Continuous (mvCalS k) :=
  continuous_calS.comp (continuous_zDot k)
/-- Uniform bound $|\mathcal{S}_{\mathbf{k}}(x)| \le 1$. -/
lemma abs_mvCalS_le_one {n : ℕ} (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    |mvCalS k x| ≤ 1 := abs_calS_le_one _
/-- $\mathbb{Z}^n$-periodicity of `mvCalS k`. -/
lemma isZPeriodic_mvCalS {n : ℕ} (k : Fin n → ℤ) : MeasureTheory.IsZPeriodic (mvCalS k) := by
  intro x l; rw [mvCalS_apply, mvCalS_apply, zDot_add_zLattice, calS_periodic]

/-- $L^q((0, 1)^n)$ embedding of `mvInnerCos k`. -/
def mvInnerCosLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) : Lp ℝ q (mvMeasure n) :=
  memLp_toLp_mvMeasure q (mvInnerCos k) (continuous_mvInnerCos k)
/-- Definitional expansion of `mvInnerCosLp`. -/
lemma mvInnerCosLp_def (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    mvInnerCosLp q k = memLp_toLp_mvMeasure q (mvInnerCos k) (continuous_mvInnerCos k) := by rfl
/-- Almost-everywhere representative of `mvInnerCosLp`. -/
lemma coeFn_mvInnerCosLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    ⇑(mvInnerCosLp q k) =ᵐ[mvMeasure n] mvInnerCos k := coeFn_memLp_toLp_mvMeasure q _ _

/-- $L^q((0, 1)^n)$ embedding of `mvInnerSin k`. -/
def mvInnerSinLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) : Lp ℝ q (mvMeasure n) :=
  memLp_toLp_mvMeasure q (mvInnerSin k) (continuous_mvInnerSin k)
/-- Definitional expansion of `mvInnerSinLp`. -/
lemma mvInnerSinLp_def (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    mvInnerSinLp q k = memLp_toLp_mvMeasure q (mvInnerSin k) (continuous_mvInnerSin k) := by rfl
/-- Almost-everywhere representative of `mvInnerSinLp`. -/
lemma coeFn_mvInnerSinLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    ⇑(mvInnerSinLp q k) =ᵐ[mvMeasure n] mvInnerSin k := coeFn_memLp_toLp_mvMeasure q _ _

/-- $L^q((0, 1)^n)$ embedding of `mvCalC k`. -/
def mvCalCLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) : Lp ℝ q (mvMeasure n) :=
  memLp_toLp_mvMeasure q (mvCalC k) (continuous_mvCalC k)
/-- Definitional expansion of `mvCalCLp`. -/
lemma mvCalCLp_def (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    mvCalCLp q k = memLp_toLp_mvMeasure q (mvCalC k) (continuous_mvCalC k) := by rfl
/-- Almost-everywhere representative of `mvCalCLp`. -/
lemma coeFn_mvCalCLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    ⇑(mvCalCLp q k) =ᵐ[mvMeasure n] mvCalC k := coeFn_memLp_toLp_mvMeasure q _ _

/-- $L^q((0, 1)^n)$ embedding of `mvCalS k`. -/
def mvCalSLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) : Lp ℝ q (mvMeasure n) :=
  memLp_toLp_mvMeasure q (mvCalS k) (continuous_mvCalS k)
/-- Definitional expansion of `mvCalSLp`. -/
lemma mvCalSLp_def (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    mvCalSLp q k = memLp_toLp_mvMeasure q (mvCalS k) (continuous_mvCalS k) := by rfl
/-- Almost-everywhere representative of `mvCalSLp`. -/
lemma coeFn_mvCalSLp (q : ℝ≥0∞) {n : ℕ} (k : Fin n → ℤ) :
    ⇑(mvCalSLp q k) =ᵐ[mvMeasure n] mvCalS k := coeFn_memLp_toLp_mvMeasure q _ _

end MultivariateObjects

/-! ### 5. First-Nonzero-Positive Ordering $\mathbf{k} +> 0$ and Basis Families -/

section PosLexAndSystems

/-- First-nonzero-positive condition $\mathbf{k} +> 0$ on $\mathbb{Z}^n$: the first nonzero entry
of $\mathbf{k}$ is positive. -/
def PosLex {n : ℕ} (k : Fin n → ℤ) : Prop :=
  ∃ i : Fin n, 0 < k i ∧ ∀ j : Fin n, j < i → k j = 0
/-- Definitional expansion of `PosLex`. -/
lemma posLex_def {n : ℕ} (k : Fin n → ℤ) :
    PosLex k = ∃ i : Fin n, 0 < k i ∧ ∀ j : Fin n, j < i → k j = 0 := by rfl
/-- Characterization of `PosLex`. -/
@[simp, grind =] lemma posLex_iff {n : ℕ} {k : Fin n → ℤ} :
    PosLex k ↔ ∃ i : Fin n, 0 < k i ∧ ∀ j : Fin n, j < i → k j = 0 := by rfl

/-- Any vector satisfying `PosLex k` is nonzero. -/
lemma PosLex.ne_zero {n : ℕ} {k : Fin n → ℤ} (hk : PosLex k) : k ≠ 0 := by
  intro h0; obtain ⟨i, hi, _⟩ := hk; simp [h0] at hi

/-- Trichotomy on $\mathbb{Z}^n$: every vector satisfies $\mathbf{k} = 0$, $\mathbf{k} +> 0$, or
$-\mathbf{k} +> 0$. -/
lemma posLex_trichotomy {n : ℕ} (k : Fin n → ℤ) : k = 0 ∨ PosLex k ∨ PosLex (-k) := by
  classical
  by_cases h0 : k = 0
  · exact Or.inl h0
  · right
    have hne : (Finset.univ.filter fun i : Fin n ↦ k i ≠ 0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply h0
      ext i
      by_contra hki
      have him : i ∈ Finset.univ.filter fun j : Fin n ↦ k j ≠ 0 := by
        simp only [Finset.mem_filter, Finset.mem_univ, ne_eq, true_and]
        exact hki
      rw [hemp] at him
      exact Finset.notMem_empty i him
    set i := (Finset.univ.filter fun j : Fin n ↦ k j ≠ 0).min' hne
    have hki : k i ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hlt : ∀ j : Fin n, j < i → k j = 0 := by
      intro j hj
      by_contra hkj
      exact not_lt_of_ge
        (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩)) hj
    rcases lt_or_gt_of_ne hki with hneg | hpos
    · exact Or.inr ⟨i, neg_pos.mpr hneg, fun j hj ↦ by simp [hlt j hj]⟩
    · exact Or.inl ⟨i, hpos, hlt⟩

/-- No vector satisfies both $\mathbf{k} +> 0$ and $-\mathbf{k} +> 0$. -/
lemma not_posLex_and_posLex_neg {n : ℕ} (k : Fin n → ℤ) : ¬(PosLex k ∧ PosLex (-k)) := by
  rintro ⟨⟨i₁, hi₁, h₁⟩, ⟨i₂, hi₂, h₂⟩⟩
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := h₂ i₁ hlt; simp only [Pi.neg_apply, neg_eq_zero] at this; omega
  · simp only [Pi.neg_apply] at hi₂; omega
  · have := h₁ i₂ hgt; simp only [Pi.neg_apply] at hi₂; omega

/-- In dimension $0$, `PosLex` never holds. -/
lemma not_posLex_fin_zero (k : Fin 0 → ℤ) : ¬PosLex k := fun ⟨i, _⟩ ↦ Fin.elim0 i

/-- In dimension $1$, `PosLex k` is equivalent to $0 < k_0$. -/
lemma posLex_fin_one_iff (k : Fin 1 → ℤ) : PosLex k ↔ 0 < k 0 := by
  constructor
  · rintro ⟨i, hi, _⟩; rwa [Fin.eq_zero i] at hi
  · intro hk; exact ⟨0, hk, fun j hj ↦ False.elim (not_lt_of_ge (Fin.zero_le j) hj)⟩

/-- Scaling by a positive integer preserves `PosLex`. -/
lemma posLex_const_mul_pos {n : ℕ} {c : ℤ} (hc : 0 < c) (k : Fin n → ℤ) :
    PosLex (fun i ↦ c * k i) ↔ PosLex k := by
  constructor <;> rintro ⟨i, hi, hlt⟩
  · refine ⟨i, pos_of_mul_pos_right hi hc.le, fun j hj ↦ ?_⟩
    exact (mul_eq_zero.mp (hlt j hj)).resolve_left hc.ne'
  · refine ⟨i, mul_pos hc hi, fun j hj ↦ by simp [hlt j hj]⟩

/-- Scaling by a negative integer flips `PosLex` to `PosLex (-k)`. -/
lemma posLex_const_mul_neg {n : ℕ} {c : ℤ} (hc : c < 0) (k : Fin n → ℤ) :
    PosLex (fun i ↦ c * k i) ↔ PosLex (-k) := by
  have h1 : (fun i ↦ c * k i) = fun i ↦ (-c) * (-k) i := by
    ext i; simp only [Pi.neg_apply]; ring
  rw [h1]
  exact posLex_const_mul_pos (neg_pos.mpr hc) (-k)

/-- Index type for $\mathcal{R}_1$: `Sum.inl ()` indexes $1$, `Sum.inr (k, false)` indexes
$\sqrt{3}\,\mathcal{C}_k$, and `Sum.inr (k, true)` indexes $\sqrt{3}\,\mathcal{S}_k$. -/
abbrev R1Index : Type := Unit ⊕ (ℕ+ × Bool)

/-- The univariate neural-network basis family $\mathcal{R}_1$ in $L^q(0, 1)$:
$\{1\} \cup \{\sqrt{3}\,\mathcal{C}_k, \sqrt{3}\,\mathcal{S}_k : k \in \mathbb{N}^+\}$. -/
def r1Family (q : ℝ≥0∞) (idx : R1Index) : Lp ℝ q unitIooMeasure :=
  match idx with
  | Sum.inl () => oneLp1D q
  | Sum.inr (k, false) => Real.sqrt 3 • calCLp q k
  | Sum.inr (k, true) => Real.sqrt 3 • calSLp q k
/-- Definitional expansion of `r1Family`. -/
lemma r1Family_def (q : ℝ≥0∞) :
    r1Family q = fun idx : R1Index ↦ match idx with
      | Sum.inl () => oneLp1D q
      | Sum.inr (k, false) => Real.sqrt 3 • calCLp q k
      | Sum.inr (k, true) => Real.sqrt 3 • calSLp q k := by rfl
/-- Evaluation of `r1Family` at the constant index. -/
@[simp] lemma r1Family_inl (q : ℝ≥0∞) :
    r1Family q (Sum.inl ()) = oneLp1D q := by rfl
/-- Evaluation of `r1Family` at the $\mathcal{C}_k$ index. -/
@[simp] lemma r1Family_inr_false (q : ℝ≥0∞) (k : ℕ+) :
    r1Family q (Sum.inr (k, false)) = Real.sqrt 3 • calCLp q k := by rfl
/-- Evaluation of `r1Family` at the $\mathcal{S}_k$ index. -/
@[simp] lemma r1Family_inr_true (q : ℝ≥0∞) (k : ℕ+) :
    r1Family q (Sum.inr (k, true)) = Real.sqrt 3 • calSLp q k := by rfl

/-- Index type for $\mathcal{R}_n$ and the real trigonometric inner-product basis:
`Sum.inl ()` indexes $1$, `Sum.inr (k, false)` indexes the cosine / $\mathcal{C}$ term at
$\mathbf{k} +> 0$, and `Sum.inr (k, true)` indexes the sine / $\mathcal{S}$ term. -/
abbrev RnIndex (n : ℕ) : Type := Unit ⊕ ({k : Fin n → ℤ // PosLex k} × Bool)

/-- The multivariate neural-network basis family $\mathcal{R}_n$ in $L^q((0, 1)^n)$:
$\{1\} \cup \{\sqrt{3}\,\mathcal{C}_{\mathbf{k}}, \sqrt{3}\,\mathcal{S}_{\mathbf{k}} :
\mathbf{k} \in \mathbb{Z}^n,\, \mathbf{k} +> 0\}$. -/
def rnFamily (q : ℝ≥0∞) (n : ℕ) (idx : RnIndex n) : Lp ℝ q (mvMeasure n) :=
  match idx with
  | Sum.inl () => oneLpMV q n
  | Sum.inr (k, false) => Real.sqrt 3 • mvCalCLp q k.1
  | Sum.inr (k, true) => Real.sqrt 3 • mvCalSLp q k.1
/-- Definitional expansion of `rnFamily`. -/
lemma rnFamily_def (q : ℝ≥0∞) (n : ℕ) :
    rnFamily q n = fun idx : RnIndex n ↦ match idx with
      | Sum.inl () => oneLpMV q n
      | Sum.inr (k, false) => Real.sqrt 3 • mvCalCLp q k.1
      | Sum.inr (k, true) => Real.sqrt 3 • mvCalSLp q k.1 := by rfl
/-- Evaluation of `rnFamily` at the constant index. -/
@[simp] lemma rnFamily_inl (q : ℝ≥0∞) (n : ℕ) :
    rnFamily q n (Sum.inl ()) = oneLpMV q n := by rfl
/-- Evaluation of `rnFamily` at the $\mathcal{C}_{\mathbf{k}}$ index. -/
@[simp] lemma rnFamily_inr_false (q : ℝ≥0∞) {n : ℕ}
    (k : {k : Fin n → ℤ // PosLex k}) :
    rnFamily q n (Sum.inr (k, false)) = Real.sqrt 3 • mvCalCLp q k.1 := by rfl
/-- Evaluation of `rnFamily` at the $\mathcal{S}_{\mathbf{k}}$ index. -/
@[simp] lemma rnFamily_inr_true (q : ℝ≥0∞) {n : ℕ}
    (k : {k : Fin n → ℤ // PosLex k}) :
    rnFamily q n (Sum.inr (k, true)) = Real.sqrt 3 • mvCalSLp q k.1 := by rfl

/-- The real multivariate trigonometric inner-product family in $L^q((0, 1)^n)$:
$\{1\} \cup \{\sqrt{2}\cos(2\pi \mathbf{k}\cdot x), \sqrt{2}\sin(2\pi \mathbf{k}\cdot x) :
\mathbf{k} \in \mathbb{Z}^n,\, \mathbf{k} +> 0\}$. -/
def trigInnerFamily (q : ℝ≥0∞) (n : ℕ) (idx : RnIndex n) :
    Lp ℝ q (mvMeasure n) :=
  match idx with
  | Sum.inl () => oneLpMV q n
  | Sum.inr (k, false) => mvInnerCosLp q k.1
  | Sum.inr (k, true) => mvInnerSinLp q k.1
/-- Definitional expansion of `trigInnerFamily`. -/
lemma trigInnerFamily_def (q : ℝ≥0∞) (n : ℕ) :
    trigInnerFamily q n = fun idx : RnIndex n ↦ match idx with
      | Sum.inl () => oneLpMV q n
      | Sum.inr (k, false) => mvInnerCosLp q k.1
      | Sum.inr (k, true) => mvInnerSinLp q k.1 := by rfl
/-- Evaluation of `trigInnerFamily` at the constant index. -/
@[simp] lemma trigInnerFamily_inl (q : ℝ≥0∞) (n : ℕ) :
    trigInnerFamily q n (Sum.inl ()) = oneLpMV q n := by rfl
/-- Evaluation of `trigInnerFamily` at the cosine index. -/
@[simp] lemma trigInnerFamily_inr_false (q : ℝ≥0∞) {n : ℕ}
    (k : {k : Fin n → ℤ // PosLex k}) :
    trigInnerFamily q n (Sum.inr (k, false)) = mvInnerCosLp q k.1 := by rfl
/-- Evaluation of `trigInnerFamily` at the sine index. -/
@[simp] lemma trigInnerFamily_inr_true (q : ℝ≥0∞) {n : ℕ}
    (k : {k : Fin n → ℤ // PosLex k}) :
    trigInnerFamily q n (Sum.inr (k, true)) = mvInnerSinLp q k.1 := by rfl

end PosLexAndSystems

end

end Papers.arxiv_2511_23179

end
