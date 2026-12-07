module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# System and Channel Models for Fluid Reconfigurable Intelligent Surfaces

Formalization of Section 2 (System and Channel Models) and the spatial layout definitions of
Section 5 (FRIS subarea grid, Conventional RIS, and Compact RIS) of J. D. Vega-Sánchez,
V. H. Garzón Pacheco, N. V. Orozco Garzón, H. R. Carvajal Mora, and F. J. López-Martínez,
*Understanding the Role of Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces*
(`main.tex`, `arXiv:2511.18663v1`), proved in Lean with standard
axioms.

## Main declarations

* **2D Surface Grid, Subarea Partition & Layouts**:
  - `Papers.«arxiv-2511.18663».gridPoint2D`, `Papers.«arxiv-2511.18663».elementArea`,
    `Papers.«arxiv-2511.18663».totalAperture`,
    `Papers.«arxiv-2511.18663».surfaceCandidateGrid`: centered 2D preset grid over `[0, N_h d_H] ×
    [0, N_v d_V]` of cardinality `N_h * N_v`.
  - `Papers.«arxiv-2511.18663».subareaBlock`, `Papers.«arxiv-2511.18663».subareaByIndex`,
    `Papers.«arxiv-2511.18663».subareaBlock_disjoint`,
    `Papers.«arxiv-2511.18663».biUnion_subareaBlock`,
    `Papers.«arxiv-2511.18663».biUnion_subareaByIndex`: pairwise disjoint partition of a
    `(q_v M_v) × (q_h M_h)` grid into `M_h * M_v` subareas each of size `q_v * q_h`.
  - `Papers.«arxiv-2511.18663».conventionalRisConfig`,
    `Papers.«arxiv-2511.18663».compactRisConfig`,
    `Papers.«arxiv-2511.18663».IsFeasiblePositionConfig`: subarea-center Conventional RIS layout,
    sub-wavelength Compact RIS layout, feasible FRIS position configurations with injectivity and
    cardinality bounds, and a concrete non-degenerate `4 × 4` witness (`M = 4`, `D = 1`).
* **Baseband Signal, Phase-Shift Matrix & SNR**:
  - `Papers.«arxiv-2511.18663».phaseShiftMatrix`,
    `Papers.«arxiv-2511.18663».phaseShiftMatrix_conjTranspose_mul_self`,
    `Papers.«arxiv-2511.18663».phaseShiftMatrix_mul_conjTranspose_self`,
    `Papers.«arxiv-2511.18663».sum_norm_sq_phaseShiftMatrix_mulVec`: diagonal phase-shift matrix
    `diag(exp(i φ_1), ..., exp(i φ_M))`, unitarity, and Euclidean norm preservation.
  - `Papers.«arxiv-2511.18663».effectiveChannel`,
    `Papers.«arxiv-2511.18663».effectiveChannel_eq_sum`,
    `Papers.«arxiv-2511.18663».receivedSignal`, `Papers.«arxiv-2511.18663».receivedSNR`,
    `Papers.«arxiv-2511.18663».receivedSNR_nonneg`, `Papers.«arxiv-2511.18663».receivedSNR_eq_div`:
    end-to-end MISO effective channel, baseband received signal, and received SNR.
* **Jakes' Spatial Correlation Matrix & Rayleigh Channels**:
  - `Papers.«arxiv-2511.18663».paperGridCoord`, `Papers.«arxiv-2511.18663».rowMajorGridCoord`,
    `Papers.«arxiv-2511.18663».rowMajorGridCoord_injective`,
    `Papers.«arxiv-2511.18663».paperGridCoord_two_three_collision`: 3D grid coordinate indexing and
    comparison of the row-major divisor `M_h` against the source's `M_v` divisor.
  - `Papers.«arxiv-2511.18663».jakesCorrMatrix`,
    `Papers.«arxiv-2511.18663».jakesCorrMatrixComplex`,
    `Papers.«arxiv-2511.18663».jakesCorrMatrixComplex_posSemidef`,
    `Papers.«arxiv-2511.18663».tendsto_jakesCorrMatrix_compactRisConfig`: symmetry, Hermiticity,
    unit diagonal, trace `M`, entry bound `≤ 1`, unconditional Hermitian positive semidefiniteness
    via Bessel's integral representation, and unit-correlation limit as compact spacing `d → 0`.
  - `Papers.«arxiv-2511.18663».frisUserChannelLaw`,
    `Papers.«arxiv-2511.18663».bsFrisColumnLaw`,
    `Papers.«arxiv-2511.18663».map_norm_eval_frisUserChannelLaw`,
    `Papers.«arxiv-2511.18663».map_norm_eval_bsFrisColumnLaw`: spatially correlated proper complex
    Gaussian channel laws and exact Nakagami-`1` (Rayleigh) coordinate modulus distributions.

## Source correspondence

* `main.tex` (`arXiv:2511.18663v1`):
  - Section 2 (Fig. 1): `gridPoint2D`, `elementArea`, `totalAperture`,
    `surfaceCandidateGrid`, `subareaBlock`, `subareaByIndex`, `IsFeasiblePositionConfig`.
  - Section 2, Eq. (1): `phaseShiftMatrix`, `effectiveChannel`, `receivedSignal`.
  - Section 2, Eq. (2): `paperGridCoord`, `rowMajorGridCoord`, `jakesCorrMatrix`,
    `jakesCorrMatrixComplex`, `frisUserChannelLaw`, `bsFrisColumnLaw`.
  - Section 2, Eq. (3): `receivedSNR`, `receivedSNR_nonneg`,
    `receivedSNR_eq_div`.
  - Section 5: `conventionalRisConfig`, `compactRisConfig`.

## Formalization notes

* Section 2, Eq. (2) (`main.tex`, lines 220–224,
  `arXiv:2511.18663v1`): the 3D array coordinate vector for index `ζ ∈ {1, ..., M_h M_v}` is
  written as `u_ζ = [0, mod(ζ - 1, M_h) d_H, ⌊(ζ - 1) / M_v⌋ d_V]^T`, dividing by `M_v` rather
  than `M_h` in the vertical coordinate. When `M_h ≠ M_v`, distinct indices collide (formalized for
  `M_h = 2, M_v = 3` at `ζ = 0` and `ζ = 2` in `paperGridCoord_two_three_collision`), whereas
  dividing by `M_h` (`rowMajorGridCoord`) coincides with `paperGridCoord` when `M_h = M_v` and
  is injective for all `M_h, M_v` whenever `d_H > 0` and `d_V > 0`
  (`rowMajorGridCoord_injective`).
* Section 2 (`main.tex`, line 215): writes
  `g_m ~ CN(0_M, A β_1 R_(P))` for `m ∈ {1, ..., M}`, whereas `G ∈ ℂ^{M × L}` has `L` columns
  (modeled per column by `bsFrisColumnLaw`).
* Section 2, Eq. (2): `u_ζ` is written on a contiguous `M_h × M_v` grid, whereas `jakesCorrMatrix`
  generalizes directly to arbitrary selected positions `P` (agreeing with `rowMajorGridCoord` via
  `dist_rowMajorGridCoord_eq_dist_gridPoint2D`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix Topology

/-! ### 1. 2D Surface Grid, Subarea Partition & RIS/FRIS Spatial Layouts -/

/-- Centered 2D grid coordinate `((c + 1/2) d_H, (r + 1/2) d_V)` for row `r : ℕ` and column
`c : ℕ` with horizontal element width `dH` and vertical element height `dV`. -/
def gridPoint2D (dH dV : ℝ) (r c : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((c : ℝ) + 1 / 2) * dH, ((r : ℝ) + 1 / 2) * dV]

/-- Definitional unfolding of `gridPoint2D`. -/
lemma gridPoint2D_def (dH dV : ℝ) (r c : ℕ) :
    gridPoint2D dH dV r c = WithLp.toLp 2 ![((c : ℝ) + 1 / 2) * dH, ((r : ℝ) + 1 / 2) * dV] := by
  rfl

/-- Horizontal (`x`) coordinate of `gridPoint2D dH dV r c`. -/
@[simp, grind =]
lemma gridPoint2D_apply_zero (dH dV : ℝ) (r c : ℕ) :
    gridPoint2D dH dV r c 0 = ((c : ℝ) + 1 / 2) * dH := by rfl

/-- Vertical (`y`) coordinate of `gridPoint2D dH dV r c`. -/
@[simp, grind =]
lemma gridPoint2D_apply_one (dH dV : ℝ) (r c : ℕ) :
    gridPoint2D dH dV r c 1 = ((r : ℝ) + 1 / 2) * dV := by rfl

private lemma dist_euclideanTwo_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_euclideanThree_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma one_le_abs_nat_sub {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - b| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · exact absurd rfl h
  · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

/-- `gridPoint2D dH dV` is injective on `(r, c) : ℕ × ℕ` whenever `dH ≠ 0` and `dV ≠ 0`. -/
theorem gridPoint2D_injective {dH dV : ℝ} (hdH : dH ≠ 0) (hdV : dV ≠ 0) :
    Function.Injective (fun p : ℕ × ℕ ↦ gridPoint2D dH dV p.1 p.2) := by
  rintro ⟨r₁, c₁⟩ ⟨r₂, c₂⟩ h
  have h0 : ((c₁ : ℝ) + 1 / 2) * dH = ((c₂ : ℝ) + 1 / 2) * dH := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : ((r₁ : ℝ) + 1 / 2) * dV = ((r₂ : ℝ) + 1 / 2) * dV := by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  have hc : c₁ = c₂ := Nat.cast_injective (add_right_cancel (mul_right_cancel₀ hdH h0))
  have hr : r₁ = r₂ := Nat.cast_injective (add_right_cancel (mul_right_cancel₀ hdV h1))
  exact Prod.ext hr hc

/-- Equality characterization for `gridPoint2D` when `dH ≠ 0` and `dV ≠ 0`. -/
theorem gridPoint2D_eq_iff {dH dV : ℝ} (hdH : dH ≠ 0) (hdV : dV ≠ 0) (r₁ c₁ r₂ c₂ : ℕ) :
    gridPoint2D dH dV r₁ c₁ = gridPoint2D dH dV r₂ c₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ Prod.mk.inj (gridPoint2D_injective hdH hdV h), ?_⟩
  rintro ⟨rfl, rfl⟩
  rfl

/-- Centered grid points with `r < Nv` and `c < Nh` lie strictly inside
`(0, Nh * dH) × (0, Nv * dV)` when `0 < dH` and `0 < dV`. -/
theorem gridPoint2D_mem_open_rect {Nh Nv r c : ℕ} {dH dV : ℝ}
    (hdH : 0 < dH) (hdV : 0 < dV) (hr : r < Nv) (hc : c < Nh) :
    0 < gridPoint2D dH dV r c 0 ∧ gridPoint2D dH dV r c 0 < (Nh : ℝ) * dH ∧
      0 < gridPoint2D dH dV r c 1 ∧ gridPoint2D dH dV r c 1 < (Nv : ℝ) * dV := by
  have hc' : (c : ℝ) + 1 ≤ (Nh : ℝ) := by exact_mod_cast hc
  have hr' : (r : ℝ) + 1 ≤ (Nv : ℝ) := by exact_mod_cast hr
  simp only [gridPoint2D_apply_zero, gridPoint2D_apply_one]
  exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

/-- Euclidean distance between two grid points. -/
theorem dist_gridPoint2D (dH dV : ℝ) (r₁ c₁ r₂ c₂ : ℕ) :
    dist (gridPoint2D dH dV r₁ c₁) (gridPoint2D dH dV r₂ c₂) =
      Real.sqrt ((((c₁ : ℝ) - c₂) * dH) ^ 2 + (((r₁ : ℝ) - r₂) * dV) ^ 2) := by
  rw [dist_euclideanTwo_eq]
  simp only [gridPoint2D_apply_zero, gridPoint2D_apply_one]
  congr 2 <;> ring

/-- Horizontal coordinate separation is bounded above by Euclidean distance. -/
theorem abs_sub_horiz_le_dist_gridPoint2D (dH dV : ℝ) (r₁ c₁ r₂ c₂ : ℕ) :
    |((c₁ : ℝ) - c₂) * dH| ≤ dist (gridPoint2D dH dV r₁ c₁) (gridPoint2D dH dV r₂ c₂) := by
  rw [dist_gridPoint2D, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- Vertical coordinate separation is bounded above by Euclidean distance. -/
theorem abs_sub_vert_le_dist_gridPoint2D (dH dV : ℝ) (r₁ c₁ r₂ c₂ : ℕ) :
    |((r₁ : ℝ) - r₂) * dV| ≤ dist (gridPoint2D dH dV r₁ c₁) (gridPoint2D dH dV r₂ c₂) := by
  rw [dist_gridPoint2D, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Distance between two grid points on the same row. -/
theorem dist_gridPoint2D_same_row (dH dV : ℝ) (r c₁ c₂ : ℕ) :
    dist (gridPoint2D dH dV r c₁) (gridPoint2D dH dV r c₂) = |(c₁ : ℝ) - c₂| * |dH| := by
  rw [dist_gridPoint2D]
  simp [Real.sqrt_sq_eq_abs, abs_mul]

/-- Distance between two grid points on the same column. -/
theorem dist_gridPoint2D_same_col (dH dV : ℝ) (r₁ r₂ c : ℕ) :
    dist (gridPoint2D dH dV r₁ c) (gridPoint2D dH dV r₂ c) = |(r₁ : ℝ) - r₂| * |dV| := by
  rw [dist_gridPoint2D]
  simp [Real.sqrt_sq_eq_abs, abs_mul]

/-- Any two distinct grid points are separated by at least `min dH dV` when `0 < dH` and
`0 < dV`. -/
theorem min_spacing_le_dist_gridPoint2D {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    {r₁ c₁ r₂ c₂ : ℕ} (hne : (r₁, c₁) ≠ (r₂, c₂)) :
    min dH dV ≤ dist (gridPoint2D dH dV r₁ c₁) (gridPoint2D dH dV r₂ c₂) := by
  by_cases hc : c₁ = c₂
  · subst hc
    have hr : r₁ ≠ r₂ := fun h ↦ hne (Prod.ext h rfl)
    calc min dH dV ≤ dV := min_le_right dH dV
      _ = 1 * |dV| := by rw [one_mul, abs_of_pos hdV]
      _ ≤ |(r₁ : ℝ) - r₂| * |dV| :=
          mul_le_mul_of_nonneg_right (one_le_abs_nat_sub hr) (abs_nonneg dV)
      _ = dist (gridPoint2D dH dV r₁ c₁) (gridPoint2D dH dV r₂ c₁) :=
          (dist_gridPoint2D_same_col dH dV r₁ r₂ c₁).symm
  · calc min dH dV ≤ dH := min_le_left dH dV
      _ = 1 * |dH| := by rw [one_mul, abs_of_pos hdH]
      _ ≤ |(c₁ : ℝ) - c₂| * |dH| :=
          mul_le_mul_of_nonneg_right (one_le_abs_nat_sub hc) (abs_nonneg dH)
      _ = |((c₁ : ℝ) - c₂) * dH| := (abs_mul _ _).symm
      _ ≤ dist (gridPoint2D dH dV r₁ c₁) (gridPoint2D dH dV r₂ c₂) :=
          abs_sub_horiz_le_dist_gridPoint2D dH dV r₁ c₁ r₂ c₂

/-- Area `A = d_H d_V` of a single preset FRIS element. -/
def elementArea (dH dV : ℝ) : ℝ := dH * dV

/-- Definitional unfolding of `elementArea`. -/
lemma elementArea_def (dH dV : ℝ) : elementArea dH dV = dH * dV := by rfl

/-- Total physical aperture area `A_T = N × A = (N_h N_v)(d_H d_V)` of an `N_h × N_v` surface. -/
def totalAperture (Nh Nv : ℕ) (dH dV : ℝ) : ℝ := (Nh * Nv : ℝ) * (dH * dV)

/-- Definitional unfolding of `totalAperture`. -/
lemma totalAperture_def (Nh Nv : ℕ) (dH dV : ℝ) :
    totalAperture Nh Nv dH dV = (Nh * Nv : ℝ) * (dH * dV) := by rfl

/-- `totalAperture` equals `(Nh * Nv) * elementArea dH dV`. -/
lemma totalAperture_eq_mul_elementArea (Nh Nv : ℕ) (dH dV : ℝ) :
    totalAperture Nh Nv dH dV = (Nh * Nv : ℝ) * elementArea dH dV := by rfl

/-- `totalAperture` equals horizontal span `(Nh * dH)` times vertical span `(Nv * dV)`. -/
lemma totalAperture_eq_width_mul_height (Nh Nv : ℕ) (dH dV : ℝ) :
    totalAperture Nh Nv dH dV = ((Nh : ℝ) * dH) * ((Nv : ℝ) * dV) := by
  simp only [totalAperture]
  ring

/-- Positivity of `elementArea` for positive element dimensions. -/
lemma elementArea_pos {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV) : 0 < elementArea dH dV :=
  mul_pos hdH hdV

/-- Positivity of `totalAperture` for positive grid counts and element dimensions. -/
lemma totalAperture_pos {Nh Nv : ℕ} {dH dV : ℝ}
    (hNh : 0 < Nh) (hNv : 0 < Nv) (hdH : 0 < dH) (hdV : 0 < dV) :
    0 < totalAperture Nh Nv dH dV := by
  unfold totalAperture
  positivity

/-- Full 2D set `𝒞` of `N_h × N_v` candidate preset positions across the FRIS aperture. -/
def surfaceCandidateGrid (Nh Nv : ℕ) (dH dV : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.image _ _ (Classical.decEq _)
    (fun p : ℕ × ℕ ↦ gridPoint2D dH dV p.1 p.2) ((Finset.range Nv) ×ˢ (Finset.range Nh))

/-- Definitional unfolding of `surfaceCandidateGrid`. -/
lemma surfaceCandidateGrid_def (Nh Nv : ℕ) (dH dV : ℝ) :
    surfaceCandidateGrid Nh Nv dH dV =
      @Finset.image _ _ (Classical.decEq _)
        (fun p : ℕ × ℕ ↦ gridPoint2D dH dV p.1 p.2)
        ((Finset.range Nv) ×ˢ (Finset.range Nh)) := by
  rfl

/-- Membership characterization for `surfaceCandidateGrid`. -/
theorem mem_surfaceCandidateGrid_iff {Nh Nv : ℕ} {dH dV : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ surfaceCandidateGrid Nh Nv dH dV ↔
      ∃ r < Nv, ∃ c < Nh, gridPoint2D dH dV r c = x := by
  simp only [surfaceCandidateGrid, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]
  exact ⟨fun ⟨r, c, ⟨hr, hc⟩, h⟩ ↦ ⟨r, hr, c, hc, h⟩, fun ⟨r, hr, c, hc, h⟩ ↦ ⟨r, c, ⟨hr, hc⟩, h⟩⟩

/-- Every grid point `(r, c)` with `r < Nv` and `c < Nh` belongs to `surfaceCandidateGrid`. -/
theorem gridPoint2D_mem_surfaceCandidateGrid {Nh Nv r c : ℕ} (dH dV : ℝ)
    (hr : r < Nv) (hc : c < Nh) :
    gridPoint2D dH dV r c ∈ surfaceCandidateGrid Nh Nv dH dV :=
  mem_surfaceCandidateGrid_iff.mpr ⟨r, hr, c, hc, rfl⟩

/-- When `0 < dH` and `0 < dV`, the candidate grid has exact cardinality `Nh * Nv`. -/
theorem card_surfaceCandidateGrid {Nh Nv : ℕ} {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV) :
    (surfaceCandidateGrid Nh Nv dH dV).card = Nh * Nv := by
  unfold surfaceCandidateGrid
  have hcard := @Finset.card_image_of_injective _ _ _
    (Classical.decEq (EuclideanSpace ℝ (Fin 2)))
    ((Finset.range Nv) ×ˢ (Finset.range Nh))
    (gridPoint2D_injective hdH.ne' hdV.ne')
  rw [hcard, Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]

/-- Subarea block `𝒮_{r₀, c₀}` consisting of `q_v × q_h` preset grid positions starting at
block row `r₀` and block column `c₀`. -/
def subareaBlock (qh qv : ℕ) (dH dV : ℝ) (r₀ c₀ : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  @Finset.image _ _ (Classical.decEq _)
    (fun p : ℕ × ℕ ↦ gridPoint2D dH dV (r₀ * qv + p.1) (c₀ * qh + p.2))
    ((Finset.range qv) ×ˢ (Finset.range qh))

/-- Definitional unfolding of `subareaBlock`. -/
lemma subareaBlock_def (qh qv : ℕ) (dH dV : ℝ) (r₀ c₀ : ℕ) :
    subareaBlock qh qv dH dV r₀ c₀ =
      @Finset.image _ _ (Classical.decEq _)
        (fun p : ℕ × ℕ ↦ gridPoint2D dH dV (r₀ * qv + p.1) (c₀ * qh + p.2))
        ((Finset.range qv) ×ˢ (Finset.range qh)) := by
  rfl

/-- Membership characterization for `subareaBlock`. -/
theorem mem_subareaBlock_iff {qh qv r₀ c₀ : ℕ} {dH dV : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ subareaBlock qh qv dH dV r₀ c₀ ↔
      ∃ dr < qv, ∃ dc < qh, gridPoint2D dH dV (r₀ * qv + dr) (c₀ * qh + dc) = x := by
  simp only [subareaBlock, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  exact ⟨fun ⟨dr, dc, ⟨hdr, hdc⟩, h⟩ ↦ ⟨dr, hdr, dc, hdc, h⟩,
    fun ⟨dr, hdr, dc, hdc, h⟩ ↦ ⟨dr, dc, ⟨hdr, hdc⟩, h⟩⟩

/-- Every local offset `(dr, dc)` with `dr < qv` and `dc < qh` lies in `subareaBlock`. -/
theorem gridPoint2D_mem_subareaBlock {qh qv r₀ c₀ dr dc : ℕ} (dH dV : ℝ)
    (hdr : dr < qv) (hdc : dc < qh) :
    gridPoint2D dH dV (r₀ * qv + dr) (c₀ * qh + dc) ∈ subareaBlock qh qv dH dV r₀ c₀ :=
  mem_subareaBlock_iff.mpr ⟨dr, hdr, dc, hdc, rfl⟩

/-- Each subarea block has cardinality `qv * qh` when `0 < dH` and `0 < dV`. -/
theorem card_subareaBlock {qh qv r₀ c₀ : ℕ} {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV) :
    (subareaBlock qh qv dH dV r₀ c₀).card = qv * qh := by
  unfold subareaBlock
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦
      gridPoint2D dH dV (r₀ * qv + p.1) (c₀ * qh + p.2)) := by
    rintro ⟨dr₁, dc₁⟩ ⟨dr₂, dc₂⟩ h
    obtain ⟨hr, hc⟩ := (gridPoint2D_eq_iff hdH.ne' hdV.ne' _ _ _ _).mp h
    exact Prod.ext (Nat.add_left_cancel hr) (Nat.add_left_cancel hc)
  have hcard := @Finset.card_image_of_injective _ _ _
    (Classical.decEq (EuclideanSpace ℝ (Fin 2)))
    ((Finset.range qv) ×ˢ (Finset.range qh)) hinj
  rw [hcard, Finset.card_product, Finset.card_range, Finset.card_range]

/-- Every subarea block `(r₀, c₀)` with `r₀ < Mv` and `c₀ < Mh` is contained in the full
`(qh * Mh) × (qv * Mv)` candidate grid. -/
theorem subareaBlock_subset_surfaceCandidateGrid {Mh Mv qh qv r₀ c₀ : ℕ} {dH dV : ℝ}
    (hr₀ : r₀ < Mv) (hc₀ : c₀ < Mh) :
    subareaBlock qh qv dH dV r₀ c₀ ⊆ surfaceCandidateGrid (qh * Mh) (qv * Mv) dH dV := by
  intro x hx
  obtain ⟨dr, hdr, dc, hdc, rfl⟩ := mem_subareaBlock_iff.mp hx
  have hr : r₀ * qv + dr < qv * Mv := by
    calc r₀ * qv + dr < r₀ * qv + qv := Nat.add_lt_add_left hdr _
      _ = (r₀ + 1) * qv := (Nat.succ_mul r₀ qv).symm
      _ ≤ Mv * qv := Nat.mul_le_mul_right qv hr₀
      _ = qv * Mv := mul_comm Mv qv
  have hc : c₀ * qh + dc < qh * Mh := by
    calc c₀ * qh + dc < c₀ * qh + qh := Nat.add_lt_add_left hdc _
      _ = (c₀ + 1) * qh := (Nat.succ_mul c₀ qh).symm
      _ ≤ Mh * qh := Nat.mul_le_mul_right qh hc₀
      _ = qh * Mh := mul_comm Mh qh
  exact gridPoint2D_mem_surfaceCandidateGrid dH dV hr hc

/-- Distinct subarea blocks are pairwise disjoint whenever `0 < dH` and `0 < dV`. -/
theorem subareaBlock_disjoint {qh qv r₀ c₀ r₁ c₁ : ℕ} {dH dV : ℝ}
    (hdH : 0 < dH) (hdV : 0 < dV) (hne : (r₀, c₀) ≠ (r₁, c₁)) :
    Disjoint (subareaBlock qh qv dH dV r₀ c₀) (subareaBlock qh qv dH dV r₁ c₁) := by
  rw [Finset.disjoint_left]
  intro x hx₀ hx₁
  obtain ⟨dr₀, hdr₀, dc₀, hdc₀, rfl⟩ := mem_subareaBlock_iff.mp hx₀
  obtain ⟨dr₁, hdr₁, dc₁, hdc₁, heq⟩ := mem_subareaBlock_iff.mp hx₁
  obtain ⟨hr, hc⟩ := (gridPoint2D_eq_iff hdH.ne' hdV.ne' _ _ _ _).mp heq.symm
  have hr₀ : r₀ = r₁ := by
    have hdiv := congrArg (· / qv) hr
    rwa [mul_comm r₀ qv, mul_comm r₁ qv, Nat.mul_add_div (Nat.zero_lt_of_lt hdr₀),
      Nat.mul_add_div (Nat.zero_lt_of_lt hdr₁),
      Nat.div_eq_of_lt hdr₀, Nat.div_eq_of_lt hdr₁, add_zero, add_zero] at hdiv
  have hc₀ : c₀ = c₁ := by
    have hdiv := congrArg (· / qh) hc
    rwa [mul_comm c₀ qh, mul_comm c₁ qh, Nat.mul_add_div (Nat.zero_lt_of_lt hdc₀),
      Nat.mul_add_div (Nat.zero_lt_of_lt hdc₁),
      Nat.div_eq_of_lt hdc₀, Nat.div_eq_of_lt hdc₁, add_zero, add_zero] at hdiv
  exact hne (Prod.ext hr₀ hc₀)

/-- The `Mv * Mh` subarea blocks partition the full `(qh * Mh) × (qv * Mv)` candidate grid. -/
theorem biUnion_subareaBlock (Mh Mv qh qv : ℕ) (dH dV : ℝ) :
    ((Finset.range Mv) ×ˢ (Finset.range Mh)).biUnion
        (fun b ↦ subareaBlock qh qv dH dV b.1 b.2) =
      surfaceCandidateGrid (qh * Mh) (qv * Mv) dH dV := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨r₀, c₀⟩, hb, hx⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hb
    exact subareaBlock_subset_surfaceCandidateGrid hb.1 hb.2 hx
  · intro hx
    obtain ⟨r, hr, c, hc, rfl⟩ := mem_surfaceCandidateGrid_iff.mp hx
    have hqv : 0 < qv := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
    have hqh : 0 < qh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hc
    refine ⟨(r / qv, c / qh), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_range.mpr ?_⟩, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hr)
    · exact Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hc)
    · rw [mem_subareaBlock_iff]
      refine ⟨r % qv, Nat.mod_lt r hqv, c % qh, Nat.mod_lt c hqh, ?_⟩
      dsimp only
      rw [Nat.div_add_mod' r qv, Nat.div_add_mod' c qh]

/-- Linearly indexed subarea `𝒮_m` (`m : Fin (Mh * Mv)`) in row-major order over `Mh` columns
and `Mv` rows of subareas. -/
def subareaByIndex (Mh Mv qh qv : ℕ) (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  subareaBlock qh qv dH dV ((m : ℕ) / Mh) ((m : ℕ) % Mh)

/-- Definitional unfolding of `subareaByIndex`. -/
lemma subareaByIndex_def (Mh Mv qh qv : ℕ) (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    subareaByIndex Mh Mv qh qv dH dV m =
      subareaBlock qh qv dH dV ((m : ℕ) / Mh) ((m : ℕ) % Mh) := by
  rfl

/-- Cardinality of each linearly indexed subarea is `qv * qh`. -/
theorem card_subareaByIndex {Mh Mv qh qv : ℕ} {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (m : Fin (Mh * Mv)) :
    (subareaByIndex Mh Mv qh qv dH dV m).card = qv * qh :=
  card_subareaBlock hdH hdV

/-- Every linearly indexed subarea is a subset of the full candidate grid. -/
theorem subareaByIndex_subset_surfaceCandidateGrid {Mh Mv qh qv : ℕ} {dH dV : ℝ}
    (m : Fin (Mh * Mv)) :
    subareaByIndex Mh Mv qh qv dH dV m ⊆ surfaceCandidateGrid (qh * Mh) (qv * Mv) dH dV := by
  have hm := m.isLt
  have hMh : 0 < Mh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
  exact subareaBlock_subset_surfaceCandidateGrid (Nat.div_lt_of_lt_mul hm) (Nat.mod_lt m hMh)

/-- Linearly indexed subareas are pairwise disjoint when `0 < dH` and `0 < dV`. -/
theorem pairwise_disjoint_subareaByIndex {Mh Mv qh qv : ℕ} {dH dV : ℝ}
    (hdH : 0 < dH) (hdV : 0 < dV) :
    Pairwise fun m₁ m₂ ↦ Disjoint (subareaByIndex Mh Mv qh qv dH dV m₁)
      (subareaByIndex Mh Mv qh qv dH dV m₂) := by
  intro m₁ m₂ hne
  apply subareaBlock_disjoint hdH hdV
  intro heq
  obtain ⟨hdiv, hmod⟩ := Prod.mk.inj heq
  apply hne (Fin.ext _)
  rw [← Nat.div_add_mod m₁ Mh, ← Nat.div_add_mod m₂ Mh, hdiv, hmod]

/-- The union of all `Mh * Mv` linearly indexed subareas equals the full candidate grid. -/
theorem biUnion_subareaByIndex (Mh Mv qh qv : ℕ) (dH dV : ℝ) :
    Finset.univ.biUnion (subareaByIndex Mh Mv qh qv dH dV) =
      surfaceCandidateGrid (qh * Mh) (qv * Mv) dH dV := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨m, _, hx⟩
    exact subareaByIndex_subset_surfaceCandidateGrid m hx
  · intro hx
    obtain ⟨r, hr, c, hc, rfl⟩ := mem_surfaceCandidateGrid_iff.mp hx
    have hqv : 0 < qv := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hr
    have hqh : 0 < qh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hc
    have hMh : 0 < Mh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hc
    have hr₀ : r / qv < Mv := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hr)
    have hc₀ : c / qh < Mh := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hc)
    have hm_lt : (r / qv) * Mh + c / qh < Mh * Mv := by
      calc (r / qv) * Mh + c / qh < (r / qv) * Mh + Mh := Nat.add_lt_add_left hc₀ _
        _ = (r / qv + 1) * Mh := (Nat.succ_mul (r / qv) Mh).symm
        _ ≤ Mv * Mh := Nat.mul_le_mul_right Mh hr₀
        _ = Mh * Mv := mul_comm Mv Mh
    let m : Fin (Mh * Mv) := ⟨(r / qv) * Mh + c / qh, hm_lt⟩
    refine ⟨m, Finset.mem_univ m, ?_⟩
    have hm_div : (m : ℕ) / Mh = r / qv := by
      dsimp only [m]
      rw [mul_comm (r / qv) Mh, Nat.mul_add_div hMh, Nat.div_eq_of_lt hc₀, add_zero]
    have hm_mod : (m : ℕ) % Mh = c / qh := by
      dsimp only [m]
      rw [mul_comm (r / qv) Mh, Nat.mul_add_mod, Nat.mod_eq_of_lt hc₀]
    rw [subareaByIndex, hm_div, hm_mod, mem_subareaBlock_iff]
    refine ⟨r % qv, Nat.mod_lt r hqv, c % qh, Nat.mod_lt c hqh, ?_⟩
    rw [Nat.div_add_mod' r qv, Nat.div_add_mod' c qh]

/-- Conventional RIS layout: `M = M_h * M_v` fixed elements placed at the center grid positions
`(r₀ * q_v + ⌊q_v / 2⌋, c₀ * q_h + ⌊q_h / 2⌋)` of the `M` subareas spanning the full aperture. -/
def conventionalRisConfig (Mh Mv qh qv : ℕ) (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    EuclideanSpace ℝ (Fin 2) :=
  gridPoint2D dH dV (((m : ℕ) / Mh) * qv + qv / 2) (((m : ℕ) % Mh) * qh + qh / 2)

/-- Definitional unfolding of `conventionalRisConfig`. -/
lemma conventionalRisConfig_def (Mh Mv qh qv : ℕ) (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    conventionalRisConfig Mh Mv qh qv dH dV m =
      gridPoint2D dH dV (((m : ℕ) / Mh) * qv + qv / 2) (((m : ℕ) % Mh) * qh + qh / 2) := by
  rfl

/-- Each Conventional RIS element belongs to its assigned subarea whenever `0 < qh` and
`0 < qv`. -/
theorem conventionalRisConfig_mem_subareaByIndex {Mh Mv qh qv : ℕ} (hqh : 0 < qh) (hqv : 0 < qv)
    (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    conventionalRisConfig Mh Mv qh qv dH dV m ∈ subareaByIndex Mh Mv qh qv dH dV m :=
  gridPoint2D_mem_subareaBlock dH dV (Nat.div_lt_self hqv one_lt_two)
    (Nat.div_lt_self hqh one_lt_two)

/-- Each Conventional RIS element belongs to the full candidate grid. -/
theorem conventionalRisConfig_mem_surfaceCandidateGrid {Mh Mv qh qv : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    conventionalRisConfig Mh Mv qh qv dH dV m ∈
      surfaceCandidateGrid (qh * Mh) (qv * Mv) dH dV :=
  subareaByIndex_subset_surfaceCandidateGrid m
    (conventionalRisConfig_mem_subareaByIndex hqh hqv dH dV m)

/-- For odd subarea dimensions `qh, qv`, `conventionalRisConfig` coincides with the exact
continuous geometric center of each subarea rectangle. -/
theorem conventionalRisConfig_eq_geometric_center {Mh Mv qh qv : ℕ}
    (hqh : Odd qh) (hqv : Odd qv) (dH dV : ℝ) (m : Fin (Mh * Mv)) :
    conventionalRisConfig Mh Mv qh qv dH dV m =
      WithLp.toLp 2 ![((((m : ℕ) % Mh : ℕ) : ℝ) + 1 / 2) * ((qh : ℝ) * dH),
        ((((m : ℕ) / Mh : ℕ) : ℝ) + 1 / 2) * ((qv : ℝ) * dV)] := by
  obtain ⟨kh, rfl⟩ := hqh
  obtain ⟨kv, rfl⟩ := hqv
  ext i
  fin_cases i
  · simp only [conventionalRisConfig, gridPoint2D_apply_zero, Fin.zero_eta,
      Matrix.cons_val_zero]
    rw [show (2 * kh + 1) / 2 = kh by omega]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  · simp only [conventionalRisConfig, gridPoint2D_apply_one, Fin.mk_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (2 * kv + 1) / 2 = kv by omega]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

private lemma step_le_abs_sub_mul {a b q : ℕ} {d : ℝ} (hq : 0 < q) (hd : 0 < d) (hne : a ≠ b) :
    (q : ℝ) * d ≤ |(((a * q + q / 2 : ℕ) : ℝ) - ((b * q + q / 2 : ℕ) : ℝ)) * d| := by
  have hqd : (0 : ℝ) < (q : ℝ) * d := mul_pos (Nat.cast_pos.mpr hq) hd
  have hdiff : (((a * q + q / 2 : ℕ) : ℝ) - ((b * q + q / 2 : ℕ) : ℝ)) * d =
      ((a : ℝ) - (b : ℝ)) * ((q : ℝ) * d) := by
    simp only [Nat.cast_add, Nat.cast_mul]; ring
  rw [hdiff, abs_mul, abs_of_pos hqd]
  simpa using mul_le_mul_of_nonneg_right (one_le_abs_nat_sub hne) hqd.le

/-- Distinct elements in `conventionalRisConfig` are separated by at least `min (qh * dH) (qv * dV)`
when `0 < qh`, `0 < qv`, `0 < dH`, and `0 < dV`. -/
theorem min_subarea_spacing_le_dist_conventionalRisConfig {Mh Mv qh qv : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    {m₁ m₂ : Fin (Mh * Mv)} (hne : m₁ ≠ m₂) :
    min ((qh : ℝ) * dH) ((qv : ℝ) * dV) ≤
      dist (conventionalRisConfig Mh Mv qh qv dH dV m₁)
        (conventionalRisConfig Mh Mv qh qv dH dV m₂) := by
  by_cases hc : (m₁ : ℕ) % Mh = (m₂ : ℕ) % Mh
  · have hr : (m₁ : ℕ) / Mh ≠ (m₂ : ℕ) / Mh := by
      intro hdiv
      apply hne (Fin.ext _)
      rw [← Nat.div_add_mod m₁ Mh, ← Nat.div_add_mod m₂ Mh, hdiv, hc]
    exact (min_le_right _ _).trans ((step_le_abs_sub_mul hqv hdV hr).trans
      (abs_sub_vert_le_dist_gridPoint2D dH dV _ _ _ _))
  · exact (min_le_left _ _).trans ((step_le_abs_sub_mul hqh hdH hc).trans
      (abs_sub_horiz_le_dist_gridPoint2D dH dV _ _ _ _))

/-- Compact RIS layout: `M = M_h * M_v` elements arranged in a contiguous `M_h × M_v` rectangular
array with uniform inter-element spacing `dComp` (typically `dComp ≤ λ / 2`). -/
def compactRisConfig (Mh Mv : ℕ) (dComp : ℝ) (m : Fin (Mh * Mv)) :
    EuclideanSpace ℝ (Fin 2) :=
  gridPoint2D dComp dComp ((m : ℕ) / Mh) ((m : ℕ) % Mh)

/-- Definitional unfolding of `compactRisConfig`. -/
lemma compactRisConfig_def (Mh Mv : ℕ) (dComp : ℝ) (m : Fin (Mh * Mv)) :
    compactRisConfig Mh Mv dComp m =
      gridPoint2D dComp dComp ((m : ℕ) / Mh) ((m : ℕ) % Mh) := by
  rfl

/-- Every Compact RIS element lies in the contiguous `Mh × Mv` grid of spacing `dComp`. -/
theorem compactRisConfig_mem_surfaceCandidateGrid (Mh Mv : ℕ) (dComp : ℝ) (m : Fin (Mh * Mv)) :
    compactRisConfig Mh Mv dComp m ∈ surfaceCandidateGrid Mh Mv dComp dComp := by
  have hm := m.isLt
  have hMh : 0 < Mh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
  exact gridPoint2D_mem_surfaceCandidateGrid dComp dComp
    (Nat.div_lt_of_lt_mul hm) (Nat.mod_lt m hMh)

/-- `compactRisConfig` is injective whenever `dComp ≠ 0`. -/
theorem compactRisConfig_injective (Mh Mv : ℕ) {dComp : ℝ} (hd : dComp ≠ 0) :
    Function.Injective (compactRisConfig Mh Mv dComp) := by
  intro a b hab
  obtain ⟨hdiv, hmod⟩ := (gridPoint2D_eq_iff hd hd _ _ _ _).mp hab
  apply Fin.ext
  rw [← Nat.div_add_mod a Mh, ← Nat.div_add_mod b Mh, hdiv, hmod]

/-- Horizontally adjacent elements in `compactRisConfig` have exact spacing `dComp`. -/
theorem dist_compactRisConfig_adj_horiz {Mh Mv : ℕ} {dComp : ℝ} (hd : 0 ≤ dComp)
    {a b : Fin (Mh * Mv)} (hrow : (a : ℕ) / Mh = (b : ℕ) / Mh)
    (hcol : (a : ℕ) % Mh + 1 = (b : ℕ) % Mh) :
    dist (compactRisConfig Mh Mv dComp a) (compactRisConfig Mh Mv dComp b) = dComp := by
  unfold compactRisConfig
  rw [hrow, dist_gridPoint2D_same_row, ← hcol, Nat.cast_add, Nat.cast_one,
    abs_of_neg (by linarith), abs_of_nonneg hd]
  ring

/-- Vertically adjacent elements in `compactRisConfig` have exact spacing `dComp`. -/
theorem dist_compactRisConfig_adj_vert {Mh Mv : ℕ} {dComp : ℝ} (hd : 0 ≤ dComp)
    {a b : Fin (Mh * Mv)} (hrow : (a : ℕ) / Mh + 1 = (b : ℕ) / Mh)
    (hcol : (a : ℕ) % Mh = (b : ℕ) % Mh) :
    dist (compactRisConfig Mh Mv dComp a) (compactRisConfig Mh Mv dComp b) = dComp := by
  unfold compactRisConfig
  rw [hcol, dist_gridPoint2D_same_col, ← hrow, Nat.cast_add, Nat.cast_one,
    abs_of_neg (by linarith), abs_of_nonneg hd]
  ring

/-- Under sub-wavelength spacing `0 ≤ dComp ≤ lam / 2`, horizontally adjacent elements in
`compactRisConfig` are separated by at most `lam / 2`. -/
theorem dist_compactRisConfig_adj_horiz_le {Mh Mv : ℕ} {dComp lam : ℝ}
    (hd : 0 ≤ dComp) (hsub : dComp ≤ lam / 2) {a b : Fin (Mh * Mv)}
    (hrow : (a : ℕ) / Mh = (b : ℕ) / Mh) (hcol : (a : ℕ) % Mh + 1 = (b : ℕ) % Mh) :
    dist (compactRisConfig Mh Mv dComp a) (compactRisConfig Mh Mv dComp b) ≤ lam / 2 :=
  (dist_compactRisConfig_adj_horiz hd hrow hcol).trans_le hsub

/-- Pairwise distance between any two Compact RIS elements is bounded by `(Mh + Mv) * dComp`
when `0 ≤ dComp`. -/
theorem dist_compactRisConfig_le_mul {Mh Mv : ℕ} {dComp : ℝ} (hd : 0 ≤ dComp)
    (a b : Fin (Mh * Mv)) :
    dist (compactRisConfig Mh Mv dComp a) (compactRisConfig Mh Mv dComp b) ≤
      ((Mh : ℝ) + (Mv : ℝ)) * dComp := by
  have ha := a.isLt
  have hb := b.isLt
  have hMh : 0 < Mh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at ha
  let dx : ℝ := (((a : ℕ) % Mh : ℕ) : ℝ) - (((b : ℕ) % Mh : ℕ) : ℝ)
  let dy : ℝ := (((a : ℕ) / Mh : ℕ) : ℝ) - (((b : ℕ) / Mh : ℕ) : ℝ)
  have hca : (((a : ℕ) % Mh : ℕ) : ℝ) ≤ Mh := Nat.cast_le.mpr (Nat.mod_lt a hMh).le
  have hcb : (((b : ℕ) % Mh : ℕ) : ℝ) ≤ Mh := Nat.cast_le.mpr (Nat.mod_lt b hMh).le
  have hra : (((a : ℕ) / Mh : ℕ) : ℝ) ≤ Mv := Nat.cast_le.mpr (Nat.div_lt_of_lt_mul ha).le
  have hrb : (((b : ℕ) / Mh : ℕ) : ℝ) ≤ Mv := Nat.cast_le.mpr (Nat.div_lt_of_lt_mul hb).le
  have hdx : |dx| ≤ Mh := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) ((b : ℕ) % Mh)],
    by linarith [Nat.cast_nonneg (α := ℝ) ((a : ℕ) % Mh)]⟩
  have hdy : |dy| ≤ Mv := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) ((b : ℕ) / Mh)],
    by linarith [Nat.cast_nonneg (α := ℝ) ((a : ℕ) / Mh)]⟩
  unfold compactRisConfig
  rw [dist_gridPoint2D]
  have hsq : (dx * dComp) ^ 2 + (dy * dComp) ^ 2 ≤ (((Mh : ℝ) + (Mv : ℝ)) * dComp) ^ 2 := by
    have h1 : |dx| ^ 2 ≤ (Mh : ℝ) ^ 2 := by nlinarith [abs_nonneg dx]
    have h2 : |dy| ^ 2 ≤ (Mv : ℝ) ^ 2 := by nlinarith [abs_nonneg dy]
    have hsum : |dx| ^ 2 + |dy| ^ 2 ≤ ((Mh : ℝ) + (Mv : ℝ)) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) Mh, Nat.cast_nonneg (α := ℝ) Mv]
    calc (dx * dComp) ^ 2 + (dy * dComp) ^ 2
        = (|dx| ^ 2 + |dy| ^ 2) * dComp ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
      _ ≤ ((Mh : ℝ) + (Mv : ℝ)) ^ 2 * dComp ^ 2 :=
          mul_le_mul_of_nonneg_right hsum (sq_nonneg dComp)
      _ = (((Mh : ℝ) + (Mv : ℝ)) * dComp) ^ 2 := (mul_pow _ _ _).symm
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- The Compact RIS aperture `M_h M_v dComp^2` is at most the full FRIS / Conventional RIS
aperture `(q_h M_h)(q_v M_v)(d_H d_V)` whenever `0 ≤ dComp`, `dComp ≤ q_h d_H`, and
`dComp ≤ q_v d_V` (covering sub-wavelength spacing `d_H = d_V = λ / 3`, `dComp = λ / 2`,
`q_h = q_v = 12`). -/
theorem totalAperture_compactRisConfig_le {Mh Mv qh qv : ℕ} {dComp dH dV : ℝ}
    (hd : 0 ≤ dComp) (hdH : dComp ≤ (qh : ℝ) * dH) (hdV : dComp ≤ (qv : ℝ) * dV) :
    totalAperture Mh Mv dComp dComp ≤ totalAperture (qh * Mh) (qv * Mv) dH dV := by
  simp only [totalAperture, Nat.cast_mul]
  have hd_prod : dComp * dComp ≤ ((qh : ℝ) * dH) * ((qv : ℝ) * dV) :=
    mul_le_mul hdH hdV hd (hd.trans hdH)
  have hM : (0 : ℝ) ≤ (Mh : ℝ) * (Mv : ℝ) := by positivity
  calc (Mh : ℝ) * (Mv : ℝ) * (dComp * dComp)
      ≤ ((Mh : ℝ) * (Mv : ℝ)) * (((qh : ℝ) * dH) * ((qv : ℝ) * dV)) :=
        mul_le_mul_of_nonneg_left hd_prod hM
    _ = ((qh : ℝ) * (Mh : ℝ)) * ((qv : ℝ) * (Mv : ℝ)) * (dH * dV) := by ring

/-- Feasibility predicate for an `M`-element FRIS position configuration `P : Fin M → ℝ²`
with subarea assignment `S : Fin M → Finset ℝ²` and minimum inter-element spacing `D`:
every element lies in its assigned subarea (`P m ∈ S m`) and distinct elements are separated by
at least `D` (`D ≤ dist (P m₁) (P m₂)` for `m₁ ≠ m₂`). -/
def IsFeasiblePositionConfig {M : ℕ} (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) (P : Fin M → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ m, P m ∈ S m) ∧ (∀ m₁ m₂, m₁ ≠ m₂ → D ≤ dist (P m₁) (P m₂))

/-- Definitional unfolding of `IsFeasiblePositionConfig`. -/
lemma isFeasiblePositionConfig_def {M : ℕ} (S : Fin M → Finset (EuclideanSpace ℝ (Fin 2)))
    (D : ℝ) (P : Fin M → EuclideanSpace ℝ (Fin 2)) :
    IsFeasiblePositionConfig S D P =
      ((∀ m, P m ∈ S m) ∧ (∀ m₁ m₂, m₁ ≠ m₂ → D ≤ dist (P m₁) (P m₂))) := by
  rfl

/-- Logical equivalence unfolding `IsFeasiblePositionConfig`. -/
@[simp, grind =]
theorem isFeasiblePositionConfig_iff {M : ℕ} {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))}
    {D : ℝ} {P : Fin M → EuclideanSpace ℝ (Fin 2)} :
    IsFeasiblePositionConfig S D P ↔
      (∀ m, P m ∈ S m) ∧ (∀ m₁ m₂, m₁ ≠ m₂ → D ≤ dist (P m₁) (P m₂)) :=
  Iff.rfl

/-- Each element in a feasible position configuration lies in its assigned subarea. -/
theorem IsFeasiblePositionConfig.mem_subarea {M : ℕ}
    {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsFeasiblePositionConfig S D P) (m : Fin M) :
    P m ∈ S m :=
  hP.1 m

/-- Distinct elements in a feasible position configuration satisfy `D ≤ dist (P m₁) (P m₂)`. -/
theorem IsFeasiblePositionConfig.min_dist {M : ℕ}
    {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsFeasiblePositionConfig S D P)
    {m₁ m₂ : Fin M} (hne : m₁ ≠ m₂) :
    D ≤ dist (P m₁) (P m₂) :=
  hP.2 m₁ m₂ hne

/-- Any feasible position configuration with strictly positive minimum spacing `0 < D` is
injective. -/
theorem IsFeasiblePositionConfig.injective_of_pos {M : ℕ}
    {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsFeasiblePositionConfig S D P) (hD : 0 < D) :
    Function.Injective P := by
  intro m₁ m₂ heq
  by_contra hne
  have hle := hP.2 m₁ m₂ hne
  rw [heq, dist_self] at hle
  linarith

/-- Any feasible position configuration over pairwise disjoint subareas is injective. -/
theorem IsFeasiblePositionConfig.injective_of_pairwiseDisjoint {M : ℕ}
    {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} (hP : IsFeasiblePositionConfig S D P)
    (hS : Pairwise fun m₁ m₂ ↦ Disjoint (S m₁) (S m₂)) :
    Function.Injective P := by
  intro m₁ m₂ heq
  by_contra hne
  exact Finset.disjoint_left.mp (hS hne) (hP.1 m₁) (heq ▸ hP.1 m₂)

/-- The image of a feasible position configuration with `0 < D` has exact cardinality `M`. -/
theorem IsFeasiblePositionConfig.card_image_eq_of_pos {M : ℕ}
    {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (hP : IsFeasiblePositionConfig S D P) (hD : 0 < D) :
    (Finset.univ.image P).card = M := by
  rw [Finset.card_image_of_injective _ (hP.injective_of_pos hD), Finset.card_univ, Fintype.card_fin]

/-- The image of a feasible position configuration over pairwise disjoint subareas has exact
cardinality `M`. -/
theorem IsFeasiblePositionConfig.card_image_eq_of_pairwiseDisjoint {M : ℕ}
    {S : Fin M → Finset (EuclideanSpace ℝ (Fin 2))} {D : ℝ}
    {P : Fin M → EuclideanSpace ℝ (Fin 2)} [DecidableEq (EuclideanSpace ℝ (Fin 2))]
    (hP : IsFeasiblePositionConfig S D P) (hS : Pairwise fun m₁ m₂ ↦ Disjoint (S m₁) (S m₂)) :
    (Finset.univ.image P).card = M := by
  rw [Finset.card_image_of_injective _ (hP.injective_of_pairwiseDisjoint hS),
    Finset.card_univ, Fintype.card_fin]

/-- `conventionalRisConfig` is a feasible position configuration whenever `0 < qh`, `0 < qv`,
`0 < dH`, `0 < dV`, and `D ≤ min (qh * dH) (qv * dV)`. -/
theorem isFeasiblePositionConfig_conventionalRisConfig {Mh Mv qh qv : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) :
    IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
      (conventionalRisConfig Mh Mv qh qv dH dV) :=
  ⟨fun m ↦ conventionalRisConfig_mem_subareaByIndex hqh hqv dH dV m, fun _ _ hne ↦
    hD.trans (min_subarea_spacing_le_dist_conventionalRisConfig hqh hqv hdH hdV hne)⟩

/-- Non-degenerate benchmark witness (`M = 4`, `2 × 2` subareas in a `4 × 4` grid with
`d_H = d_V = 1`, `D = 1`): `conventionalRisConfig 2 2 2 2 1 1` is feasible. -/
theorem isFeasiblePositionConfig_conventionalRis_witness :
    IsFeasiblePositionConfig (subareaByIndex 2 2 2 2 1 1) 1
      (conventionalRisConfig 2 2 2 2 1 1) := by
  apply isFeasiblePositionConfig_conventionalRisConfig (by decide) (by decide) zero_lt_one
    zero_lt_one
  norm_num

/-- Non-degenerate benchmark witness (`M = 4`, `2 × 2` subareas in a `4 × 4` grid with
`d_H = d_V = 1`, `D = 1`): the corner FRIS configuration is feasible. -/
theorem isFeasiblePositionConfig_fris_witness :
    IsFeasiblePositionConfig (subareaByIndex 2 2 2 2 1 1) 1
      (fun m : Fin (2 * 2) ↦ gridPoint2D 1 1 (((m : ℕ) / 2) * 2) (((m : ℕ) % 2) * 2)) := by
  refine ⟨fun m ↦ ?_, fun m₁ m₂ hne ↦ ?_⟩
  · simpa [subareaByIndex] using
      (gridPoint2D_mem_subareaBlock (qh := 2) (qv := 2) (r₀ := (m : ℕ) / 2)
        (c₀ := (m : ℕ) % 2) (dr := 0) (dc := 0) 1 1 (by decide) (by decide))
  · have hpair : (((m₁ : ℕ) / 2) * 2, ((m₁ : ℕ) % 2) * 2) ≠
        (((m₂ : ℕ) / 2) * 2, ((m₂ : ℕ) % 2) * 2) := by
      intro heq
      obtain ⟨hdiv, hmod⟩ := Prod.mk.inj heq
      apply hne (Fin.ext _)
      have hdiv' : (m₁ : ℕ) / 2 = (m₂ : ℕ) / 2 := by omega
      have hmod' : (m₁ : ℕ) % 2 = (m₂ : ℕ) % 2 := by omega
      rw [← Nat.div_add_mod m₁ 2, ← Nat.div_add_mod m₂ 2, hdiv', hmod']
    simpa using min_spacing_le_dist_gridPoint2D zero_lt_one zero_lt_one hpair

/-- The corner FRIS witness is strictly distinct from the Conventional RIS witness. -/
theorem fris_witness_ne_conventionalRis_witness :
    (fun m : Fin (2 * 2) ↦ gridPoint2D 1 1 (((m : ℕ) / 2) * 2) (((m : ℕ) % 2) * 2)) ≠
      conventionalRisConfig 2 2 2 2 1 1 := by
  intro heq
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0)
    (congrFun heq ⟨0, by decide⟩)
  simp [conventionalRisConfig] at h0

/-! ### 2. Baseband Signal, Phase-Shift Matrix & SNR -/

/-- Diagonal phase-shift matrix `Ψ_{(𝒫)} = diag(e^{j φ_1}, ..., e^{j φ_M})` induced by the
`M` active FRIS elements. -/
def phaseShiftMatrix {M : ℕ} (φ : Fin M → ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal (fun m ↦ Complex.exp (Complex.I * (φ m : ℂ)))

/-- Definitional unfolding of `phaseShiftMatrix`. -/
lemma phaseShiftMatrix_def {M : ℕ} (φ : Fin M → ℝ) :
    phaseShiftMatrix φ = Matrix.diagonal (fun m ↦ Complex.exp (Complex.I * (φ m : ℂ))) := by
  rfl

/-- Entry evaluation of `phaseShiftMatrix`. -/
@[simp]
lemma phaseShiftMatrix_apply {M : ℕ} (φ : Fin M → ℝ) (i j : Fin M) :
    phaseShiftMatrix φ i j = if i = j then Complex.exp (Complex.I * (φ i : ℂ)) else 0 := by
  simp [phaseShiftMatrix, Matrix.diagonal_apply]

/-- Zero phase shifts yield the identity matrix. -/
@[simp]
lemma phaseShiftMatrix_zero {M : ℕ} :
    phaseShiftMatrix (0 : Fin M → ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [phaseShiftMatrix, Matrix.one_apply, h]

/-- Multiplying two phase-shift matrices adds their phase vectors. -/
lemma phaseShiftMatrix_add {M : ℕ} (φ₁ φ₂ : Fin M → ℝ) :
    phaseShiftMatrix (φ₁ + φ₂) = phaseShiftMatrix φ₁ * phaseShiftMatrix φ₂ := by
  ext i j
  simp only [phaseShiftMatrix, Matrix.diagonal_mul_diagonal, Pi.add_apply, Complex.ofReal_add,
    mul_add, Complex.exp_add]

/-- Conjugate transpose of `phaseShiftMatrix φ` negates the phase vector. -/
lemma phaseShiftMatrix_conjTranspose {M : ℕ} (φ : Fin M → ℝ) :
    (phaseShiftMatrix φ)ᴴ = phaseShiftMatrix (-φ) := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  by_cases h : j = i
  · subst h
    simp only [phaseShiftMatrix_apply, ↓reduceIte, Pi.neg_apply, Complex.ofReal_neg]
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring_nf
  · simp [phaseShiftMatrix_apply, h, Ne.symm h]

/-- `phaseShiftMatrix φ` is unitary: `Ψᴴ * Ψ = 1`. -/
theorem phaseShiftMatrix_conjTranspose_mul_self {M : ℕ} (φ : Fin M → ℝ) :
    (phaseShiftMatrix φ)ᴴ * phaseShiftMatrix φ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, ← phaseShiftMatrix_add, neg_add_cancel, phaseShiftMatrix_zero]

/-- `phaseShiftMatrix φ` is unitary: `Ψ * Ψᴴ = 1`. -/
theorem phaseShiftMatrix_mul_conjTranspose_self {M : ℕ} (φ : Fin M → ℝ) :
    phaseShiftMatrix φ * (phaseShiftMatrix φ)ᴴ = 1 := by
  rw [phaseShiftMatrix_conjTranspose, ← phaseShiftMatrix_add, add_neg_cancel, phaseShiftMatrix_zero]

/-- `phaseShiftMatrix φ` belongs to `Matrix.unitaryGroup (Fin M) ℂ`. -/
theorem phaseShiftMatrix_mem_unitaryGroup {M : ℕ} (φ : Fin M → ℝ) :
    phaseShiftMatrix φ ∈ Matrix.unitaryGroup (Fin M) ℂ :=
  ⟨phaseShiftMatrix_conjTranspose_mul_self φ, phaseShiftMatrix_mul_conjTranspose_self φ⟩

/-- Action of `phaseShiftMatrix φ` on a vector `v : Fin M → ℂ`. -/
@[simp]
lemma phaseShiftMatrix_mulVec_apply {M : ℕ} (φ : Fin M → ℝ) (v : Fin M → ℂ) (m : Fin M) :
    (phaseShiftMatrix φ *ᵥ v) m = Complex.exp (Complex.I * (φ m : ℂ)) * v m := by
  simp [phaseShiftMatrix, Matrix.mulVec_diagonal]

/-- `phaseShiftMatrix φ` preserves coordinatewise complex modulus. -/
theorem norm_phaseShiftMatrix_mulVec_apply {M : ℕ} (φ : Fin M → ℝ) (v : Fin M → ℂ) (m : Fin M) :
    ‖(phaseShiftMatrix φ *ᵥ v) m‖ = ‖v m‖ := by
  rw [phaseShiftMatrix_mulVec_apply, norm_mul,
    show Complex.I * (φ m : ℂ) = ((φ m : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `phaseShiftMatrix φ` preserves squared Euclidean norm. -/
theorem sum_norm_sq_phaseShiftMatrix_mulVec {M : ℕ} (φ : Fin M → ℝ) (v : Fin M → ℂ) :
    ∑ m, ‖(phaseShiftMatrix φ *ᵥ v) m‖ ^ 2 = ∑ m, ‖v m‖ ^ 2 := by
  simp only [norm_phaseShiftMatrix_mulVec_apply]

/-- `phaseShiftMatrix φ` preserves the `EuclideanSpace ℂ (Fin M)` norm. -/
theorem norm_euclidean_phaseShiftMatrix_mulVec {M : ℕ} (φ : Fin M → ℝ) (v : Fin M → ℂ) :
    ‖(WithLp.toLp 2 (phaseShiftMatrix φ *ᵥ v) : EuclideanSpace ℂ (Fin M))‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin M))‖ := by
  simp only [EuclideanSpace.norm_eq, norm_phaseShiftMatrix_mulVec_apply]

/-- End-to-end effective MISO channel scalar `h_{(𝒫)}^H Ψ_{(𝒫)} G_{(𝒫)} w`. -/
def effectiveChannel {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) : ℂ :=
  star h ⬝ᵥ (phaseShiftMatrix φ *ᵥ (G *ᵥ w))

/-- Definitional unfolding of `effectiveChannel`. -/
lemma effectiveChannel_def {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h φ G w = star h ⬝ᵥ (phaseShiftMatrix φ *ᵥ (G *ᵥ w)) := by
  rfl

/-- Single-sum expansion of `effectiveChannel` over the `M` active FRIS elements. -/
theorem effectiveChannel_eq_single_sum {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h φ G w =
      ∑ m : Fin M, star (h m) * Complex.exp (Complex.I * (φ m : ℂ)) * (G *ᵥ w) m := by
  unfold effectiveChannel dotProduct
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.star_apply, phaseShiftMatrix_mulVec_apply, mul_assoc]

/-- Expanded double-sum formula for `effectiveChannel` over `m : Fin M` and `l : Fin L`. -/
theorem effectiveChannel_eq_sum {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h φ G w =
      ∑ m : Fin M, ∑ l : Fin L,
        star (h m) * Complex.exp (Complex.I * (φ m : ℂ)) * G m l * w l := by
  rw [effectiveChannel_eq_single_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Triangle-inequality upper bound on `‖effectiveChannel h φ G w‖`. -/
theorem norm_effectiveChannel_le_sum {M L : ℕ} (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    ‖effectiveChannel h φ G w‖ ≤ ∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖ := by
  rw [effectiveChannel_eq_single_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_star,
    show Complex.I * (φ m : ℂ) = ((φ m : ℝ) : ℂ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Baseband received signal `y_{(𝒫)} = √P h_{(𝒫)}^H Ψ_{(𝒫)} G_{(𝒫)} w x + n` (Eq. (1)). -/
def receivedSignal {M L : ℕ} (P : ℝ) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (x n : ℂ) : ℂ :=
  Real.sqrt P * effectiveChannel h φ G w * x + n

/-- Definitional unfolding of `receivedSignal`. -/
lemma receivedSignal_def {M L : ℕ} (P : ℝ) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (x n : ℂ) :
    receivedSignal P h φ G w x n = Real.sqrt P * effectiveChannel h φ G w * x + n := by
  rfl

/-- Noiseless received signal (`n = 0`). -/
@[simp]
lemma receivedSignal_zero_noise {M L : ℕ} (P : ℝ) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) (x : ℂ) :
    receivedSignal P h φ G w x 0 = Real.sqrt P * effectiveChannel h φ G w * x :=
  add_zero _

/-- Instantaneous received SNR `γ_{(𝒫)} = γ̄ |h_{(𝒫)}^H Ψ_{(𝒫)} G_{(𝒫)} w|^2` (Eq. (3)). -/
def receivedSNR {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) : ℝ :=
  γBar * ‖effectiveChannel h φ G w‖ ^ 2

/-- Definitional unfolding of `receivedSNR`. -/
lemma receivedSNR_def {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h φ G w = γBar * ‖effectiveChannel h φ G w‖ ^ 2 := by
  rfl

/-- Nonnegativity of `receivedSNR` for nonnegative average transmit SNR `γ̄ ≥ 0`. -/
theorem receivedSNR_nonneg {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    0 ≤ receivedSNR γBar h φ G w :=
  mul_nonneg hγ (sq_nonneg _)

/-- Expansion of `receivedSNR` when `γ̄ = P / σ^2`. -/
theorem receivedSNR_eq_div {M L : ℕ} (P σ : ℝ) (h : Fin M → ℂ) (φ : Fin M → ℝ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR (P / σ ^ 2) h φ G w = P / σ ^ 2 * ‖effectiveChannel h φ G w‖ ^ 2 := by
  rfl

/-- Coherent-combining upper bound on `receivedSNR` for `0 ≤ γ̄`. -/
theorem receivedSNR_le_of_phase_alignment {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h φ G w ≤ γBar * (∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖) ^ 2 :=
  mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_effectiveChannel_le_sum h φ G w) 2) hγ

/-! ### 3. 3D Grid Coordinates, Jakes' Spatial Correlation Matrix & Rayleigh Channels -/

/-- 3D array coordinate vector `u_ζ = [0, mod(ζ, M_h) d_H, ⌊ζ / M_v⌋ d_V]^T` written in 0-indexed
`ζ : Fin (M_h * M_v)` as given in Eq. (2) of the source. -/
def paperGridCoord (Mh Mv : ℕ) (dH dV : ℝ) (ζ : Fin (Mh * Mv)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (((ζ : ℕ) % Mh : ℕ) : ℝ) * dH, (((ζ : ℕ) / Mv : ℕ) : ℝ) * dV]

/-- Definitional unfolding of `paperGridCoord`. -/
lemma paperGridCoord_def (Mh Mv : ℕ) (dH dV : ℝ) (ζ : Fin (Mh * Mv)) :
    paperGridCoord Mh Mv dH dV ζ =
      WithLp.toLp 2 ![0, (((ζ : ℕ) % Mh : ℕ) : ℝ) * dH, (((ζ : ℕ) / Mv : ℕ) : ℝ) * dV] := by
  rfl

/-- Standard row-major 3D array coordinate vector `[0, mod(ζ, M_h) d_H, ⌊ζ / M_h⌋ d_V]^T` for an
`M_h × M_v` rectangular array (`M_h` elements per row, `M_v` elements per column). -/
def rowMajorGridCoord (Mh Mv : ℕ) (dH dV : ℝ) (ζ : Fin (Mh * Mv)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, (((ζ : ℕ) % Mh : ℕ) : ℝ) * dH, (((ζ : ℕ) / Mh : ℕ) : ℝ) * dV]

/-- Definitional unfolding of `rowMajorGridCoord`. -/
lemma rowMajorGridCoord_def (Mh Mv : ℕ) (dH dV : ℝ) (ζ : Fin (Mh * Mv)) :
    rowMajorGridCoord Mh Mv dH dV ζ =
      WithLp.toLp 2 ![0, (((ζ : ℕ) % Mh : ℕ) : ℝ) * dH, (((ζ : ℕ) / Mh : ℕ) : ℝ) * dV] := by
  rfl

/-- For square arrays (`M_h = M_v`), `paperGridCoord` and `rowMajorGridCoord` coincide. -/
theorem paperGridCoord_eq_rowMajorGridCoord_of_eq {Mh Mv : ℕ} (h : Mh = Mv) (dH dV : ℝ) :
    paperGridCoord Mh Mv dH dV = rowMajorGridCoord Mh Mv dH dV := by
  subst h; rfl

/-- `rowMajorGridCoord Mh Mv dH dV` is injective for all `Mh, Mv` whenever `0 < dH` and `0 < dV`. -/
theorem rowMajorGridCoord_injective (Mh Mv : ℕ) {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV) :
    Function.Injective (rowMajorGridCoord Mh Mv dH dV) := by
  intro ζ₁ ζ₂ heq
  have h1 : (((ζ₁ : ℕ) % Mh : ℕ) : ℝ) * dH = (((ζ₂ : ℕ) % Mh : ℕ) : ℝ) * dH := by
    simpa [rowMajorGridCoord] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  have h2 : (((ζ₁ : ℕ) / Mh : ℕ) : ℝ) * dV = (((ζ₂ : ℕ) / Mh : ℕ) : ℝ) * dV := by
    simpa [rowMajorGridCoord] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
  have hmod : (ζ₁ : ℕ) % Mh = (ζ₂ : ℕ) % Mh := Nat.cast_injective (mul_right_cancel₀ hdH.ne' h1)
  have hdiv : (ζ₁ : ℕ) / Mh = (ζ₂ : ℕ) / Mh := Nat.cast_injective (mul_right_cancel₀ hdV.ne' h2)
  apply Fin.ext
  rw [← Nat.div_add_mod ζ₁ Mh, ← Nat.div_add_mod ζ₂ Mh, hdiv, hmod]

/-- For `M_h = 2, M_v = 3`, `paperGridCoord` assigns the identical coordinate `[0, 0, 0]^T` to the
distinct indices `0` and `2`. -/
theorem paperGridCoord_two_three_collision (dH dV : ℝ) :
    (⟨0, by decide⟩ : Fin (2 * 3)) ≠ ⟨2, by decide⟩ ∧
      paperGridCoord 2 3 dH dV ⟨0, by decide⟩ = paperGridCoord 2 3 dH dV ⟨2, by decide⟩ := by
  refine ⟨by decide, ?_⟩
  ext i
  fin_cases i <;> simp [paperGridCoord]

/-- For `M_h = 2, M_v = 3`, `paperGridCoord` fails to be injective for any spacings `dH, dV`. -/
theorem paperGridCoord_not_injective_two_three (dH dV : ℝ) :
    ¬ Function.Injective (paperGridCoord 2 3 dH dV) := by
  intro hinj
  obtain ⟨hne, heq⟩ := paperGridCoord_two_three_collision dH dV
  exact hne (hinj heq)

/-- Euclidean distances in `rowMajorGridCoord` match the corresponding 2D `gridPoint2D`
distances. -/
theorem dist_rowMajorGridCoord_eq_dist_gridPoint2D (Mh Mv : ℕ) (dH dV : ℝ)
    (a b : Fin (Mh * Mv)) :
    dist (rowMajorGridCoord Mh Mv dH dV a) (rowMajorGridCoord Mh Mv dH dV b) =
      dist (gridPoint2D dH dV ((a : ℕ) / Mh) ((a : ℕ) % Mh))
        (gridPoint2D dH dV ((b : ℕ) / Mh) ((b : ℕ) % Mh)) := by
  rw [dist_euclideanThree_eq, dist_gridPoint2D]
  simp only [rowMajorGridCoord, WithLp.ofLp_toLp, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  congr 2 <;> ring

/-- Real-valued Jakes' spatial correlation matrix `[R_{(𝒫)}]_{a,b} = J_0(2 ‖p_a - p_b‖ / λ)` for
element positions `p : Fin M → ℝ²` and wavelength `λ` (Eq. (2)). -/
def jakesCorrMatrix {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun a b ↦ Real.besselJ 0 (2 * dist (p a) (p b) / lam)

/-- Definitional unfolding of `jakesCorrMatrix`. -/
lemma jakesCorrMatrix_def {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    jakesCorrMatrix lam p =
      Matrix.of fun a b ↦ Real.besselJ 0 (2 * dist (p a) (p b) / lam) := by
  rfl

/-- Entry evaluation of `jakesCorrMatrix`. -/
@[simp]
lemma jakesCorrMatrix_apply {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2))
    (a b : Fin M) :
    jakesCorrMatrix lam p a b = Real.besselJ 0 (2 * dist (p a) (p b) / lam) := by
  rfl

/-- Complex-valued Jakes' spatial correlation matrix `R_{(𝒫)} ∈ ℂ^{M × M}` obtained by embedding
`jakesCorrMatrix` into `ℂ`. -/
def jakesCorrMatrixComplex {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun a b ↦ ((jakesCorrMatrix lam p a b : ℝ) : ℂ)

/-- Definitional unfolding of `jakesCorrMatrixComplex`. -/
lemma jakesCorrMatrixComplex_def {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    jakesCorrMatrixComplex lam p =
      Matrix.of fun a b ↦ ((jakesCorrMatrix lam p a b : ℝ) : ℂ) := by
  rfl

/-- Entry evaluation of `jakesCorrMatrixComplex`. -/
@[simp]
lemma jakesCorrMatrixComplex_apply {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2))
    (a b : Fin M) :
    jakesCorrMatrixComplex lam p a b = ((jakesCorrMatrix lam p a b : ℝ) : ℂ) := by
  rfl

/-- Entrywise symmetry of `jakesCorrMatrix`. -/
theorem jakesCorrMatrix_symm {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2))
    (a b : Fin M) :
    jakesCorrMatrix lam p a b = jakesCorrMatrix lam p b a := by
  simp only [jakesCorrMatrix_apply, dist_comm]

/-- `jakesCorrMatrix` equals its transpose. -/
theorem jakesCorrMatrix_transpose {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrix lam p)ᵀ = jakesCorrMatrix lam p := by
  ext a b; exact jakesCorrMatrix_symm lam p b a

/-- `jakesCorrMatrix` is symmetric (`Matrix.IsSymm`). -/
theorem jakesCorrMatrix_isSymm {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrix lam p).IsSymm :=
  jakesCorrMatrix_transpose lam p

/-- `jakesCorrMatrixComplex` equals its conjugate transpose. -/
theorem jakesCorrMatrixComplex_conjTranspose {M : ℕ} (lam : ℝ)
    (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrixComplex lam p)ᴴ = jakesCorrMatrixComplex lam p := by
  ext a b
  simp only [Matrix.conjTranspose_apply, jakesCorrMatrixComplex_apply, RCLike.star_def,
    Complex.conj_ofReal, jakesCorrMatrix_symm]

/-- `jakesCorrMatrixComplex` is Hermitian (`Matrix.IsHermitian`). -/
theorem jakesCorrMatrixComplex_isHermitian {M : ℕ} (lam : ℝ)
    (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrixComplex lam p).IsHermitian :=
  jakesCorrMatrixComplex_conjTranspose lam p

/-- Unit diagonal of `jakesCorrMatrix`: `[R_{(𝒫)}]_{a,a} = J_0(0) = 1`. -/
theorem jakesCorrMatrix_diag {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2))
    (a : Fin M) :
    jakesCorrMatrix lam p a a = 1 := by
  simp [jakesCorrMatrix, Real.besselJ_zero]

/-- Unit diagonal of `jakesCorrMatrixComplex`. -/
theorem jakesCorrMatrixComplex_diag {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2))
    (a : Fin M) :
    jakesCorrMatrixComplex lam p a a = 1 := by
  simp [jakesCorrMatrixComplex]

/-- Trace of `jakesCorrMatrix` equals `M`. -/
theorem trace_jakesCorrMatrix {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (jakesCorrMatrix lam p) = (M : ℝ) := by
  simp [Matrix.trace]

/-- Trace of `jakesCorrMatrixComplex` equals `M`. -/
theorem trace_jakesCorrMatrixComplex {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Matrix.trace (jakesCorrMatrixComplex lam p) = (M : ℂ) := by
  simp [Matrix.trace]

/-- Every entry of `jakesCorrMatrix` is bounded in magnitude by `1`. -/
theorem abs_jakesCorrMatrix_le_one {M : ℕ} (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2))
    (a b : Fin M) :
    |jakesCorrMatrix lam p a b| ≤ 1 := by
  simpa [jakesCorrMatrix_apply] using Real.abs_besselJ_int_le_one 0 (2 * dist (p a) (p b) / lam)

/-- Every entry of `jakesCorrMatrixComplex` has complex modulus at most `1`. -/
theorem norm_jakesCorrMatrixComplex_le_one {M : ℕ} (lam : ℝ)
    (p : Fin M → EuclideanSpace ℝ (Fin 2)) (a b : Fin M) :
    ‖jakesCorrMatrixComplex lam p a b‖ ≤ 1 := by
  rw [jakesCorrMatrixComplex_apply, Complex.norm_real, Real.norm_eq_abs]
  exact abs_jakesCorrMatrix_le_one lam p a b

private lemma two_pi_mul_besselJ_zero_eq_integral (dx dy : ℝ) :
    2 * (Real.pi : ℂ) * Complex.besselJ 0 (Real.sqrt (dx ^ 2 + dy ^ 2) : ℂ) =
      ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((dx : ℂ) * Real.cos θ + (dy : ℂ) * Real.sin θ)) := by
  set r : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  rcases eq_or_ne r 0 with hr | hr
  · have hsum : dx ^ 2 + dy ^ 2 = 0 := by
      have hsq := congrArg (· ^ 2) hr
      rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at hsq
    have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
    simp [hr, hdx, hdy, Complex.besselJ_zero, sub_neg_eq_add, two_mul]
  · let w : ℂ := (dx : ℂ) + (dy : ℂ) * Complex.I
    have hnorm : ‖w‖ = r := by rw [Complex.norm_def, Complex.normSq_add_mul_I]
    have hw_eq : (r : ℂ) * Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
      rw [← hnorm]; exact Complex.norm_mul_exp_arg_mul_I w
    set α : ℝ := w.arg
    have hdx : dx = r * Real.cos α := by
      have hre := congrArg Complex.re hw_eq
      simpa [w, Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re] using hre.symm
    have hdy : dy = r * Real.sin α := by
      have him := congrArg Complex.im hw_eq
      simpa [w, Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im] using him.symm
    let ψ : ℝ := α - Real.pi / 2
    let g : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * ((r : ℂ) * Real.sin θ))
    have hcongr : ∀ θ : ℝ,
        Complex.exp (Complex.I * ((dx : ℂ) * Real.cos θ + (dy : ℂ) * Real.sin θ)) = g (θ - ψ) := by
      intro θ
      dsimp only [g]
      congr 2
      have htrig : dx * Real.cos θ + dy * Real.sin θ = r * Real.sin (θ - ψ) := by
        rw [hdx, hdy, show θ - ψ = (θ - α) + Real.pi / 2 by ring, Real.sin_add_pi_div_two,
          Real.cos_sub]
        ring
      exact_mod_cast htrig
    have hper : Function.Periodic g (2 * Real.pi) := by
      intro θ; dsimp only [g]; rw [Real.sin_add_two_pi]
    have hint_shift : (∫ θ in (-Real.pi)..Real.pi, g (θ - ψ)) =
        ∫ θ in (-Real.pi)..Real.pi, g θ := by
      rw [intervalIntegral.integral_comp_sub_right g ψ]
      have h1 : Real.pi - ψ = (-Real.pi - ψ) + 2 * Real.pi := by ring
      have h2 : Real.pi = (-Real.pi) + 2 * Real.pi := by ring
      rw [h1, hper.intervalIntegral_add_eq (-Real.pi - ψ) (-Real.pi), ← h2]
    have hbessel := Complex.besselJ_int_eq_integral 0 (r : ℂ)
    simp only [Int.cast_zero, zero_mul, sub_zero] at hbessel
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hbessel' : 2 * (Real.pi : ℂ) * Complex.besselJ 0 (r : ℂ) =
        ∫ θ in (-Real.pi)..Real.pi, g θ := by
      rw [hbessel, mul_inv_cancel_left₀ hpi]
    rw [hbessel', ← hint_shift]
    exact intervalIntegral.integral_congr fun θ _ ↦ (hcongr θ).symm

/-- `jakesCorrMatrixComplex lam p` is unconditionally Hermitian positive semidefinite for all `M`,
`lam : ℝ`, and `p : Fin M → ℝ²`. -/
theorem jakesCorrMatrixComplex_posSemidef {M : ℕ} (lam : ℝ)
    (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrixComplex lam p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨jakesCorrMatrixComplex_isHermitian lam p, fun x ↦ ?_⟩
  let c : ℝ := 2 / lam
  let qx : Fin M → ℝ := fun a ↦ c * p a 0
  let qy : Fin M → ℝ := fun a ↦ c * p a 1
  let e : Fin M → ℝ → ℂ := fun a θ ↦
    Complex.exp (Complex.I * ((qx a : ℂ) * Real.cos θ + (qy a : ℂ) * Real.sin θ))
  have hentry (a b : Fin M) :
      jakesCorrMatrixComplex lam p a b =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi, star (e a θ) * e b θ := by
    have hrad : Real.sqrt ((qx b - qx a) ^ 2 + (qy b - qy a) ^ 2) = |c| * dist (p a) (p b) := by
      rw [dist_euclideanTwo_eq, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
      congr 1; dsimp only [qx, qy]; ring
    have hb0 : Real.besselJ 0 (2 * dist (p a) (p b) / lam) =
        Real.besselJ 0 (|c| * dist (p a) (p b)) := by
      rw [show 2 * dist (p a) (p b) / lam = c * dist (p a) (p b) by dsimp [c]; ring]
      rcases le_or_gt 0 c with hc | hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_neg hc, neg_mul]
        simpa using (Real.besselJ_int_neg 0 (c * dist (p a) (p b))).symm
    have hcexp (θ : ℝ) : star (e a θ) * e b θ =
        Complex.exp (Complex.I *
          (((qx b - qx a : ℝ) : ℂ) * Real.cos θ + ((qy b - qy a : ℝ) : ℂ) * Real.sin θ)) := by
      dsimp only [e]
      rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, Complex.conj_I, map_add, Complex.conj_ofReal, Complex.ofReal_sub]
      ring
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have h_int := two_pi_mul_besselJ_zero_eq_integral (qx b - qx a) (qy b - qy a)
    rw [hrad] at h_int
    have h_bessel_cast : ((Real.besselJ 0 (|c| * dist (p a) (p b)) : ℝ) : ℂ) =
        Complex.besselJ 0 ((|c| * dist (p a) (p b) : ℝ) : ℂ) := by
      simpa using Real.ofReal_besselJ_intCast 0 (|c| * dist (p a) (p b))
    rw [jakesCorrMatrixComplex_apply, jakesCorrMatrix_apply, hb0, h_bessel_cast]
    have hcongr : (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          (((qx b - qx a : ℝ) : ℂ) * Real.cos θ + ((qy b - qy a : ℝ) : ℂ) * Real.sin θ))) =
        ∫ θ in (-Real.pi)..Real.pi, star (e a θ) * e b θ :=
      intervalIntegral.integral_congr fun θ _ ↦ (hcexp θ).symm
    rw [← hcongr, ← h_int, inv_mul_cancel_left₀ hpi]
  have hint_ab (a b : Fin M) :
      IntervalIntegrable (fun θ : ℝ ↦ star (e a θ) * e b θ) volume (-Real.pi) Real.pi := by
    have hcont : Continuous (fun θ : ℝ ↦ star (e a θ) * e b θ) := by dsimp only [e]; fun_prop
    exact hcont.intervalIntegrable _ _
  have hquad : star x ⬝ᵥ (jakesCorrMatrixComplex lam p *ᵥ x) =
      (((2 * Real.pi)⁻¹ *
        ∫ θ in (-Real.pi)..Real.pi, ‖∑ a : Fin M, x a * e a θ‖ ^ 2 : ℝ) : ℂ) := by
    have hsum_eq : star x ⬝ᵥ (jakesCorrMatrixComplex lam p *ᵥ x) =
        (2 * (Real.pi : ℂ))⁻¹ *
          ∑ a : Fin M, ∑ b : Fin M,
            ∫ θ in (-Real.pi)..Real.pi, star (x a) * (star (e a θ) * e b θ) * x b := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hentry a b]
      have h1 : (fun θ : ℝ ↦ star (x a) * (star (e a θ) * e b θ) * x b) =
          fun θ : ℝ ↦ (star (x a) * x b) * (star (e a θ) * e b θ) := by ext θ; ring
      rw [h1, intervalIntegral.integral_const_mul]
      ring
    have hswap : (∑ a : Fin M, ∑ b : Fin M,
          ∫ θ in (-Real.pi)..Real.pi, star (x a) * (star (e a θ) * e b θ) * x b) =
        ∫ θ in (-Real.pi)..Real.pi,
          ∑ a : Fin M, ∑ b : Fin M, star (x a) * (star (e a θ) * e b θ) * x b := by
      have hinner (a : Fin M) :
          (∑ b : Fin M, ∫ θ in (-Real.pi)..Real.pi, star (x a) * (star (e a θ) * e b θ) * x b) =
            ∫ θ in (-Real.pi)..Real.pi, ∑ b : Fin M, star (x a) * (star (e a θ) * e b θ) * x b :=
        (intervalIntegral.integral_finsetSum fun b _ ↦
          ((hint_ab a b).const_mul (star (x a))).mul_const (x b)).symm
      simp_rw [hinner]
      refine (intervalIntegral.integral_finsetSum
        (f := fun a θ ↦ ∑ b : Fin M, star (x a) * (star (e a θ) * e b θ) * x b)
        fun a _ ↦ ?_).symm
      have hcont_a :
          Continuous (fun θ : ℝ ↦ ∑ b : Fin M, star (x a) * (star (e a θ) * e b θ) * x b) := by
        dsimp only [e]
        fun_prop
      exact hcont_a.intervalIntegrable _ _
    have hpt (θ : ℝ) :
        (∑ a : Fin M, ∑ b : Fin M, star (x a) * (star (e a θ) * e b θ) * x b) =
          ((‖∑ a : Fin M, x a * e a θ‖ ^ 2 : ℝ) : ℂ) := by
      have hfactor :
          (∑ a : Fin M, ∑ b : Fin M, star (x a) * (star (e a θ) * e b θ) * x b) =
            star (∑ a : Fin M, x a * e a θ) * (∑ b : Fin M, x b * e b θ) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [star_mul]; ring
      rw [hfactor, mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    rw [hsum_eq, hswap]
    simp_rw [hpt]
    rw [intervalIntegral.integral_ofReal]
    push_cast
    rfl
  rw [hquad]
  exact RCLike.ofReal_nonneg.2 (mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ sq_nonneg _))

/-- Real Jakes' spatial correlation matrix `jakesCorrMatrix lam p` is positive semidefinite. -/
theorem jakesCorrMatrix_posSemidef {M : ℕ} (lam : ℝ)
    (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    (jakesCorrMatrix lam p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨jakesCorrMatrix_isSymm lam p, fun x ↦ ?_⟩
  have hc := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (jakesCorrMatrixComplex_posSemidef lam p)).2 (fun a ↦ (x a : ℂ))
  have heq : star (fun a ↦ (x a : ℂ)) ⬝ᵥ (jakesCorrMatrixComplex lam p *ᵥ (fun a ↦ (x a : ℂ))) =
      ((star x ⬝ᵥ (jakesCorrMatrix lam p *ᵥ x) : ℝ) : ℂ) := by
    simp [dotProduct, Matrix.mulVec, jakesCorrMatrixComplex_apply]
  rw [heq] at hc
  exact (RCLike.nonneg_iff.mp hc).1

/-- As the Compact RIS element spacing `d → 0`, every entry of Jakes' correlation matrix
converges to `1` (full spatial correlation). -/
theorem tendsto_jakesCorrMatrix_compactRisConfig (Mh Mv : ℕ) (lam : ℝ) (a b : Fin (Mh * Mv)) :
    Filter.Tendsto (fun d ↦ jakesCorrMatrix lam (compactRisConfig Mh Mv d) a b)
      (nhds 0) (nhds 1) := by
  have hdist : Filter.Tendsto
      (fun d ↦ dist (compactRisConfig Mh Mv d a) (compactRisConfig Mh Mv d b))
      (nhds 0) (nhds 0) := by
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun d ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).const_mul ((Mh : ℝ) + (Mv : ℝ)))
    have hdist_abs :
        dist (compactRisConfig Mh Mv d a) (compactRisConfig Mh Mv d b) =
          dist (compactRisConfig Mh Mv |d| a) (compactRisConfig Mh Mv |d| b) := by
      unfold compactRisConfig
      rw [dist_gridPoint2D, dist_gridPoint2D]
      simp only [mul_pow, sq_abs]
    rw [hdist_abs]
    exact dist_compactRisConfig_le_mul (abs_nonneg d) a b
  have harg : Filter.Tendsto
      (fun d ↦ 2 * dist (compactRisConfig Mh Mv d a) (compactRisConfig Mh Mv d b) / lam)
      (nhds 0) (nhds 0) := by
    simpa using (hdist.const_mul (2 : ℝ)).div_const lam
  have hbessel : Continuous (Real.besselJ 0) := by
    simpa using Real.continuous_besselJ_int 0
  have hcomp : Filter.Tendsto
      (fun d ↦ Real.besselJ 0
        (2 * dist (compactRisConfig Mh Mv d a) (compactRisConfig Mh Mv d b) / lam))
      (nhds 0) (nhds (Real.besselJ 0 0)) :=
    (hbessel.tendsto 0).comp harg
  simpa [jakesCorrMatrix_apply, Real.besselJ_zero] using hcomp

/-- Complex-valued version of `tendsto_jakesCorrMatrix_compactRisConfig`. -/
theorem tendsto_jakesCorrMatrixComplex_compactRisConfig (Mh Mv : ℕ) (lam : ℝ)
    (a b : Fin (Mh * Mv)) :
    Filter.Tendsto (fun d ↦ jakesCorrMatrixComplex lam (compactRisConfig Mh Mv d) a b)
      (nhds 0) (nhds 1) :=
  (Complex.continuous_ofReal.tendsto 1).comp
    (tendsto_jakesCorrMatrix_compactRisConfig Mh Mv lam a b)

/-! ### 4. Spatially Correlated Proper Complex Gaussian Channel Laws -/

/-- Proper complex Gaussian law `𝒞𝒩(0, A β_2 R_{(𝒫)})` of the FRIS-to-user channel vector
`h ∈ ℂ^M`. -/
def frisUserChannelLaw {M : ℕ} (A β₂ lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Measure (Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    ((A * β₂ : ℂ) • jakesCorrMatrixComplex lam p)

/-- Definitional unfolding of `frisUserChannelLaw`. -/
lemma frisUserChannelLaw_def {M : ℕ} (A β₂ lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    frisUserChannelLaw A β₂ lam p =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • jakesCorrMatrixComplex lam p) := by
  rfl

/-- Proper complex Gaussian law `𝒞𝒩(0, A β_1 R_{(𝒫)})` of each column `g_ℓ ∈ ℂ^M` of the
BS-to-FRIS channel matrix `G ∈ ℂ^{M × L}`. -/
def bsFrisColumnLaw {M : ℕ} (A β₁ lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    Measure (Fin M → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure 0
    ((A * β₁ : ℂ) • jakesCorrMatrixComplex lam p)

/-- Definitional unfolding of `bsFrisColumnLaw`. -/
lemma bsFrisColumnLaw_def {M : ℕ} (A β₁ lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    bsFrisColumnLaw A β₁ lam p =
      TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • jakesCorrMatrixComplex lam p) := by
  rfl

/-- Covariance matrix `(A * β₂) • R_{(𝒫)}` of `frisUserChannelLaw` is Hermitian positive
semidefinite whenever `0 ≤ A` and `0 ≤ β₂`. -/
theorem frisUserChannelCov_posSemidef {M : ℕ} {A β₂ : ℝ} (hA : 0 ≤ A) (hβ₂ : 0 ≤ β₂)
    (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    ((A * β₂ : ℂ) • jakesCorrMatrixComplex lam p).PosSemidef := by
  have hsmul : ((A * β₂ : ℂ) • jakesCorrMatrixComplex lam p) =
      (A * β₂) • jakesCorrMatrixComplex lam p := by ext i j; simp
  rw [hsmul]
  exact (jakesCorrMatrixComplex_posSemidef lam p).smul (mul_nonneg hA hβ₂)

/-- Covariance matrix `(A * β₁) • R_{(𝒫)}` of `bsFrisColumnLaw` is Hermitian positive
semidefinite whenever `0 ≤ A` and `0 ≤ β₁`. -/
theorem bsFrisColumnCov_posSemidef {M : ℕ} {A β₁ : ℝ} (hA : 0 ≤ A) (hβ₁ : 0 ≤ β₁)
    (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    ((A * β₁ : ℂ) • jakesCorrMatrixComplex lam p).PosSemidef := by
  have hsmul : ((A * β₁ : ℂ) • jakesCorrMatrixComplex lam p) =
      (A * β₁) • jakesCorrMatrixComplex lam p := by ext i j; simp
  rw [hsmul]
  exact (jakesCorrMatrixComplex_posSemidef lam p).smul (mul_nonneg hA hβ₁)

/-- `frisUserChannelLaw` is a probability measure. -/
instance isProbabilityMeasure_frisUserChannelLaw {M : ℕ} (A β₂ lam : ℝ)
    (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (frisUserChannelLaw A β₂ lam p) := by
  rw [frisUserChannelLaw_def]; infer_instance

/-- `bsFrisColumnLaw` is a probability measure. -/
instance isProbabilityMeasure_bsFrisColumnLaw {M : ℕ} (A β₁ lam : ℝ)
    (p : Fin M → EuclideanSpace ℝ (Fin 2)) :
    IsProbabilityMeasure (bsFrisColumnLaw A β₁ lam p) := by
  rw [bsFrisColumnLaw_def]; infer_instance

/-- Under `frisUserChannelLaw A β₂ lam p` with `0 < A` and `0 < β₂`, each coordinate modulus
`‖h m‖` has exact law `nakagamiMeasure 1 (A * β₂)`. -/
theorem map_norm_eval_frisUserChannelLaw {M : ℕ} {A β₂ : ℝ} (hA : 0 < A) (hβ₂ : 0 < β₂)
    (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    (frisUserChannelLaw A β₂ lam p).map (fun h : Fin M → ℂ ↦ ‖h m‖) =
      TauCeti.Probability.nakagamiMeasure 1 (A * β₂) := by
  have hcov := frisUserChannelCov_posSemidef hA.le hβ₂.le lam p
  have hdiag : (((A * β₂ : ℂ) • jakesCorrMatrixComplex lam p) m m).re = A * β₂ := by simp
  have hpos : 0 < (((A * β₂ : ℂ) • jakesCorrMatrixComplex lam p) m m).re := by
    rw [hdiag]; exact mul_pos hA hβ₂
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin M → ℂ) hcov m hpos
  simp only [Pi.zero_apply, sub_zero, hdiag] at hmap
  rw [frisUserChannelLaw_def, hmap, TauCeti.Probability.nakagamiMeasure_eq_chiMeasure]
  norm_num

/-- `HasLaw` form of `map_norm_eval_frisUserChannelLaw`. -/
theorem hasLaw_norm_eval_frisUserChannelLaw {M : ℕ} {A β₂ : ℝ} (hA : 0 < A) (hβ₂ : 0 < β₂)
    (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    HasLaw (fun h : Fin M → ℂ ↦ ‖h m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂))
      (frisUserChannelLaw A β₂ lam p) :=
  ⟨(by fun_prop : Measurable fun h : Fin M → ℂ ↦ ‖h m‖).aemeasurable,
    map_norm_eval_frisUserChannelLaw hA hβ₂ lam p m⟩

/-- Under `bsFrisColumnLaw A β₁ lam p` with `0 < A` and `0 < β₁`, each coordinate modulus
`‖g m‖` has exact law `nakagamiMeasure 1 (A * β₁)`. -/
theorem map_norm_eval_bsFrisColumnLaw {M : ℕ} {A β₁ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    (bsFrisColumnLaw A β₁ lam p).map (fun g : Fin M → ℂ ↦ ‖g m‖) =
      TauCeti.Probability.nakagamiMeasure 1 (A * β₁) := by
  have hcov := bsFrisColumnCov_posSemidef hA.le hβ₁.le lam p
  have hdiag : (((A * β₁ : ℂ) • jakesCorrMatrixComplex lam p) m m).re = A * β₁ := by simp
  have hpos : 0 < (((A * β₁ : ℂ) • jakesCorrMatrixComplex lam p) m m).re := by
    rw [hdiag]; exact mul_pos hA hβ₁
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin M → ℂ) hcov m hpos
  simp only [Pi.zero_apply, sub_zero, hdiag] at hmap
  rw [bsFrisColumnLaw_def, hmap, TauCeti.Probability.nakagamiMeasure_eq_chiMeasure]
  norm_num

/-- `HasLaw` form of `map_norm_eval_bsFrisColumnLaw`. -/
theorem hasLaw_norm_eval_bsFrisColumnLaw {M : ℕ} {A β₁ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (lam : ℝ) (p : Fin M → EuclideanSpace ℝ (Fin 2)) (m : Fin M) :
    HasLaw (fun g : Fin M → ℂ ↦ ‖g m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁))
      (bsFrisColumnLaw A β₁ lam p) :=
  ⟨(by fun_prop : Measurable fun g : Fin M → ℂ ↦ ‖g m‖).aemeasurable,
    map_norm_eval_bsFrisColumnLaw hA hβ₁ lam p m⟩

end Papers.arxiv_2511_18663

end
