module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gian Paolo Leonardi and Giacomo Vianello, "Stability of axial free-boundary hyperplanes in
circular cones", arXiv:2502.21205v3, https://arxiv.org/abs/2502.21205 (DOI:
https://doi.org/10.1007/s00526-025-03145-9). Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Normed.Lp.GraphDomain

import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Geometric Carriers, Epigraphs, and Circular Cones (`arXiv:2502.21205v3`)

Coordinate projections, constructors, isometric product decompositions, Lipschitz epigraphs,
axial slices, slice supports, and circular-cone specializations in `EuclideanSpace ℝ (Fin (d + 1))`
(the hyperplane slice `Σ`, dimension `n = d + 1`) and `EuclideanSpace ℝ (Fin (d + 2))` (the ambient
domain `Ω`, dimension `n + 1 = d + 2`).

## Main declarations

* `Papers.arxiv_2502_21205.sliceHoriz`, `Papers.arxiv_2502_21205.sliceVert`,
  `Papers.arxiv_2502_21205.mkSlice`:
  slice coordinates `x = (x', x_n) ∈ EuclideanSpace ℝ (Fin (d + 1))`.
* `Papers.arxiv_2502_21205.ambientHoriz`, `Papers.arxiv_2502_21205.ambientAxis`,
  `Papers.arxiv_2502_21205.ambientTransverse`, `Papers.arxiv_2502_21205.ambientSliceProj`,
  `Papers.arxiv_2502_21205.mkAmbient`, `Papers.arxiv_2502_21205.embedSlice`:
  ambient coordinates `(x', x_n, t) ∈ EuclideanSpace ℝ (Fin (d + 2))` and axial embedding.
* `Papers.arxiv_2502_21205.sliceToNormalProd`, `Papers.arxiv_2502_21205.ambientToSliceProd`:
  linear isometric equivalences to `WithLp 2` product spaces.
* `Papers.arxiv_2502_21205.epigraph`, `Papers.arxiv_2502_21205.axialHyperplane`,
  `Papers.arxiv_2502_21205.axialSlice`:
  epigraph `Ω = {y | ω y' y_{n+1} < y_n}`, hyperplane `p_{n+1}`, and axial slice `Σ`.
* `Papers.arxiv_2502_21205.volume_frontier_axialSlice`: the frontier of a continuous epigraph
  slice has zero Lebesgue measure.
* `Papers.arxiv_2502_21205.sliceToNormalProd_image_axialSlice`: identification of the axial slice
  with `TauCeti.normalEpigraph`.
* `Papers.arxiv_2502_21205.sliceSupport`: topological support of a function on
  `closure (axialSlice ω)`.
* `Papers.arxiv_2502_21205.coneProfile`, `Papers.arxiv_2502_21205.coneProfileMap`,
  `Papers.arxiv_2502_21205.circularCone`, `Papers.arxiv_2502_21205.coneSlice`:
  the circular cone `Ω_λ` with aperture parameter `λ ≥ 0`, its Lipschitz profile, and convexity.

## Source correspondence

* `ArXiv_resub_14_09_25.tex`:
  * Section 1 (`Ω_λ`, `ω_λ`, `Σ`):
    `Papers.arxiv_2502_21205.coneProfile`, `Papers.arxiv_2502_21205.circularCone`,
    `Papers.arxiv_2502_21205.coneSlice`, `Papers.arxiv_2502_21205.convex_circularCone`.
  * Section 2.1 (Eq. (2.1), `Σ = Ω ∩ p_{n+1}`):
    `Papers.arxiv_2502_21205.epigraph`, `Papers.arxiv_2502_21205.axialHyperplane`,
    `Papers.arxiv_2502_21205.axialSlice`,
    `Papers.arxiv_2502_21205.embedSlice_image_axialSlice`.
-/

public section

open MeasureTheory Set TopologicalSpace Filter
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2502_21205

section Coordinates

variable {d : ℕ}

/-! ### Coordinate projections and constructors -/

/-- Horizontal coordinates `x' ∈ EuclideanSpace ℝ (Fin d)` of `x ∈ EuclideanSpace ℝ (Fin (d + 1))`.
-/
def sliceHoriz (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ x i.castSucc

/-- Axial coordinate `x_n ∈ ℝ` of `x ∈ EuclideanSpace ℝ (Fin (d + 1))`. -/
def sliceVert (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  x (Fin.last d)

/-- Assemble `(x', x_n)` into `EuclideanSpace ℝ (Fin (d + 1))`. -/
def mkSlice (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x') xn)

/-- Horizontal coordinates `y' ∈ EuclideanSpace ℝ (Fin d)` of
`y ∈ EuclideanSpace ℝ (Fin (d + 2))`. -/
def ambientHoriz (y : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ y i.castSucc.castSucc

/-- Axial coordinate `y_n ∈ ℝ` of `y ∈ EuclideanSpace ℝ (Fin (d + 2))`. -/
def ambientAxis (y : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  y (Fin.last d).castSucc

/-- Transverse coordinate `y_{n+1} ∈ ℝ` of `y ∈ EuclideanSpace ℝ (Fin (d + 2))`. -/
def ambientTransverse (y : EuclideanSpace ℝ (Fin (d + 2))) : ℝ :=
  y (Fin.last (d + 1))

/-- Orthogonal projection `p_{n+1}(y)` onto `EuclideanSpace ℝ (Fin (d + 1))`. -/
def ambientSliceProj (y : EuclideanSpace ℝ (Fin (d + 2))) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun j : Fin (d + 1) ↦ y j.castSucc

/-- Assemble `(x', x_n, t)` into `EuclideanSpace ℝ (Fin (d + 2))`. -/
def mkAmbient (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  mkSlice (mkSlice x' xn) t

/-- Embed `x ∈ EuclideanSpace ℝ (Fin (d + 1))` into `EuclideanSpace ℝ (Fin (d + 2))` as
`(x', x_n, 0)`. -/
def embedSlice (x : EuclideanSpace ℝ (Fin (d + 1))) : EuclideanSpace ℝ (Fin (d + 2)) :=
  mkAmbient (sliceHoriz x) (sliceVert x) 0

/-- Definitional equation for `sliceHoriz`. -/
theorem sliceHoriz_def (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceHoriz x = WithLp.toLp 2 fun i : Fin d ↦ x i.castSucc := by
  rfl

/-- Definitional equation for `sliceVert`. -/
theorem sliceVert_def (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceVert x = x (Fin.last d) := by
  rfl

/-- Definitional equation for `mkSlice`. -/
theorem mkSlice_def (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    mkSlice x' xn = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x') xn) := by
  rfl

/-- Definitional equation for `ambientHoriz`. -/
theorem ambientHoriz_def (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientHoriz y = WithLp.toLp 2 fun i : Fin d ↦ y i.castSucc.castSucc := by
  rfl

/-- Definitional equation for `ambientAxis`. -/
theorem ambientAxis_def (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientAxis y = y (Fin.last d).castSucc := by
  rfl

/-- Definitional equation for `ambientTransverse`. -/
theorem ambientTransverse_def (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientTransverse y = y (Fin.last (d + 1)) := by
  rfl

/-- Definitional equation for `ambientSliceProj`. -/
theorem ambientSliceProj_def (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientSliceProj y = WithLp.toLp 2 fun j : Fin (d + 1) ↦ y j.castSucc := by
  rfl

/-- Definitional equation for `mkAmbient`. -/
theorem mkAmbient_def (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    mkAmbient x' xn t = mkSlice (mkSlice x' xn) t := by
  rfl

/-- Definitional equation for `embedSlice`. -/
theorem embedSlice_def (x : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSlice x = mkAmbient (sliceHoriz x) (sliceVert x) 0 := by
  rfl

/-! ### Coordinate evaluations -/

@[simp, grind =]
theorem sliceHoriz_apply (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    sliceHoriz x i = x i.castSucc := by
  rfl

@[simp, grind =]
theorem mkSlice_castSucc (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) (i : Fin d) :
    mkSlice x' xn i.castSucc = x' i := by
  simp [mkSlice, Fin.snoc_castSucc]

@[simp, grind =]
theorem mkSlice_last (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    mkSlice x' xn (Fin.last d) = xn := by
  simp [mkSlice, Fin.snoc_last]

@[simp, grind =]
theorem sliceHoriz_mkSlice (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    sliceHoriz (mkSlice x' xn) = x' := by
  ext i
  simp

@[simp, grind =]
theorem sliceVert_mkSlice (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    sliceVert (mkSlice x' xn) = xn := by
  simp [sliceVert]

@[simp, grind =]
theorem mkSlice_sliceHoriz_sliceVert (x : EuclideanSpace ℝ (Fin (d + 1))) :
    mkSlice (sliceHoriz x) (sliceVert x) = x := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [sliceVert]
  | cast i => simp

@[simp, grind =]
theorem ambientHoriz_apply (y : EuclideanSpace ℝ (Fin (d + 2))) (i : Fin d) :
    ambientHoriz y i = y i.castSucc.castSucc := by
  rfl

@[simp, grind =]
theorem ambientSliceProj_apply (y : EuclideanSpace ℝ (Fin (d + 2))) (j : Fin (d + 1)) :
    ambientSliceProj y j = y j.castSucc := by
  rfl

@[simp, grind =]
theorem mkAmbient_castSucc_castSucc (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) (i : Fin d) :
    mkAmbient x' xn t i.castSucc.castSucc = x' i := by
  simp [mkAmbient]

@[simp, grind =]
theorem mkAmbient_last_castSucc (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    mkAmbient x' xn t (Fin.last d).castSucc = xn := by
  simp [mkAmbient]

@[simp, grind =]
theorem mkAmbient_last (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    mkAmbient x' xn t (Fin.last (d + 1)) = t := by
  simp [mkAmbient]

@[simp, grind =]
theorem ambientHoriz_mkAmbient (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    ambientHoriz (mkAmbient x' xn t) = x' := by
  ext i
  simp

@[simp, grind =]
theorem ambientAxis_mkAmbient (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    ambientAxis (mkAmbient x' xn t) = xn := by
  simp [ambientAxis]

@[simp, grind =]
theorem ambientTransverse_mkAmbient (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    ambientTransverse (mkAmbient x' xn t) = t := by
  simp [ambientTransverse]

@[simp, grind =]
theorem ambientSliceProj_mkAmbient (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    ambientSliceProj (mkAmbient x' xn t) = mkSlice x' xn := by
  ext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp

theorem ambientSliceProj_eq_mkSlice (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientSliceProj y = mkSlice (ambientHoriz y) (ambientAxis y) := by
  ext j
  induction j using Fin.lastCases with
  | last => simp [ambientAxis]
  | cast i => simp

@[simp, grind =]
theorem ambientTransverse_mkSlice (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientTransverse (mkSlice x t) = t := by
  simp [ambientTransverse]

@[simp, grind =]
theorem ambientSliceProj_mkSlice (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientSliceProj (mkSlice x t) = x := by
  ext j
  simp

@[simp, grind =]
theorem sliceHoriz_ambientSliceProj (y : EuclideanSpace ℝ (Fin (d + 2))) :
    sliceHoriz (ambientSliceProj y) = ambientHoriz y := by
  ext i
  simp

@[simp, grind =]
theorem sliceVert_ambientSliceProj (y : EuclideanSpace ℝ (Fin (d + 2))) :
    sliceVert (ambientSliceProj y) = ambientAxis y := by
  rfl

@[simp, grind =]
theorem mkSlice_ambientSliceProj_ambientTransverse (y : EuclideanSpace ℝ (Fin (d + 2))) :
    mkSlice (ambientSliceProj y) (ambientTransverse y) = y := by
  ext k
  induction k using Fin.lastCases with
  | last => simp [ambientTransverse]
  | cast j => simp

@[simp, grind =]
theorem mkAmbient_ambientHoriz_ambientAxis_ambientTransverse
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    mkAmbient (ambientHoriz y) (ambientAxis y) (ambientTransverse y) = y := by
  rw [mkAmbient_def, ← ambientSliceProj_eq_mkSlice, mkSlice_ambientSliceProj_ambientTransverse]

theorem embedSlice_eq_mkSlice (x : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSlice x = mkSlice x 0 := by
  simp [embedSlice, mkAmbient]

@[simp, grind =]
theorem embedSlice_mkSlice (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    embedSlice (mkSlice x' xn) = mkAmbient x' xn 0 := by
  simp [embedSlice]

@[simp, grind =]
theorem ambientHoriz_embedSlice (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ambientHoriz (embedSlice x) = sliceHoriz x := by
  simp [embedSlice]

@[simp, grind =]
theorem ambientAxis_embedSlice (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ambientAxis (embedSlice x) = sliceVert x := by
  simp [embedSlice]

@[simp, grind =]
theorem ambientTransverse_embedSlice (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ambientTransverse (embedSlice x) = 0 := by
  simp [embedSlice]

@[simp, grind =]
theorem ambientSliceProj_embedSlice (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ambientSliceProj (embedSlice x) = x := by
  simp [embedSlice]

@[simp, grind =]
theorem embedSlice_castSucc (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    embedSlice x j.castSucc = x j := by
  rw [embedSlice_eq_mkSlice, mkSlice_castSucc]

@[simp, grind =]
theorem embedSlice_last (x : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSlice x (Fin.last (d + 1)) = 0 := by
  rw [embedSlice_eq_mkSlice, mkSlice_last]

/-! ### Injectivity and extensionality -/

theorem mkSlice_injective : Function.Injective (Function.uncurry (mkSlice (d := d))) := by
  rintro ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h
  have hx : x₁ = x₂ := by simpa using congrArg sliceHoriz h
  have ha : a₁ = a₂ := by simpa using congrArg sliceVert h
  exact Prod.ext hx ha

@[simp]
theorem mkSlice_inj {x₁' x₂' : EuclideanSpace ℝ (Fin d)} {a₁ a₂ : ℝ} :
    mkSlice x₁' a₁ = mkSlice x₂' a₂ ↔ x₁' = x₂' ∧ a₁ = a₂ :=
  ⟨fun h ↦ Prod.mk.inj (mkSlice_injective h), fun ⟨hx, ha⟩ ↦ by rw [hx, ha]⟩

@[simp]
theorem mkAmbient_inj {x₁' x₂' : EuclideanSpace ℝ (Fin d)} {a₁ a₂ t₁ t₂ : ℝ} :
    mkAmbient x₁' a₁ t₁ = mkAmbient x₂' a₂ t₂ ↔ x₁' = x₂' ∧ a₁ = a₂ ∧ t₁ = t₂ := by
  simp [mkAmbient_def, and_assoc]

theorem embedSlice_injective : Function.Injective (embedSlice (d := d)) := fun x y h ↦ by
  simpa using congrArg ambientSliceProj h

@[simp]
theorem embedSlice_inj {x y : EuclideanSpace ℝ (Fin (d + 1))} :
    embedSlice x = embedSlice y ↔ x = y :=
  embedSlice_injective.eq_iff

/-! ### Linearity and basis vector identities -/

@[simp]
theorem sliceHoriz_zero : sliceHoriz (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  ext i; simp

@[simp]
theorem sliceHoriz_add (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceHoriz (x + y) = sliceHoriz x + sliceHoriz y := by
  ext i; simp

@[simp]
theorem sliceHoriz_sub (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceHoriz (x - y) = sliceHoriz x - sliceHoriz y := by
  ext i; simp

@[simp]
theorem sliceHoriz_neg (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceHoriz (-x) = -sliceHoriz x := by
  ext i; simp

@[simp]
theorem sliceHoriz_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceHoriz (c • x) = c • sliceHoriz x := by
  ext i; simp

@[simp]
theorem sliceVert_zero : sliceVert (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  rfl

@[simp]
theorem sliceVert_add (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceVert (x + y) = sliceVert x + sliceVert y := by
  rfl

@[simp]
theorem sliceVert_sub (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceVert (x - y) = sliceVert x - sliceVert y := by
  rfl

@[simp]
theorem sliceVert_neg (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceVert (-x) = -sliceVert x := by
  rfl

@[simp]
theorem sliceVert_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceVert (c • x) = c * sliceVert x := by
  rfl

@[simp]
theorem mkSlice_zero : mkSlice (0 : EuclideanSpace ℝ (Fin d)) 0 = 0 := by
  ext j
  induction j using Fin.lastCases <;> simp

@[simp]
theorem mkSlice_add (x' y' : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    mkSlice (x' + y') (a + b) = mkSlice x' a + mkSlice y' b := by
  ext j
  induction j using Fin.lastCases <;> simp

@[simp]
theorem mkSlice_sub (x' y' : EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    mkSlice (x' - y') (a - b) = mkSlice x' a - mkSlice y' b := by
  ext j
  induction j using Fin.lastCases <;> simp

@[simp]
theorem mkSlice_neg (x' : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    mkSlice (-x') (-a) = -mkSlice x' a := by
  ext j
  induction j using Fin.lastCases <;> simp

@[simp]
theorem mkSlice_smul (c : ℝ) (x' : EuclideanSpace ℝ (Fin d)) (a : ℝ) :
    mkSlice (c • x') (c * a) = c • mkSlice x' a := by
  ext j
  induction j using Fin.lastCases <;> simp

@[simp]
theorem ambientHoriz_zero : ambientHoriz (0 : EuclideanSpace ℝ (Fin (d + 2))) = 0 := by
  ext i; simp

@[simp]
theorem ambientHoriz_add (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientHoriz (x + y) = ambientHoriz x + ambientHoriz y := by
  ext i; simp

@[simp]
theorem ambientHoriz_sub (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientHoriz (x - y) = ambientHoriz x - ambientHoriz y := by
  ext i; simp

@[simp]
theorem ambientHoriz_neg (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientHoriz (-x) = -ambientHoriz x := by
  ext i; simp

@[simp]
theorem ambientHoriz_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientHoriz (c • x) = c • ambientHoriz x := by
  ext i; simp

@[simp]
theorem ambientAxis_zero : ambientAxis (0 : EuclideanSpace ℝ (Fin (d + 2))) = 0 := by
  rfl

@[simp]
theorem ambientAxis_add (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientAxis (x + y) = ambientAxis x + ambientAxis y := by
  rfl

@[simp]
theorem ambientAxis_sub (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientAxis (x - y) = ambientAxis x - ambientAxis y := by
  rfl

@[simp]
theorem ambientAxis_neg (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientAxis (-x) = -ambientAxis x := by
  rfl

@[simp]
theorem ambientAxis_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientAxis (c • x) = c * ambientAxis x := by
  rfl

@[simp]
theorem ambientTransverse_zero : ambientTransverse (0 : EuclideanSpace ℝ (Fin (d + 2))) = 0 := by
  rfl

@[simp]
theorem ambientTransverse_add (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientTransverse (x + y) = ambientTransverse x + ambientTransverse y := by
  rfl

@[simp]
theorem ambientTransverse_sub (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientTransverse (x - y) = ambientTransverse x - ambientTransverse y := by
  rfl

@[simp]
theorem ambientTransverse_neg (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientTransverse (-x) = -ambientTransverse x := by
  rfl

@[simp]
theorem ambientTransverse_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientTransverse (c • x) = c * ambientTransverse x := by
  rfl

@[simp]
theorem ambientSliceProj_zero : ambientSliceProj (0 : EuclideanSpace ℝ (Fin (d + 2))) = 0 := by
  ext j; simp

@[simp]
theorem ambientSliceProj_add (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientSliceProj (x + y) = ambientSliceProj x + ambientSliceProj y := by
  ext j; simp

@[simp]
theorem ambientSliceProj_sub (x y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientSliceProj (x - y) = ambientSliceProj x - ambientSliceProj y := by
  ext j; simp

@[simp]
theorem ambientSliceProj_neg (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientSliceProj (-x) = -ambientSliceProj x := by
  ext j; simp

@[simp]
theorem ambientSliceProj_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientSliceProj (c • x) = c • ambientSliceProj x := by
  ext j; simp

@[simp]
theorem mkAmbient_zero : mkAmbient (0 : EuclideanSpace ℝ (Fin d)) 0 0 = 0 := by
  simp [mkAmbient]

@[simp]
theorem mkAmbient_add (x' y' : EuclideanSpace ℝ (Fin d)) (a₁ a₂ t₁ t₂ : ℝ) :
    mkAmbient (x' + y') (a₁ + a₂) (t₁ + t₂) = mkAmbient x' a₁ t₁ + mkAmbient y' a₂ t₂ := by
  simp [mkAmbient]

@[simp]
theorem mkAmbient_sub (x' y' : EuclideanSpace ℝ (Fin d)) (a₁ a₂ t₁ t₂ : ℝ) :
    mkAmbient (x' - y') (a₁ - a₂) (t₁ - t₂) = mkAmbient x' a₁ t₁ - mkAmbient y' a₂ t₂ := by
  simp [mkAmbient]

@[simp]
theorem mkAmbient_neg (x' : EuclideanSpace ℝ (Fin d)) (a t : ℝ) :
    mkAmbient (-x') (-a) (-t) = -mkAmbient x' a t := by
  simp [mkAmbient]

@[simp]
theorem mkAmbient_smul (c : ℝ) (x' : EuclideanSpace ℝ (Fin d)) (a t : ℝ) :
    mkAmbient (c • x') (c * a) (c * t) = c • mkAmbient x' a t := by
  simp [mkAmbient]

@[simp]
theorem embedSlice_zero : embedSlice (0 : EuclideanSpace ℝ (Fin (d + 1))) = 0 := by
  simp [embedSlice_eq_mkSlice]

@[simp]
theorem embedSlice_add (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSlice (x + y) = embedSlice x + embedSlice y := by
  ext k
  induction k using Fin.lastCases <;> simp

@[simp]
theorem embedSlice_sub (x y : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSlice (x - y) = embedSlice x - embedSlice y := by
  ext k
  induction k using Fin.lastCases <;> simp

@[simp]
theorem embedSlice_neg (x : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSlice (-x) = -embedSlice x := by
  ext k
  induction k using Fin.lastCases <;> simp

@[simp]
theorem embedSlice_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSlice (c • x) = c • embedSlice x := by
  ext k
  induction k using Fin.lastCases <;> simp

@[simp]
theorem embedSlice_single (j : Fin (d + 1)) (c : ℝ) :
    embedSlice (EuclideanSpace.single j c) = EuclideanSpace.single j.castSucc c := by
  ext k
  induction k using Fin.lastCases with
  | last =>
    simp [(Fin.castSucc_ne_last j).symm]
  | cast r =>
    simp [PiLp.single_apply, Fin.castSucc_inj]

theorem mkAmbient_single_last_castSucc (c : ℝ) :
    mkAmbient (0 : EuclideanSpace ℝ (Fin d)) c 0 =
      EuclideanSpace.single (Fin.last d).castSucc c := by
  rw [← embedSlice_mkSlice, show mkSlice (0 : EuclideanSpace ℝ (Fin d)) c =
      EuclideanSpace.single (Fin.last d) c by
    ext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp [Fin.castSucc_ne_last]]
  simp

theorem mkAmbient_single_last (c : ℝ) :
    mkAmbient (0 : EuclideanSpace ℝ (Fin d)) 0 c =
      EuclideanSpace.single (Fin.last (d + 1)) c := by
  ext k
  induction k using Fin.lastCases with
  | last => simp
  | cast j =>
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp

theorem mkAmbient_eq_embedSlice_add (x : EuclideanSpace ℝ (Fin (d + 1))) (a t : ℝ) :
    mkAmbient (sliceHoriz x) (sliceVert x + a) t =
      embedSlice x + a • EuclideanSpace.single (Fin.last d).castSucc 1 +
        t • EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  ext k
  induction k using Fin.lastCases with
  | last =>
    simp [(Fin.castSucc_ne_last _).symm]
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      simp [sliceVert_def]
    | cast i =>
      simp [Fin.castSucc_inj, Fin.castSucc_ne_last]

/-! ### Norms, distances, and continuity -/

theorem norm_sq_mkSlice (x' : EuclideanSpace ℝ (Fin d)) (xn : ℝ) :
    ‖mkSlice x' xn‖ ^ 2 = ‖x'‖ ^ 2 + xn ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, mkSlice_castSucc, mkSlice_last]

theorem norm_sq_mkAmbient (x' : EuclideanSpace ℝ (Fin d)) (xn t : ℝ) :
    ‖mkAmbient x' xn t‖ ^ 2 = ‖x'‖ ^ 2 + xn ^ 2 + t ^ 2 := by
  rw [mkAmbient_def, norm_sq_mkSlice, norm_sq_mkSlice]

theorem norm_sq_eq_sliceHoriz_add_sliceVert (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖x‖ ^ 2 = ‖sliceHoriz x‖ ^ 2 + sliceVert x ^ 2 := by
  simpa using norm_sq_mkSlice (sliceHoriz x) (sliceVert x)

theorem norm_sq_eq_ambientHoriz_add_ambientAxis_add_ambientTransverse
    (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖y‖ ^ 2 = ‖ambientHoriz y‖ ^ 2 + ambientAxis y ^ 2 + ambientTransverse y ^ 2 := by
  simpa using norm_sq_mkAmbient (ambientHoriz y) (ambientAxis y) (ambientTransverse y)

@[simp]
theorem norm_embedSlice (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖embedSlice x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), embedSlice_def, norm_sq_mkAmbient,
    norm_sq_eq_sliceHoriz_add_sliceVert]
  ring

theorem isometry_embedSlice : Isometry (embedSlice (d := d)) :=
  Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← embedSlice_sub, norm_embedSlice]

theorem lipschitzWith_embedSlice : LipschitzWith 1 (embedSlice (d := d)) :=
  isometry_embedSlice.lipschitzWith

theorem norm_sliceHoriz_le (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖sliceHoriz x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sliceHoriz_add_sliceVert]
  linarith [sq_nonneg (sliceVert x)]

theorem abs_sliceVert_le (x : EuclideanSpace ℝ (Fin (d + 1))) :
    |sliceVert x| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, norm_sq_eq_sliceHoriz_add_sliceVert]
  linarith [sq_nonneg ‖sliceHoriz x‖]

theorem norm_ambientHoriz_le (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖ambientHoriz y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sq_eq_ambientHoriz_add_ambientAxis_add_ambientTransverse]
  linarith [sq_nonneg (ambientAxis y), sq_nonneg (ambientTransverse y)]

theorem abs_ambientAxis_le (y : EuclideanSpace ℝ (Fin (d + 2))) :
    |ambientAxis y| ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs,
    norm_sq_eq_ambientHoriz_add_ambientAxis_add_ambientTransverse]
  linarith [sq_nonneg ‖ambientHoriz y‖, sq_nonneg (ambientTransverse y)]

theorem abs_ambientTransverse_le (y : EuclideanSpace ℝ (Fin (d + 2))) :
    |ambientTransverse y| ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs,
    norm_sq_eq_ambientHoriz_add_ambientAxis_add_ambientTransverse]
  linarith [sq_nonneg ‖ambientHoriz y‖, sq_nonneg (ambientAxis y)]

theorem norm_ambientSliceProj_le (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ‖ambientSliceProj y‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ambientSliceProj_eq_mkSlice, norm_sq_mkSlice,
    norm_sq_eq_ambientHoriz_add_ambientAxis_add_ambientTransverse]
  linarith [sq_nonneg (ambientTransverse y)]

theorem lipschitzWith_sliceHoriz : LipschitzWith 1 (sliceHoriz (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm, ← sliceHoriz_sub] using norm_sliceHoriz_le (x - y)

theorem lipschitzWith_sliceVert : LipschitzWith 1 (sliceVert (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm, Real.dist_eq, ← sliceVert_sub] using abs_sliceVert_le (x - y)

theorem lipschitzWith_ambientHoriz : LipschitzWith 1 (ambientHoriz (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm, ← ambientHoriz_sub] using norm_ambientHoriz_le (x - y)

theorem lipschitzWith_ambientAxis : LipschitzWith 1 (ambientAxis (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm, Real.dist_eq, ← ambientAxis_sub] using abs_ambientAxis_le (x - y)

theorem lipschitzWith_ambientTransverse : LipschitzWith 1 (ambientTransverse (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm, Real.dist_eq, ← ambientTransverse_sub] using abs_ambientTransverse_le (x - y)

theorem lipschitzWith_ambientSliceProj : LipschitzWith 1 (ambientSliceProj (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simpa [dist_eq_norm, ← ambientSliceProj_sub] using norm_ambientSliceProj_le (x - y)

@[fun_prop]
theorem continuous_sliceHoriz : Continuous (sliceHoriz (d := d)) :=
  lipschitzWith_sliceHoriz.continuous

@[fun_prop]
theorem continuous_sliceVert : Continuous (sliceVert (d := d)) :=
  lipschitzWith_sliceVert.continuous

@[fun_prop]
theorem continuous_ambientHoriz : Continuous (ambientHoriz (d := d)) :=
  lipschitzWith_ambientHoriz.continuous

@[fun_prop]
theorem continuous_ambientAxis : Continuous (ambientAxis (d := d)) :=
  lipschitzWith_ambientAxis.continuous

@[fun_prop]
theorem continuous_ambientTransverse : Continuous (ambientTransverse (d := d)) :=
  lipschitzWith_ambientTransverse.continuous

@[fun_prop]
theorem continuous_ambientSliceProj : Continuous (ambientSliceProj (d := d)) :=
  lipschitzWith_ambientSliceProj.continuous

@[fun_prop]
theorem continuous_embedSlice : Continuous (embedSlice (d := d)) :=
  isometry_embedSlice.continuous

/-! ### Isometric product equivalences and bundled linear maps -/

/-- Linear isometric equivalence between `EuclideanSpace ℝ (Fin (d + 1))` and
`WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))` sending `x` to `(sliceVert x, sliceHoriz x)`. -/
def sliceToNormalProd (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) where
  toFun x := WithLp.toLp 2 (sliceVert x, sliceHoriz x)
  invFun p := mkSlice p.snd p.fst
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    simp
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    simp
  left_inv x := by simp
  right_inv p := by
    apply (WithLp.ext_iff 2).2
    ext <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      norm_sq_eq_sliceHoriz_add_sliceVert]
    simp [add_comm]

@[simp]
theorem sliceToNormalProd_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceToNormalProd d x = WithLp.toLp 2 (sliceVert x, sliceHoriz x) := by
  rfl

@[simp]
theorem sliceToNormalProd_symm_apply (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :
    (sliceToNormalProd d).symm p = mkSlice p.snd p.fst := by
  rfl

/-- Linear isometric equivalence between `EuclideanSpace ℝ (Fin (d + 2))` and
`WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)` sending `y` to
`(ambientSliceProj y, ambientTransverse y)`. -/
def ambientToSliceProd (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) where
  toFun y := WithLp.toLp 2 (ambientSliceProj y, ambientTransverse y)
  invFun p := mkSlice p.fst p.snd
  map_add' x y := by
    apply (WithLp.ext_iff 2).2
    simp
  map_smul' c x := by
    apply (WithLp.ext_iff 2).2
    simp
  left_inv y := by simp
  right_inv p := by
    apply (WithLp.ext_iff 2).2
    ext <;> simp
  norm_map' y := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖ambientSliceProj y‖ ^ 2 + ‖ambientTransverse y‖ ^ 2 = ‖y‖ ^ 2
    rw [ambientSliceProj_eq_mkSlice, norm_sq_mkSlice,
      norm_sq_eq_ambientHoriz_add_ambientAxis_add_ambientTransverse]
    simp

@[simp]
theorem ambientToSliceProd_apply (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientToSliceProd d y = WithLp.toLp 2 (ambientSliceProj y, ambientTransverse y) := by
  rfl

@[simp]
theorem ambientToSliceProd_symm_apply (p : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)) :
    (ambientToSliceProd d).symm p = mkSlice p.fst p.snd := by
  rfl

@[fun_prop]
theorem continuous_mkSlice :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ mkSlice p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ mkSlice p.1 p.2) =
      fun p ↦ (sliceToNormalProd d).symm (WithLp.toLp 2 (p.2, p.1)) := rfl
  rw [h]
  fun_prop

@[fun_prop]
theorem continuous_mkAmbient :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × ℝ × ℝ ↦ mkAmbient p.1 p.2.1 p.2.2) := by
  simp only [mkAmbient_def]
  exact continuous_mkSlice.comp ((continuous_mkSlice.comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd))

/-- `sliceHoriz` as a continuous linear map. -/
def sliceHorizL (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := sliceHoriz
  map_add' := sliceHoriz_add
  map_smul' := sliceHoriz_smul
  cont := continuous_sliceHoriz

@[simp]
theorem sliceHorizL_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceHorizL d x = sliceHoriz x := by
  rfl

/-- `sliceVert` as a continuous linear functional. -/
def sliceVertL (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ where
  toFun := sliceVert
  map_add' := sliceVert_add
  map_smul' := sliceVert_smul
  cont := continuous_sliceVert

@[simp]
theorem sliceVertL_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    sliceVertL d x = sliceVert x := by
  rfl

/-- `embedSlice` as a linear isometry. -/
noncomputable def embedSliceₗᵢ (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 2)) where
  toFun := embedSlice
  map_add' := embedSlice_add
  map_smul' := embedSlice_smul
  norm_map' := norm_embedSlice

@[simp]
theorem embedSliceₗᵢ_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSliceₗᵢ d x = embedSlice x := by
  rfl

/-- `embedSlice` as a continuous linear map. -/
noncomputable def embedSliceL (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 2)) :=
  (embedSliceₗᵢ d).toContinuousLinearMap

@[simp]
theorem embedSliceL_apply (x : EuclideanSpace ℝ (Fin (d + 1))) :
    embedSliceL d x = embedSlice x := by
  rfl

/-- `ambientHoriz` as a continuous linear map. -/
def ambientHorizL (d : ℕ) : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := ambientHoriz
  map_add' := ambientHoriz_add
  map_smul' := ambientHoriz_smul
  cont := continuous_ambientHoriz

@[simp]
theorem ambientHorizL_apply (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientHorizL d y = ambientHoriz y := by
  rfl

/-- `ambientAxis` as a continuous linear functional. -/
def ambientAxisL (d : ℕ) : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ where
  toFun := ambientAxis
  map_add' := ambientAxis_add
  map_smul' := ambientAxis_smul
  cont := continuous_ambientAxis

@[simp]
theorem ambientAxisL_apply (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientAxisL d y = ambientAxis y := by
  rfl

/-- `ambientTransverse` as a continuous linear functional. -/
def ambientTransverseL (d : ℕ) : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] ℝ where
  toFun := ambientTransverse
  map_add' := ambientTransverse_add
  map_smul' := ambientTransverse_smul
  cont := continuous_ambientTransverse

@[simp]
theorem ambientTransverseL_apply (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientTransverseL d y = ambientTransverse y := by
  rfl

/-- `ambientSliceProj` as a continuous linear map. -/
def ambientSliceProjL (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun := ambientSliceProj
  map_add' := ambientSliceProj_add
  map_smul' := ambientSliceProj_smul
  cont := continuous_ambientSliceProj

@[simp]
theorem ambientSliceProjL_apply (y : EuclideanSpace ℝ (Fin (d + 2))) :
    ambientSliceProjL d y = ambientSliceProj y := by
  rfl

end Coordinates

section Epigraph

variable {d : ℕ}

/-! ### Lipschitz epigraphs and axial slices -/

/-- Strict epigraph `{y | ω y' y_{n+1} < y_n}` in `EuclideanSpace ℝ (Fin (d + 2))`. -/
def epigraph (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {y | ω (ambientHoriz y) (ambientTransverse y) < ambientAxis y}

/-- Axial hyperplane `p_{n+1} = {y | y_{n+1} = 0}` in `EuclideanSpace ℝ (Fin (d + 2))`. -/
def axialHyperplane (d : ℕ) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  {y | ambientTransverse y = 0}

/-- Axial slice `Σ = {x | ω x' 0 < x_n}` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
def axialSlice (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {x | ω (sliceHoriz x) 0 < sliceVert x}

/-- Definitional equation for `epigraph`. -/
theorem epigraph_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    epigraph ω = {y | ω (ambientHoriz y) (ambientTransverse y) < ambientAxis y} := by
  rfl

/-- Definitional equation for `axialHyperplane`. -/
theorem axialHyperplane_def (d : ℕ) :
    axialHyperplane d = {y | ambientTransverse y = 0} := by
  rfl

/-- Definitional equation for `axialSlice`. -/
theorem axialSlice_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    axialSlice ω = {x | ω (sliceHoriz x) 0 < sliceVert x} := by
  rfl

@[simp]
theorem mem_epigraph {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin (d + 2))} :
    y ∈ epigraph ω ↔ ω (ambientHoriz y) (ambientTransverse y) < ambientAxis y := by
  exact Iff.rfl

@[simp]
theorem mem_axialHyperplane {y : EuclideanSpace ℝ (Fin (d + 2))} :
    y ∈ axialHyperplane d ↔ ambientTransverse y = 0 := by
  exact Iff.rfl

@[simp]
theorem mem_axialSlice {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} :
    x ∈ axialSlice ω ↔ ω (sliceHoriz x) 0 < sliceVert x := by
  exact Iff.rfl

/-- The strict epigraph of a continuous function `ω` is open. -/
theorem isOpen_epigraph {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) : IsOpen (epigraph ω) :=
  isOpen_lt
    (hω.comp (continuous_ambientHoriz.prodMk continuous_ambientTransverse))
    continuous_ambientAxis

/-- The closure of `epigraph ω` is `{y | ω (ambientHoriz y) (ambientTransverse y) ≤ ambientAxis y}`
whenever `ω` is continuous. -/
theorem closure_epigraph_eq {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) :
    closure (epigraph ω) = {y | ω (ambientHoriz y) (ambientTransverse y) ≤ ambientAxis y} := by
  refine Subset.antisymm
    (closure_minimal (fun y (hy : y ∈ epigraph ω) ↦
      show ω (ambientHoriz y) (ambientTransverse y) ≤ ambientAxis y from le_of_lt hy) ?_)
    fun y hy ↦ ?_
  · exact isClosed_le
      (hω.comp (continuous_ambientHoriz.prodMk continuous_ambientTransverse))
      continuous_ambientAxis
  · have hlim : Tendsto (fun s : ℝ ↦ mkAmbient (ambientHoriz y) (ambientAxis y + s)
        (ambientTransverse y)) (𝓝[>] 0) (𝓝 y) := by
      have hcont : Continuous fun s : ℝ ↦ mkAmbient (ambientHoriz y) (ambientAxis y + s)
          (ambientTransverse y) := by fun_prop
      have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h0
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [mem_epigraph, ambientHoriz_mkAmbient, ambientTransverse_mkAmbient,
      ambientAxis_mkAmbient]
    linarith [show ω (ambientHoriz y) (ambientTransverse y) ≤ ambientAxis y from hy]

/-- The frontier of `epigraph ω` is the graph `{y | ambientAxis y = ω y' y_{n+1}}` whenever `ω`
is continuous. -/
theorem frontier_epigraph_eq {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) :
    frontier (epigraph ω) = {y | ambientAxis y = ω (ambientHoriz y) (ambientTransverse y)} := by
  rw [frontier, closure_epigraph_eq hω, (isOpen_epigraph hω).interior_eq]
  ext y
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_epigraph, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.symm.le, h.le⟩⟩

/-- The axial slice `axialSlice ω` is open whenever `ω` is continuous. -/
theorem isOpen_axialSlice {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) : IsOpen (axialSlice ω) :=
  isOpen_lt
    (hω.comp (continuous_sliceHoriz.prodMk continuous_const))
    continuous_sliceVert

/-- Identification of `sliceToNormalProd d '' axialSlice ω` with `TauCeti.normalEpigraph`. -/
theorem sliceToNormalProd_image_axialSlice {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) :
    sliceToNormalProd d '' axialSlice ω =
      (TauCeti.normalEpigraph
        ⟨fun x' ↦ ω x' 0, by fun_prop⟩ :
        Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa [TauCeti.mem_normalEpigraph, mem_axialSlice] using hx
  · intro hz
    refine ⟨(sliceToNormalProd d).symm z, ?_, (sliceToNormalProd d).apply_symm_apply z⟩
    simpa [TauCeti.mem_normalEpigraph, mem_axialSlice] using hz

/-- The closure of `axialSlice ω` is `{x | ω (sliceHoriz x) 0 ≤ sliceVert x}` whenever `ω` is
continuous. -/
theorem closure_axialSlice_eq {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) :
    closure (axialSlice ω) = {x | ω (sliceHoriz x) 0 ≤ sliceVert x} := by
  refine Subset.antisymm
    (closure_minimal (fun x (hx : x ∈ axialSlice ω) ↦
      show ω (sliceHoriz x) 0 ≤ sliceVert x from le_of_lt hx) ?_)
    fun x hx ↦ ?_
  · exact isClosed_le (hω.comp (continuous_sliceHoriz.prodMk continuous_const)) continuous_sliceVert
  · have hlim : Tendsto (fun s : ℝ ↦ mkSlice (sliceHoriz x) (sliceVert x + s))
        (𝓝[>] 0) (𝓝 x) := by
      have hcont : Continuous fun s : ℝ ↦ mkSlice (sliceHoriz x) (sliceVert x + s) := by fun_prop
      have h0 := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h0
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [mem_axialSlice, sliceHoriz_mkSlice, sliceVert_mkSlice]
    linarith [show ω (sliceHoriz x) 0 ≤ sliceVert x from hx]

/-- The frontier of `axialSlice ω` is `{x | sliceVert x = ω (sliceHoriz x) 0}` whenever `ω` is
continuous. -/
theorem frontier_axialSlice_eq {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) :
    frontier (axialSlice ω) = {x | sliceVert x = ω (sliceHoriz x) 0} := by
  rw [frontier, closure_axialSlice_eq hω, (isOpen_axialSlice hω).interior_eq]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred_eq, mem_axialSlice, not_lt]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.symm.le, h.le⟩⟩

/-- The axial embedding maps `axialSlice ω` onto `epigraph ω ∩ axialHyperplane d`. -/
theorem embedSlice_image_axialSlice (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    embedSlice '' axialSlice ω = epigraph ω ∩ axialHyperplane d := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨by simpa [mem_epigraph] using hx, by simp⟩
  · rintro ⟨hy, h0⟩
    refine ⟨ambientSliceProj y, ?_, ?_⟩
    · simpa [mem_axialSlice, show ambientTransverse y = 0 from h0] using hy
    · rw [embedSlice_def, sliceHoriz_ambientSliceProj, sliceVert_ambientSliceProj, ← h0,
        mkAmbient_ambientHoriz_ambientAxis_ambientTransverse]

/-- The frontier of `axialSlice ω` has zero Lebesgue measure when `ω` is continuous. -/
theorem volume_frontier_axialSlice {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) :
    volume (frontier (axialSlice ω)) = 0 := by
  let f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ × EuclideanSpace ℝ (Fin d) :=
    WithLp.ofLp ∘ sliceToNormalProd d
  have hmp : MeasurePreserving f volume volume :=
    (WithLp.volume_preserving_ofLp ℝ (EuclideanSpace ℝ (Fin d))).comp
      (sliceToNormalProd d).measurePreserving
  let graph : Set (ℝ × EuclideanSpace ℝ (Fin d)) := {p | p.1 = ω p.2 0}
  have hgraph_closed : IsClosed graph :=
    isClosed_eq continuous_fst (hω.comp (continuous_snd.prodMk continuous_const))
  have hpre : f ⁻¹' graph = frontier (axialSlice ω) := by
    rw [frontier_axialSlice_eq hω]
    ext x
    simp [f, graph]
  rw [← hpre, hmp.measure_preimage hgraph_closed.measurableSet.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply_symm hgraph_closed.measurableSet]
  have hslice : ∀ x' : EuclideanSpace ℝ (Fin d),
      (volume : Measure ℝ) ((fun t : ℝ ↦ (t, x')) ⁻¹' graph) = 0 := fun x' ↦ by
    have heq : ((fun t : ℝ ↦ (t, x')) ⁻¹' graph) = {ω x' 0} := rfl
    rw [heq, measure_singleton]
  rw [lintegral_congr hslice, lintegral_zero]

/-! ### Topological support on the closed axial slice -/

/-- Topological support of `f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ` restricted to
`closure (axialSlice ω)`, embedded back into `EuclideanSpace ℝ (Fin (d + 1))`. -/
noncomputable def sliceSupport (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  Subtype.val '' tsupport (fun x : closure (axialSlice ω) ↦ f x)

/-- Definitional equation for `sliceSupport`. -/
theorem sliceSupport_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    sliceSupport ω f = Subtype.val '' tsupport (fun x : closure (axialSlice ω) ↦ f x) := by
  rfl

/-- `sliceSupport ω f` is closed in `EuclideanSpace ℝ (Fin (d + 1))`. -/
theorem isClosed_sliceSupport (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : IsClosed (sliceSupport ω f) :=
  isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_tsupport _)

/-- `sliceSupport ω f` is measurable. -/
theorem measurableSet_sliceSupport (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : MeasurableSet (sliceSupport ω f) :=
  (isClosed_sliceSupport ω f).measurableSet

/-- `sliceSupport ω f` is contained in `closure (axialSlice ω)`. -/
theorem sliceSupport_subset_closure (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    sliceSupport ω f ⊆ closure (axialSlice ω) :=
  Subtype.coe_image_subset (closure (axialSlice ω)) _

/-- `sliceSupport ω f` is compact when `f` has compact support on `closure (axialSlice ω)`. -/
theorem isCompact_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf : HasCompactSupport (fun x : closure (axialSlice ω) ↦ f x)) :
    IsCompact (sliceSupport ω f) :=
  hf.isCompact.image continuous_subtype_val

/-- A function vanishes at any point of `closure (axialSlice ω)` outside `sliceSupport ω f`. -/
theorem eq_zero_of_notMem_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx_clos : x ∈ closure (axialSlice ω)) (hx_supp : x ∉ sliceSupport ω f) :
    f x = 0 := by
  have hsub : (⟨x, hx_clos⟩ : closure (axialSlice ω)) ∉
      tsupport (fun y : closure (axialSlice ω) ↦ f y) := by
    intro hmem
    exact hx_supp ⟨⟨x, hx_clos⟩, hmem, rfl⟩
  exact image_eq_zero_of_notMem_tsupport (f := fun y : closure (axialSlice ω) ↦ f y) hsub

/-- On the open slice `axialSlice ω`, `f` vanishes identically in a neighborhood of any point
outside `sliceSupport ω f`. -/
theorem eventuallyEq_zero_of_notMem_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ axialSlice ω \ sliceSupport ω f) :
    f =ᶠ[𝓝 x] 0 := by
  have hopen : IsOpen (axialSlice ω \ sliceSupport ω f) :=
    (isOpen_axialSlice hω).sdiff (isClosed_sliceSupport ω f)
  filter_upwards [hopen.mem_nhds hx] with y hy
  exact eq_zero_of_notMem_sliceSupport (subset_closure hy.1) hy.2

/-- On `axialSlice ω \ sliceSupport ω f`, the Fréchet derivative of `f` vanishes. -/
theorem fderiv_eq_zero_of_notMem_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ axialSlice ω \ sliceSupport ω f) :
    fderiv ℝ f x = 0 := by
  rw [Filter.EventuallyEq.fderiv_eq (eventuallyEq_zero_of_notMem_sliceSupport hω hx),
    fderiv_zero, Pi.zero_apply]

end Epigraph

section CircularCone

variable {d : ℕ}

/-! ### Circular cone specialization -/

/-- Circular-cone profile `ω_λ(x', t) = λ √(‖x'‖² + t²)`. -/
noncomputable def coneProfile (lam : ℝ) (x' : EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  lam * Real.sqrt (‖x'‖ ^ 2 + t ^ 2)

/-- Uncurried circular-cone profile on `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
noncomputable def coneProfileMap (lam : ℝ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
  fun p ↦ coneProfile lam p.fst p.snd

/-- Circular cone `Ω_λ = epigraph (coneProfile lam)` in `EuclideanSpace ℝ (Fin (d + 2))`. -/
noncomputable def circularCone (d : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  epigraph (coneProfile lam)

/-- Axial slice `Σ = axialSlice (coneProfile lam)` in `EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose] noncomputable def coneSlice (d : ℕ) (lam : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  axialSlice (coneProfile lam)

/-- Definitional equation for `coneProfile`. -/
theorem coneProfile_def (lam : ℝ) (x' : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    coneProfile lam x' t = lam * Real.sqrt (‖x'‖ ^ 2 + t ^ 2) := by
  rfl

/-- Definitional equation for `coneProfileMap`. -/
theorem coneProfileMap_def (lam : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    coneProfileMap lam p = coneProfile lam p.fst p.snd := by
  rfl

/-- Definitional equation for `circularCone`. -/
theorem circularCone_def (d : ℕ) (lam : ℝ) :
    circularCone d lam = epigraph (coneProfile lam) := by
  rfl

/-- Definitional equation for `coneSlice`. -/
theorem coneSlice_def (d : ℕ) (lam : ℝ) :
    coneSlice d lam = axialSlice (coneProfile lam) := by
  rfl

@[simp]
theorem coneProfile_zero (lam : ℝ) (x' : EuclideanSpace ℝ (Fin d)) :
    coneProfile lam x' 0 = lam * ‖x'‖ := by
  simp [coneProfile, Real.sqrt_sq (norm_nonneg x')]

theorem coneProfileMap_eq_mul_norm (lam : ℝ) (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    coneProfileMap lam p = lam * ‖p‖ := by
  rw [coneProfileMap_def, coneProfile_def]
  have hsq : ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + p.snd ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using WithLp.prod_norm_sq_eq_of_L2 p
  rw [← hsq, Real.sqrt_sq (norm_nonneg p)]

@[fun_prop]
theorem continuous_coneProfile (lam : ℝ) :
    Continuous (Function.uncurry (coneProfile (d := d) lam)) := by
  change Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ lam * Real.sqrt (‖p.1‖ ^ 2 + p.2 ^ 2)
  fun_prop

@[fun_prop]
theorem continuous_coneProfileMap (lam : ℝ) :
    Continuous (coneProfileMap (d := d) lam) := by
  rw [show coneProfileMap (d := d) lam = fun p ↦ lam * ‖p‖ from
    funext (coneProfileMap_eq_mul_norm lam)]
  fun_prop

/-- For `λ ≥ 0`, `coneProfileMap lam` is `λ`-Lipschitz on
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
theorem lipschitzWith_coneProfileMap {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith ⟨lam, hlam⟩ (coneProfileMap (d := d) lam) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [coneProfileMap_eq_mul_norm, coneProfileMap_eq_mul_norm, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg hlam]
  change lam * |‖p‖ - ‖q‖| ≤ lam * dist p q
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le p q) hlam

/-- For `λ ≥ 0`, `x' ↦ coneProfile lam x' 0` is `λ`-Lipschitz on
`EuclideanSpace ℝ (Fin d)`. -/
theorem lipschitzWith_coneProfile_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    LipschitzWith ⟨lam, hlam⟩ (fun x' : EuclideanSpace ℝ (Fin d) ↦ coneProfile lam x' 0) := by
  refine LipschitzWith.of_dist_le_mul fun x' y' ↦ ?_
  simp only [coneProfile_zero, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hlam]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x' y') hlam

/-- For `λ ≥ 0`, the circular cone `circularCone d lam` is convex. -/
theorem convex_circularCone {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ (circularCone d lam) := by
  intro y hy z hz a b ha hb hab
  let Φ : EuclideanSpace ℝ (Fin (d + 2)) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).symm.toContinuousLinearMap
      ∘L
      { toFun := fun w ↦ (ambientHoriz w, ambientTransverse w)
        map_add' := fun u v ↦ by ext <;> simp
        map_smul' := fun c u ↦ by ext <;> simp
        cont := continuous_ambientHoriz.prodMk continuous_ambientTransverse }
  have hΦ_norm : ∀ w : EuclideanSpace ℝ (Fin (d + 2)),
      coneProfile lam (ambientHoriz w) (ambientTransverse w) = lam * ‖Φ w‖ := fun w ↦ by
    simpa [Φ, coneProfileMap] using coneProfileMap_eq_mul_norm lam (Φ w)
  rw [circularCone_def, mem_epigraph] at hy hz ⊢
  rw [hΦ_norm] at hy hz ⊢
  rw [map_add, map_smul, map_smul, ambientAxis_add, ambientAxis_smul, ambientAxis_smul]
  have hnorm_le : ‖a • Φ y + b • Φ z‖ ≤ a * ‖Φ y‖ + b * ‖Φ z‖ := by
    calc ‖a • Φ y + b • Φ z‖
        ≤ ‖a • Φ y‖ + ‖b • Φ z‖ := norm_add_le _ _
      _ = a * ‖Φ y‖ + b * ‖Φ z‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmul_le : lam * ‖a • Φ y + b • Φ z‖ ≤ a * (lam * ‖Φ y‖) + b * (lam * ‖Φ z‖) := by
    calc lam * ‖a • Φ y + b • Φ z‖
        ≤ lam * (a * ‖Φ y‖ + b * ‖Φ z‖) := mul_le_mul_of_nonneg_left hnorm_le hlam
      _ = a * (lam * ‖Φ y‖) + b * (lam * ‖Φ z‖) := by ring
  have hstrict : a * (lam * ‖Φ y‖) + b * (lam * ‖Φ z‖) < a * ambientAxis y + b * ambientAxis z := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      simpa [hb1] using hz
    · have h1 : a * (lam * ‖Φ y‖) < a * ambientAxis y := mul_lt_mul_of_pos_left hy ha_pos
      have h2 : b * (lam * ‖Φ z‖) ≤ b * ambientAxis z := mul_le_mul_of_nonneg_left hz.le hb
      linarith
  exact lt_of_le_of_lt hmul_le hstrict

/-- The circular cone `circularCone d lam` is open. -/
theorem isOpen_circularCone (d : ℕ) (lam : ℝ) : IsOpen (circularCone d lam) :=
  isOpen_epigraph (continuous_coneProfile lam)

/-- Closure of `circularCone d lam`. -/
theorem closure_circularCone_eq (d : ℕ) (lam : ℝ) :
    closure (circularCone d lam) =
      {y | coneProfile lam (ambientHoriz y) (ambientTransverse y) ≤ ambientAxis y} :=
  closure_epigraph_eq (continuous_coneProfile lam)

/-- Frontier of `circularCone d lam`. -/
theorem frontier_circularCone_eq (d : ℕ) (lam : ℝ) :
    frontier (circularCone d lam) =
      {y | ambientAxis y = coneProfile lam (ambientHoriz y) (ambientTransverse y)} :=
  frontier_epigraph_eq (continuous_coneProfile lam)

/-- The circular-cone slice `coneSlice d lam` is open. -/
theorem isOpen_coneSlice (d : ℕ) (lam : ℝ) : IsOpen (coneSlice d lam) :=
  isOpen_axialSlice (continuous_coneProfile lam)

theorem mem_coneSlice_iff (lam : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    x ∈ coneSlice d lam ↔ lam * ‖sliceHoriz x‖ < sliceVert x := by
  simp [coneSlice_def, mem_axialSlice]

/-- Closure of `coneSlice d lam`. -/
theorem closure_coneSlice_eq (d : ℕ) (lam : ℝ) :
    closure (coneSlice d lam) = {x | lam * ‖sliceHoriz x‖ ≤ sliceVert x} := by
  rw [coneSlice_def, closure_axialSlice_eq (continuous_coneProfile lam)]
  simp only [coneProfile_zero]

/-- Frontier of `coneSlice d lam`. -/
theorem frontier_coneSlice_eq (d : ℕ) (lam : ℝ) :
    frontier (coneSlice d lam) = {x | sliceVert x = lam * ‖sliceHoriz x‖} := by
  rw [coneSlice_def, frontier_axialSlice_eq (continuous_coneProfile lam)]
  simp only [coneProfile_zero]

/-- The frontier of `coneSlice d lam` has zero Lebesgue measure. -/
theorem volume_frontier_coneSlice (d : ℕ) (lam : ℝ) :
    volume (frontier (coneSlice d lam)) = 0 :=
  volume_frontier_axialSlice (continuous_coneProfile lam)

end CircularCone

end Papers.arxiv_2502_21205

end
