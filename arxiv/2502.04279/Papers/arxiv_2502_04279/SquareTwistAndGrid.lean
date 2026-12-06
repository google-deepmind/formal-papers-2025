module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Hull, Marcus Michelen, Corrine
   Yap, "On random locally flat-foldable origami", arXiv:2502.04279,
   https://arxiv.org/abs/2502.04279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import PaperLib.Combinatorics.OrigamiFlatFold.FaceFlip
public import PaperLib.Combinatorics.OrigamiFlatFold.SingleVertex
public import PaperLib.Combinatorics.OrigamiFlatFold.StampGrid
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Probability.MarkovChain.DirichletComparison
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_2502_04279.Prelims

import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Face-Flip Mixing on Square Twist Tessellations and Square Grids

Formalizes Sections 3.1 (`\label{sec:sqtwist}`) and 3.2 (`\label{thm:mixing-square-grid}`) of
Hull, Michelen, and Yap (`arXiv:2502.04279`):

- **Square twist tessellations (`\label{sec:sqtwist}`)**: single-vertex flat-foldability at
  `(90°, 45°, 90°, 135°)` (`isFoldableFlatVertex_squareTwistAngles_iff`), general square twist
  patterns (`SquareTwistPattern`) and the `1 × 1` witness (`unitSquareTwist`), hypercube flip-graph
  isomorphism (`SquareTwistPattern.flipGraphIsoHypercube`), conjugacy with `coordFlipLazyMatrix`
  (`SquareTwistPattern.coordFlipLazyMatrix_configEquivHypercube`), and `O(n log n)` mixing
  (`mixingTime_squareTwist_le`, `\label{thm:mixing-square-twist}`).
- **Square grid (`S_{m,n}`, `\label{thm:mixing-square-grid}`)**: cell boundary creases
  (`stampFaceBoundary`), universal face flippability (`isFlippableFace_stampGrid`), 2-to-1
  antipodal fiber characterization and surjectivity (`stampPhi_eq_iff`, `surjective_stampPhi`,
  `exists_stampMultiFlip_eq`), face-flip commutativity (`faceFlip_stampFaceBoundary_comm`),
  quotient Cayley graph isomorphism (`stampFlipGraphIsoCayley`), strong Markov lumping
  (`isMarkovLumping_stampGrid`), and `O(N log N)` mixing (`mixingTime_squareGrid_le`).

## Main declarations

- `Papers.arxiv_2502_04279.SquareTwistPattern`,
  `Papers.arxiv_2502_04279.SquareTwistPattern.flipGraphIsoHypercube`,
  `Papers.arxiv_2502_04279.mixingTime_squareTwist_le`,
  `Papers.arxiv_2502_04279.unitSquareTwist`.
- `Papers.arxiv_2502_04279.stampFaceBoundary`,
  `Papers.arxiv_2502_04279.isFlippableFace_stampGrid`,
  `Papers.arxiv_2502_04279.exists_stampMultiFlip_eq`,
  `Papers.arxiv_2502_04279.stampFlipGraphIsoCayley`,
  `Papers.arxiv_2502_04279.isMarkovLumping_stampGrid`,
  `Papers.arxiv_2502_04279.mixingTime_squareGrid_le`.

## Source correspondence

- `\label{sec:sqtwist}` Proposition: `SquareTwistPattern.flipGraphIsoHypercube`,
  `SquareTwistPattern.nonempty_flipGraphIsoHypercube`
- `\label{thm:mixing-square-twist}`: `mixingTime_squareTwist_le`
- `\label{thm:mixing-square-grid}` observations & Proposition: `isFlippableFace_stampGrid`,
  `exists_stampMultiFlip_eq`, `faceFlip_stampFaceBoundary_comm`, `stampFlipGraphIsoCayley`,
  `nonempty_stampFlipGraphIsoCayley`
- `\label{thm:mixing-square-grid}`: `mixingTime_squareGrid_le`

## Formalization notes

- In `main.tex:472`, the subset of face flips transforming one locally flat-foldable assignment on
  `S_{m,n}` (`1 ≤ m`, `1 ≤ n`) into another is unique up to complementation, as used in the proof
  on `main.tex:482-485`.
-/

public section

namespace Papers.arxiv_2502_04279

open Combinatorics.Grid Finset Matrix OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 3.1 Square twist tessellations (`\label{sec:sqtwist}`) -/

/-- Cyclic sector angle sequence `(90, 45, 90, 135)` at each interior square-twist vertex. -/
def squareTwistAngles : Fin (2 * 2) → ℤ := ![90, 45, 90, 135]

lemma squareTwistAngles_def : squareTwistAngles = ![90, 45, 90, 135] := by rfl
@[simp, grind =] lemma squareTwistAngles_zero : squareTwistAngles 0 = 90 := by rfl
@[simp, grind =] lemma squareTwistAngles_one : squareTwistAngles 1 = 45 := by rfl
@[simp, grind =] lemma squareTwistAngles_two : squareTwistAngles 2 = 90 := by rfl
@[simp, grind =] lemma squareTwistAngles_three : squareTwistAngles 3 = 135 := by rfl

/-- Positivity of the sector angles `(90, 45, 90, 135)`. -/
lemma isPositiveAngleSeq_squareTwistAngles : IsPositiveAngleSeq squareTwistAngles := by
  intro i; fin_cases i <;> decide

/-- Kawasaki's alternating angle condition `90 - 45 + 90 - 135 = 0` for `squareTwistAngles`. -/
lemma satisfiesKawasaki_squareTwistAngles : SatisfiesKawasaki squareTwistAngles := by
  rw [satisfiesKawasaki_iff, alternatingAngleSum_def, Fin.sum_univ_four]; simp

/-- **Local flat-foldability at a square-twist vertex** (`\label{sec:sqtwist}`): around
`(90°, 45°, 90°, 135°)`, `big_little_big` forces `τ 1 ≠ τ 2` at `45°` and `maekawa_sum_toInt`
forces `τ 3 = τ 0` at `135°`. -/
theorem isFoldableFlatVertex_squareTwistAngles_iff (τ : MVAssignment (Fin (2 * 2))) :
    IsFoldableFlatVertex (by omega : 0 < 2) squareTwistAngles τ ↔ τ 1 ≠ τ 2 ∧ τ 3 = τ 0 := by
  constructor
  · intro hfold
    have h12 : τ 1 ≠ τ 2 := by
      have hblb := big_little_big (n := 2) (by omega) (i := 1)
        isPositiveAngleSeq_squareTwistAngles satisfiesKawasaki_squareTwistAngles hfold
        (by rw [show cyclicPred (by omega : 0 < 2 * 2) 1 = 0 by decide]; decide)
        (by rw [show cyclicSucc (by omega : 0 < 2 * 2) 1 = 2 by decide]; decide)
      simpa [show cyclicSucc (by omega : 0 < 2 * 2) 1 = 2 by decide] using hblb
    have hM := maekawa_sum_toInt (n := 2) (by omega)
      isPositiveAngleSeq_squareTwistAngles satisfiesKawasaki_squareTwistAngles hfold
    rw [Fin.sum_univ_four] at hM
    have hsum12 := CreaseSign.toInt_add_toInt_eq_zero_of_ne h12
    refine ⟨h12, ?_⟩
    cases h0 : τ 0 <;> cases h3 : τ 3 <;> simp only [h0, h3, CreaseSign.toInt_mountain,
      CreaseSign.toInt_valley] at hM <;> first | rfl | omega
  · rintro ⟨h12, h30⟩
    rw [show τ = ![τ 0, τ 1, τ 2, τ 3] from funext fun i ↦ by fin_cases i <;> rfl]
    cases h0 : τ 0 <;> cases h1 : τ 1 <;> cases h2 : τ 2 <;> cases h3 : τ 3 <;>
      simp only [h0, h1, h2, h3] at h12 h30 ⊢
    all_goals first | exact absurd rfl h12 | exact absurd h30 (by decide) |
      (rw [squareTwistAngles_def]; decide)

/-- Valid MV assignments on an interior `4`-crease parallelogram face (`\label{fig:sqtwist}`). -/
theorem parallelogram_valid_pair (τ : MVAssignment (Fin 4)) :
    (τ 0 ≠ τ 1 ∧ τ 1 = τ 2 ∧ τ 2 ≠ τ 3 ∧ τ 3 = τ 0) ↔
      τ = ![.mountain, .valley, .valley, .mountain] ∨
        τ = MVAssignment.flip ![.mountain, .valley, .valley, .mountain] := by
  rw [show τ = ![τ 0, τ 1, τ 2, τ 3] from funext fun i ↦ by fin_cases i <;> rfl]
  cases τ 0 <;> cases τ 1 <;> cases τ 2 <;> cases τ 3 <;> decide

/-- Valid MV assignments on an interior `4`-crease trapezoid face (`\label{fig:sqtwist}`). -/
theorem trapezoid_valid_pair (τ : MVAssignment (Fin 4)) :
    (τ 0 ≠ τ 1 ∧ τ 1 ≠ τ 2 ∧ τ 2 = τ 3 ∧ τ 3 = τ 0) ↔
      τ = ![.mountain, .valley, .mountain, .mountain] ∨
        τ = MVAssignment.flip ![.mountain, .valley, .mountain, .mountain] := by
  rw [show τ = ![τ 0, τ 1, τ 2, τ 3] from funext fun i ↦ by fin_cases i <;> rfl]
  cases τ 0 <;> cases τ 1 <;> cases τ 2 <;> cases τ 3 <;> decide

/-- Degree-4 crease pattern of a square twist tessellation (`\label{sec:sqtwist}`) with proper
2-face-coloring `F_rect ⊕ F_nonrect` and cyclic vertex sector angles `(90°, 45°, 90°, 135°)`. -/
structure SquareTwistPattern (E V F_rect F_nonrect : Type*) where
  /-- Four incident creases around `v : V` in cyclic order of `(90°, 45°, 90°, 135°)`. -/
  vertexCrease : V → Fin (2 * 2) → E
  /-- Distinctness of the four creases around each vertex. -/
  vertexCrease_injective : ∀ v : V, Function.Injective (vertexCrease v)
  /-- Boundary crease finset of each rectangular (`Sum.inl`) or non-rectangular (`Sum.inr`) face. -/
  boundary : F_rect ⊕ F_nonrect → Finset E
  /-- Unique rectangular face bordering each crease under the proper 2-face-coloring. -/
  rectOf : E → F_rect
  /-- Unique non-rectangular face bordering each crease under the proper 2-face-coloring. -/
  nonrectOf : E → F_nonrect
  /-- Boundary membership for rectangular faces. -/
  mem_boundary_inl : ∀ (g : F_rect) (e : E), e ∈ boundary (.inl g) ↔ rectOf e = g
  /-- Boundary membership for non-rectangular faces. -/
  mem_boundary_inr : ∀ (f : F_nonrect) (e : E), e ∈ boundary (.inr f) ↔ nonrectOf e = f
  /-- Every non-rectangular face has at least one boundary crease. -/
  boundary_inr_nonempty : ∀ f : F_nonrect, (boundary (.inr f)).Nonempty
  /-- Creases `1, 2` at `v` bound the same `45°` non-rectangular sector. -/
  nonrectOf_45 : ∀ v : V, nonrectOf (vertexCrease v 1) = nonrectOf (vertexCrease v 2)
  /-- Creases `3, 0` at `v` bound the same `135°` non-rectangular sector. -/
  nonrectOf_135 : ∀ v : V, nonrectOf (vertexCrease v 3) = nonrectOf (vertexCrease v 0)
  /-- Every rectangular face meets a `90°` sector at some vertex `v`, containing exactly one of the
  two creases bounding `v`'s adjacent `45°` corner. -/
  rect_splits_45 : ∀ g : F_rect, ∃ v : V,
    (vertexCrease v 1 ∈ boundary (.inl g) ↔ vertexCrease v 2 ∉ boundary (.inl g))
  /-- Boundary creases of each non-rectangular face `f` are connected via `45°` and `135°`
  corners. -/
  face_corner_connected : ∀ (f : F_nonrect), ∀ e ∈ boundary (.inr f), ∀ e' ∈ boundary (.inr f),
    Relation.ReflTransGen
      (fun a b ↦ ∃ v : V,
        (a = vertexCrease v 1 ∧ b = vertexCrease v 2) ∨
        (a = vertexCrease v 2 ∧ b = vertexCrease v 1) ∨
        (a = vertexCrease v 3 ∧ b = vertexCrease v 0) ∨
        (a = vertexCrease v 0 ∧ b = vertexCrease v 3))
      e e'
  /-- Reference locally flat-foldable MV assignment witnessing non-emptiness of the state space. -/
  baseConfig : MVAssignment E
  /-- Every interior vertex is locally flat-foldable under `baseConfig`. -/
  baseConfig_valid : ∀ v : V,
    IsFoldableFlatVertex (by omega : 0 < 2) squareTwistAngles
      (fun i ↦ baseConfig (vertexCrease v i))

namespace SquareTwistPattern

variable {E V F_rect F_nonrect : Type*}

/-- Local flat-foldability of `σ : MVAssignment E` at every vertex of `T`. -/
def IsValid (T : SquareTwistPattern E V F_rect F_nonrect) (σ : MVAssignment E) : Prop :=
  ∀ v : V, IsFoldableFlatVertex (by omega : 0 < 2) squareTwistAngles
    (fun i ↦ σ (T.vertexCrease v i))

lemma isValid_def (T : SquareTwistPattern E V F_rect F_nonrect) :
    T.IsValid = fun σ ↦ ∀ v : V, IsFoldableFlatVertex (by omega : 0 < 2) squareTwistAngles
      (fun i ↦ σ (T.vertexCrease v i)) := by rfl

@[simp, grind =]
lemma isValid_iff (T : SquareTwistPattern E V F_rect F_nonrect) (σ : MVAssignment E) :
    T.IsValid σ ↔ ∀ v : V, IsFoldableFlatVertex (by omega : 0 < 2) squareTwistAngles
      (fun i ↦ σ (T.vertexCrease v i)) := by rfl

/-- Decidability of `T.IsValid` when `V` is finite. -/
instance instDecidablePredIsValid [Fintype V] (T : SquareTwistPattern E V F_rect F_nonrect) :
    DecidablePred T.IsValid :=
  fun σ ↦ decidable_of_iff _ (T.isValid_iff σ).symm

/-- View `T` as a finite crease pattern `FinCreasePattern E V` (`\label{subsec:gibbs}`). -/
def toFinCreasePattern [DecidableEq E] (T : SquareTwistPattern E V F_rect F_nonrect) :
    FinCreasePattern E V where
  incEdges v := Finset.univ.image (T.vertexCrease v)
  localValidBool v σ := decide (IsFoldableFlatVertex (by omega : 0 < 2) squareTwistAngles
    (fun i ↦ σ (T.vertexCrease v i)))
  localValid_depends v σ τ h := by
    rw [show (fun i ↦ σ (T.vertexCrease v i)) = fun i ↦ τ (T.vertexCrease v i) from
      funext fun i ↦ h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]

lemma isLocallyValid_toFinCreasePattern [DecidableEq E]
    (T : SquareTwistPattern E V F_rect F_nonrect) (σ : MVAssignment E) :
    T.toFinCreasePattern.IsLocallyValid σ ↔ T.IsValid σ := by
  simp [FinCreasePattern.isLocallyValid_iff, FinCreasePattern.localValid_iff, toFinCreasePattern]

/-- Validity of the reference assignment `T.baseConfig`. -/
lemma isValid_baseConfig (T : SquareTwistPattern E V F_rect F_nonrect) :
    T.IsValid T.baseConfig := T.baseConfig_valid

/-- Characterization of `T.IsValid` via `45°` opposite-sign and `135°` equal-sign corners. -/
theorem isValid_iff_corners (T : SquareTwistPattern E V F_rect F_nonrect) (σ : MVAssignment E) :
    T.IsValid σ ↔ ∀ v : V,
      σ (T.vertexCrease v 1) ≠ σ (T.vertexCrease v 2) ∧
        σ (T.vertexCrease v 3) = σ (T.vertexCrease v 0) := by
  simp only [isValid_iff, isFoldableFlatVertex_squareTwistAngles_iff]

/-- **Rectangular faces are never flippable** (`\label{sec:sqtwist}`): flipping a rectangular face
reverses exactly one crease of an adjacent `45°` corner, violating `big_little_big`. -/
theorem not_isFlippableFace_inl [DecidableEq E] (T : SquareTwistPattern E V F_rect F_nonrect)
    {σ : MVAssignment E} (hσ : T.IsValid σ) (g : F_rect) :
    ¬ IsFlippableFace T.IsValid T.boundary σ (.inl g) := by
  intro hfl
  obtain ⟨v, hv⟩ := T.rect_splits_45 g
  have h12 := ((T.isValid_iff_corners σ).mp hσ v).1
  have hfl_val := (isFlippableFace_iff T.IsValid T.boundary σ (.inl g)).mp hfl
  have hfl12 := ((T.isValid_iff_corners _).mp hfl_val v).1
  by_cases h1 : T.vertexCrease v 1 ∈ T.boundary (.inl g)
  · simp only [faceFlip_apply, h1, hv.mp h1, ↓reduceIte] at hfl12
    exact hfl12 (CreaseSign.eq_flip_of_ne h12.symm).symm
  · have h2 : T.vertexCrease v 2 ∈ T.boundary (.inl g) :=
      Decidable.byContradiction fun h2 ↦ h1 (hv.mpr h2)
    simp only [faceFlip_apply, h1, h2, ↓reduceIte] at hfl12
    exact hfl12 (CreaseSign.eq_flip_of_ne h12)

/-- **Non-rectangular faces are always flippable** (`\label{sec:sqtwist}`). -/
theorem isFlippableFace_inr [DecidableEq E] (T : SquareTwistPattern E V F_rect F_nonrect)
    {σ : MVAssignment E} (hσ : T.IsValid σ) (f : F_nonrect) :
    IsFlippableFace T.IsValid T.boundary σ (.inr f) := by
  rw [isFlippableFace_iff, T.isValid_iff_corners]
  intro v
  obtain ⟨h12, h30⟩ := (T.isValid_iff_corners σ).mp hσ v
  have hb45 : T.vertexCrease v 1 ∈ T.boundary (.inr f) ↔
      T.vertexCrease v 2 ∈ T.boundary (.inr f) := by
    rw [T.mem_boundary_inr, T.mem_boundary_inr, T.nonrectOf_45 v]
  have hb135 : T.vertexCrease v 3 ∈ T.boundary (.inr f) ↔
      T.vertexCrease v 0 ∈ T.boundary (.inr f) := by
    rw [T.mem_boundary_inr, T.mem_boundary_inr, T.nonrectOf_135 v]
  refine ⟨?_, ?_⟩
  · by_cases h1 : T.vertexCrease v 1 ∈ T.boundary (.inr f)
    · simpa [faceFlip_apply, h1, hb45.mp h1] using CreaseSign.flip.injective.ne h12
    · simpa [faceFlip_apply, h1, mt hb45.mpr h1] using h12
  · by_cases h3 : T.vertexCrease v 3 ∈ T.boundary (.inr f)
    · simp [faceFlip_apply, h3, hb135.mp h3, h30]
    · simp [faceFlip_apply, h3, mt hb135.mpr h3, h30]

/-- Flipping a non-rectangular face produces a distinct MV assignment. -/
theorem faceFlip_inr_ne_self [DecidableEq E] (T : SquareTwistPattern E V F_rect F_nonrect)
    (σ : MVAssignment E) (f : F_nonrect) :
    faceFlip T.boundary (.inr f) σ ≠ σ := by
  obtain ⟨e, he⟩ := T.boundary_inr_nonempty f
  intro h
  have heq := congrFun h e
  simp only [faceFlip_apply, he, ↓reduceIte] at heq
  exact CreaseSign.flip_ne_self (σ e) heq

/-- Flipping a non-rectangular face `f` leaves every other non-rectangular face `f' ≠ f` fixed. -/
theorem faceFlip_inr_apply_other [DecidableEq E] (T : SquareTwistPattern E V F_rect F_nonrect)
    (σ : MVAssignment E) {f f' : F_nonrect} (hne : f ≠ f') {e : E}
    (he : e ∈ T.boundary (.inr f')) :
    faceFlip T.boundary (.inr f) σ e = σ e := by
  have hnot : e ∉ T.boundary (.inr f) := by
    rw [T.mem_boundary_inr]; rw [T.mem_boundary_inr] at he; exact he ▸ hne.symm
  simp [faceFlip_apply, hnot]

private lemma eq_baseConfig_iff_of_corner (T : SquareTwistPattern E V F_rect F_nonrect)
    {σ : MVAssignment E} (hσ : T.IsValid σ) {a b : E}
    (hrel : ∃ v : V,
      (a = T.vertexCrease v 1 ∧ b = T.vertexCrease v 2) ∨
      (a = T.vertexCrease v 2 ∧ b = T.vertexCrease v 1) ∨
      (a = T.vertexCrease v 3 ∧ b = T.vertexCrease v 0) ∨
      (a = T.vertexCrease v 0 ∧ b = T.vertexCrease v 3)) :
    (σ a == T.baseConfig a) = (σ b == T.baseConfig b) := by
  obtain ⟨v, hv⟩ := hrel
  obtain ⟨hσ12, hσ30⟩ := (T.isValid_iff_corners σ).mp hσ v
  obtain ⟨hb12, hb30⟩ := (T.isValid_iff_corners T.baseConfig).mp T.isValid_baseConfig v
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · cases h1 : σ (T.vertexCrease v 1) <;> cases h2 : σ (T.vertexCrease v 2) <;>
      cases h3 : T.baseConfig (T.vertexCrease v 1) <;>
      cases h4 : T.baseConfig (T.vertexCrease v 2) <;> simp_all
  · cases h1 : σ (T.vertexCrease v 2) <;> cases h2 : σ (T.vertexCrease v 1) <;>
      cases h3 : T.baseConfig (T.vertexCrease v 2) <;>
      cases h4 : T.baseConfig (T.vertexCrease v 1) <;> simp_all
  · rw [hσ30, hb30]
  · rw [hσ30, hb30]

/-- **Flippable-pair dichotomy** (`\label{sec:sqtwist}`): on each non-rectangular face `f`, any
valid `σ` either agrees with `T.baseConfig` or equals `(T.baseConfig ·).flip`. -/
theorem eq_or_eq_flip_on_nonrect (T : SquareTwistPattern E V F_rect F_nonrect)
    {σ : MVAssignment E} (hσ : T.IsValid σ) (f : F_nonrect) :
    (∀ e ∈ T.boundary (.inr f), σ e = T.baseConfig e) ∨
      (∀ e ∈ T.boundary (.inr f), σ e = (T.baseConfig e).flip) := by
  obtain ⟨e₀, he₀⟩ := T.boundary_inr_nonempty f
  have hconst : ∀ e ∈ T.boundary (.inr f),
      (σ e == T.baseConfig e) = (σ e₀ == T.baseConfig e₀) := by
    intro e he
    have hconn := T.face_corner_connected f e₀ he₀ e he
    clear he
    induction hconn with
    | refl => rfl
    | tail _ hstep ih => exact (T.eq_baseConfig_iff_of_corner hσ hstep).symm.trans ih
  by_cases h0 : σ e₀ = T.baseConfig e₀
  · exact Or.inl fun e he ↦ eq_of_beq (by simpa [h0] using hconst e he)
  · exact Or.inr fun e he ↦ CreaseSign.eq_flip_of_ne
      (ne_of_beq_false ((hconst e he).trans (beq_false_of_ne h0)))

/-- MV assignment determined by Boolean flip coordinates `u : F_nonrect → Bool`. -/
def configOfFun (T : SquareTwistPattern E V F_rect F_nonrect) (u : F_nonrect → Bool) :
    MVAssignment E :=
  fun e ↦ if u (T.nonrectOf e) then (T.baseConfig e).flip else T.baseConfig e

lemma configOfFun_def (T : SquareTwistPattern E V F_rect F_nonrect) (u : F_nonrect → Bool) :
    T.configOfFun u =
      fun e ↦ if u (T.nonrectOf e) then (T.baseConfig e).flip else T.baseConfig e := by rfl

@[simp, grind =]
lemma configOfFun_apply (T : SquareTwistPattern E V F_rect F_nonrect) (u : F_nonrect → Bool)
    (e : E) :
    T.configOfFun u e = if u (T.nonrectOf e) then (T.baseConfig e).flip else T.baseConfig e := by
  rfl

/-- Every Boolean face-state vector `u : F_nonrect → Bool` defines a valid MV assignment. -/
theorem isValid_configOfFun (T : SquareTwistPattern E V F_rect F_nonrect) (u : F_nonrect → Bool) :
    T.IsValid (T.configOfFun u) := by
  rw [T.isValid_iff_corners]; intro v
  obtain ⟨hb12, hb30⟩ := (T.isValid_iff_corners T.baseConfig).mp T.isValid_baseConfig v
  refine ⟨?_, by simp only [configOfFun_apply, T.nonrectOf_135 v, hb30]⟩
  simp only [configOfFun_apply, T.nonrectOf_45 v]
  cases u (T.nonrectOf (T.vertexCrease v 2))
  · simpa using hb12
  · simpa using CreaseSign.flip.injective.ne hb12

/-- Boolean flip coordinate of each non-rectangular face extracted from `σ`. -/
noncomputable def funOfConfig (T : SquareTwistPattern E V F_rect F_nonrect) (σ : MVAssignment E) :
    F_nonrect → Bool :=
  fun f ↦ !(σ (T.boundary_inr_nonempty f).choose == T.baseConfig (T.boundary_inr_nonempty f).choose)

/-- Bijection between `Subtype T.IsValid` and Boolean face-state vectors `F_nonrect → Bool`. -/
noncomputable def configEquivFun (T : SquareTwistPattern E V F_rect F_nonrect) :
    Subtype T.IsValid ≃ (F_nonrect → Bool) where
  toFun σ := T.funOfConfig σ.1
  invFun u := ⟨T.configOfFun u, T.isValid_configOfFun u⟩
  left_inv σ := by
    ext e
    let f := T.nonrectOf e
    have he_mem : e ∈ T.boundary (.inr f) := (T.mem_boundary_inr f e).mpr rfl
    let e₀ := (T.boundary_inr_nonempty f).choose
    have he₀_mem : e₀ ∈ T.boundary (.inr f) := (T.boundary_inr_nonempty f).choose_spec
    change (if !(σ.1 e₀ == T.baseConfig e₀) then (T.baseConfig e).flip else T.baseConfig e) = σ.1 e
    rcases T.eq_or_eq_flip_on_nonrect σ.2 f with hall | hall_flip
    · rw [hall e₀ he₀_mem, hall e he_mem]; simp
    · rw [hall_flip e₀ he₀_mem, hall_flip e he_mem]; cases T.baseConfig e₀ <;> simp
  right_inv u := by
    ext f
    let e₀ := (T.boundary_inr_nonempty f).choose
    have hnr : T.nonrectOf e₀ = f :=
      (T.mem_boundary_inr f e₀).mp (T.boundary_inr_nonempty f).choose_spec
    change (!(T.configOfFun u e₀ == T.baseConfig e₀)) = u f
    rw [configOfFun_apply, hnr]
    cases u f <;> cases T.baseConfig e₀ <;> rfl

@[simp]
lemma configEquivFun_symm_apply_coe (T : SquareTwistPattern E V F_rect F_nonrect)
    (u : F_nonrect → Bool) :
    (T.configEquivFun.symm u).1 = T.configOfFun u := by rfl

private lemma configOfFun_update_not [DecidableEq E] [DecidableEq F_nonrect]
    (T : SquareTwistPattern E V F_rect F_nonrect) (u : F_nonrect → Bool) (f : F_nonrect) :
    T.configOfFun (Function.update u f (!(u f))) =
      faceFlip T.boundary (.inr f) (T.configOfFun u) := by
  ext e; simp only [configOfFun_apply, faceFlip_apply, T.mem_boundary_inr]
  by_cases h : T.nonrectOf e = f
  · subst h; simp only [Function.update_self, ↓reduceIte]; cases u (T.nonrectOf e) <;> simp
  · simp [h]

/-- Coordinate equivalence between `Subtype T.IsValid` and `Fin (Fintype.card F_nonrect) → Bool`. -/
noncomputable def configEquivHypercube [Fintype F_nonrect]
    (T : SquareTwistPattern E V F_rect F_nonrect) :
    Subtype T.IsValid ≃ (Fin (Fintype.card F_nonrect) → Bool) :=
  T.configEquivFun.trans (Equiv.arrowCongr (Fintype.equivFin F_nonrect) (Equiv.refl Bool))

private lemma configEquivHypercube_symm_flipBoolAt [DecidableEq E] [Fintype F_nonrect]
    (T : SquareTwistPattern E V F_rect F_nonrect)
    (u : Fin (Fintype.card F_nonrect) → Bool) (i : Fin (Fintype.card F_nonrect)) :
    (T.configEquivHypercube.symm (flipBoolAt i u)).1 =
      faceFlip T.boundary (.inr ((Fintype.equivFin F_nonrect).symm i))
        (T.configEquivHypercube.symm u).1 := by
  classical
  let eF := Fintype.equivFin F_nonrect
  change T.configOfFun (fun f ↦ flipBoolAt i u (eF f)) =
    faceFlip T.boundary (.inr (eF.symm i)) (T.configOfFun (fun f ↦ u (eF f)))
  rw [← T.configOfFun_update_not (fun f ↦ u (eF f)) (eF.symm i)]
  congr 1; ext f
  by_cases hf : f = eF.symm i
  · subst hf; simp [flipBoolAt_apply]
  · simp [Function.update_of_ne hf, flipBoolAt_apply,
      show eF f ≠ i from fun h ↦ hf (eF.eq_symm_apply.mpr h)]

/-- **Proposition (`\label{sec:sqtwist}`)**: the origami flip graph of `T` is isomorphic to the
`d`-dimensional hypercube `SimpleGraph.hypercubeGraph (Fintype.card F_nonrect)`. -/
noncomputable def flipGraphIsoHypercube [DecidableEq E] [Fintype F_nonrect]
    (T : SquareTwistPattern E V F_rect F_nonrect) :
    origamiFlipGraph T.IsValid T.boundary ≃g
      SimpleGraph.hypercubeGraph (Fintype.card F_nonrect) where
  toEquiv := T.configEquivHypercube
  map_rel_iff' {σ τ} := by
    obtain ⟨u, rfl⟩ := T.configEquivHypercube.symm.surjective σ
    obtain ⟨v, rfl⟩ := T.configEquivHypercube.symm.surjective τ
    simp only [Equiv.apply_symm_apply, SimpleGraph.hypercubeGraph_adj_iff_exists_update_not,
      origamiFlipGraph_adj]
    let eF := Fintype.equivFin F_nonrect
    constructor
    · rintro ⟨i, rfl⟩
      rw [← flipBoolAt_def]
      have hflip := T.configEquivHypercube_symm_flipBoolAt u i
      refine ⟨fun h ↦ T.faceFlip_inr_ne_self _ (eF.symm i)
        (hflip.symm.trans (congrArg Subtype.val h).symm), .inr (eF.symm i), hflip.symm⟩
    · rintro ⟨_, g | f, hF₀⟩
      · exact False.elim (T.not_isFlippableFace_inl (T.configEquivHypercube.symm u).2 g
          ((isFlippableFace_iff T.IsValid T.boundary _ (.inl g)).mpr
            (hF₀ ▸ (T.configEquivHypercube.symm v).2)))
      · refine ⟨eF f, ?_⟩
        rw [← flipBoolAt_def]
        apply T.configEquivHypercube.symm.injective; ext1
        have hflip := T.configEquivHypercube_symm_flipBoolAt u (eF f)
        rw [(Fintype.equivFin F_nonrect).symm_apply_apply f] at hflip
        exact hF₀.symm.trans hflip.symm

/-- Nonempty graph-isomorphism form of the hypercube isomorphism (`\label{sec:sqtwist}`). -/
theorem nonempty_flipGraphIsoHypercube [DecidableEq E] [Fintype F_nonrect]
    (T : SquareTwistPattern E V F_rect F_nonrect) :
    Nonempty (origamiFlipGraph T.IsValid T.boundary ≃g
      SimpleGraph.hypercubeGraph (Fintype.card F_nonrect)) :=
  ⟨T.flipGraphIsoHypercube⟩

/-- **Markov chain equivalence conjugacy** (`\label{sec:sqtwist}`): `faceFlipMatrix` on `T` is
conjugate via `T.configEquivHypercube` to `coordFlipLazyMatrix n d`. -/
theorem coordFlipLazyMatrix_configEquivHypercube [DecidableEq E] [Fintype V]
    [Fintype F_rect] [Fintype F_nonrect] [Nonempty (F_rect ⊕ F_nonrect)]
    (T : SquareTwistPattern E V F_rect F_nonrect) (σ τ : Subtype T.IsValid) :
    coordFlipLazyMatrix (Fintype.card (F_rect ⊕ F_nonrect)) (Fintype.card F_nonrect)
      (T.configEquivHypercube σ) (T.configEquivHypercube τ) =
      faceFlipMatrix T.IsValid T.boundary σ τ := by
  classical
  obtain ⟨u, rfl⟩ := T.configEquivHypercube.symm.surjective σ
  obtain ⟨v, rfl⟩ := T.configEquivHypercube.symm.surjective τ
  simp only [Equiv.apply_symm_apply]
  let n := Fintype.card (F_rect ⊕ F_nonrect)
  let d := Fintype.card F_nonrect
  let eF := Fintype.equivFin F_nonrect
  let σu := T.configEquivHypercube.symm u
  let τv := T.configEquivHypercube.symm v
  have hn_eq : n = Fintype.card F_rect + d := Fintype.card_sum
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hstep_inl : ∀ g : F_rect, faceFlipStep T.IsValid T.boundary σu (.inl g) = σu := fun g ↦
    faceFlipStep_apply_of_neg T.IsValid T.boundary σu (.inl g) (T.not_isFlippableFace_inl σu.2 g)
  have hstep_inr : ∀ f : F_nonrect,
      faceFlipStep T.IsValid T.boundary σu (.inr f) =
        T.configEquivHypercube.symm (flipBoolAt (eF f) u) := fun f ↦ by
    rw [faceFlipStep_apply_of_pos T.IsValid T.boundary σu (.inr f)
      (T.isFlippableFace_inr σu.2 f)]
    have hflip := T.configEquivHypercube_symm_flipBoolAt u (eF f)
    rw [(Fintype.equivFin F_nonrect).symm_apply_apply f] at hflip
    ext1; exact hflip.symm
  have hsum :
      ((Finset.univ.filter fun F₀ : F_rect ⊕ F_nonrect ↦
          faceFlipStep T.IsValid T.boundary σu F₀ = τv).card : ℝ) =
        (if u = v then (Fintype.card F_rect : ℝ) else 0) +
          ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v).card : ℝ) := by
    simp only [← Finset.sum_boole, Fintype.sum_sum_type, hstep_inl, hstep_inr, σu, τv,
      T.configEquivHypercube.symm.injective.eq_iff]
    congr 1
    · by_cases huv : u = v <;> simp [huv]
    · exact eF.sum_comp fun i ↦ if flipBoolAt i u = v then (1 : ℝ) else 0
  rw [coordFlipLazyMatrix_apply, faceFlipMatrix_apply]
  change (if u = v then 1 - (d : ℝ) / (2 * (n : ℝ)) else 0) +
      1 / (2 * (n : ℝ)) * ((Finset.univ.filter fun i : Fin d ↦ flipBoolAt i u = v).card : ℝ) =
    1 / 2 * (if σu = τv then 1 else 0) +
      1 / (2 * (n : ℝ)) *
        ((Finset.univ.filter fun F₀ : F_rect ⊕ F_nonrect ↦
            faceFlipStep T.IsValid T.boundary σu F₀ = τv).card : ℝ)
  rw [hsum]
  simp only [show (σu = τv) ↔ (u = v) from T.configEquivHypercube.symm.injective.eq_iff]
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte]
    have hcast : (Fintype.card F_rect : ℝ) = (n : ℝ) - (d : ℝ) := by
      have : (n : ℝ) = (Fintype.card F_rect : ℝ) + (d : ℝ) := by exact_mod_cast hn_eq
      linarith
    rw [hcast]; field_simp [hn_ne]; ring
  · simp [huv]

end SquareTwistPattern

/-- **Square-twist mixing bound** (`\label{thm:mixing-square-twist}`): for a square twist
tessellation `T` with `n = Fintype.card (F_rect ⊕ F_nonrect) ≥ 2` faces, the `1 / 4`-mixing time
of the lazy face-flip Markov chain is at most `5 * n * Real.log n`. -/
theorem mixingTime_squareTwist_le {E V F_rect F_nonrect : Type*}
    [Fintype E] [DecidableEq E] [Fintype V] [Fintype F_rect] [Fintype F_nonrect]
    (T : SquareTwistPattern E V F_rect F_nonrect)
    (hn : 2 ≤ Fintype.card (F_rect ⊕ F_nonrect)) :
    ((faceFlipMatrix T.IsValid T.boundary).mixingTime
      (uniformDist (Subtype T.IsValid)) (1 / 4) : ℝ) ≤
      5 * (Fintype.card (F_rect ⊕ F_nonrect) : ℝ) *
        Real.log (Fintype.card (F_rect ⊕ F_nonrect)) := by
  classical
  have : Nonempty (F_rect ⊕ F_nonrect) := Fintype.card_pos_iff.mp (by omega)
  have hdn : Fintype.card F_nonrect ≤ Fintype.card (F_rect ⊕ F_nonrect) := by
    rw [Fintype.card_sum]; omega
  have hunif :
      uniformDist (Subtype T.IsValid) ∘ T.configEquivHypercube.symm =
        uniformDist (Fin (Fintype.card F_nonrect) → Bool) := by
    ext u; simp [Function.comp_apply, uniformDist_apply, Fintype.card_congr T.configEquivHypercube]
  have heq := Matrix.mixingTime_eq_of_equiv T.configEquivHypercube
    T.coordFlipLazyMatrix_configEquivHypercube (uniformDist (Subtype T.IsValid)) (1 / 4)
  rw [hunif] at heq; rw [← heq]
  exact mixingTime_coordFlipLazyMatrix_quarter_le hn hdn

/-! #### Concrete witness: the canonical `1 × 1` square twist (`unitSquareTwist`) -/

private def unitTwistVertexCrease (v : Fin 4) : Fin (2 * 2) → Fin 12
  | ⟨0, _⟩ => ⟨(v.1 + 3) % 4, by omega⟩
  | ⟨1, _⟩ => ⟨v.1, by omega⟩
  | ⟨2, _⟩ => ⟨4 + v.1, by omega⟩
  | ⟨3, _⟩ => ⟨8 + v.1, by omega⟩

private def unitTwistRectOf (e : Fin 12) : Fin 5 :=
  if e.1 < 4 then ⟨0, by omega⟩
  else if h2 : e.1 < 8 then ⟨e.1 - 3, by omega⟩
  else ⟨e.1 - 7, by omega⟩

private def unitTwistNonrectOf (e : Fin 12) : Fin 4 :=
  if h1 : e.1 < 4 then ⟨e.1, by omega⟩
  else if h2 : e.1 < 8 then ⟨e.1 - 4, by omega⟩
  else ⟨(e.1 - 8 + 3) % 4, by omega⟩

private def unitTwistBoundary : Fin 5 ⊕ Fin 4 → Finset (Fin 12)
  | .inl g => Finset.univ.filter fun e ↦ unitTwistRectOf e = g
  | .inr f => Finset.univ.filter fun e ↦ unitTwistNonrectOf e = f

private abbrev UnitCornerRel (a b : Fin 12) : Prop :=
  ∃ v : Fin 4,
    (a = unitTwistVertexCrease v 1 ∧ b = unitTwistVertexCrease v 2) ∨
    (a = unitTwistVertexCrease v 2 ∧ b = unitTwistVertexCrease v 1) ∨
    (a = unitTwistVertexCrease v 3 ∧ b = unitTwistVertexCrease v 0) ∨
    (a = unitTwistVertexCrease v 0 ∧ b = unitTwistVertexCrease v 3)

private lemma unitTwist_corner_connected (f : Fin 4) (e : Fin 12)
    (he : e ∈ unitTwistBoundary (.inr f)) (e' : Fin 12)
    (he' : e' ∈ unitTwistBoundary (.inr f)) :
    Relation.ReflTransGen UnitCornerRel e e' := by
  let c₀ : Fin 12 := ⟨f.1, by omega⟩
  have h1 : ∀ x ∈ unitTwistBoundary (.inr f), Relation.ReflTransGen UnitCornerRel x c₀ := by
    intro x hx; fin_cases f <;> fin_cases x
    all_goals first | exact absurd hx (by decide) | exact .refl |
      exact .single ⟨0, by decide⟩ | exact .single ⟨1, by decide⟩ |
      exact .single ⟨2, by decide⟩ | exact .single ⟨3, by decide⟩
  have h2 : ∀ x ∈ unitTwistBoundary (.inr f), Relation.ReflTransGen UnitCornerRel c₀ x := by
    intro x hx; fin_cases f <;> fin_cases x
    all_goals first | exact absurd hx (by decide) | exact .refl |
      exact .single ⟨0, by decide⟩ | exact .single ⟨1, by decide⟩ |
      exact .single ⟨2, by decide⟩ | exact .single ⟨3, by decide⟩
  exact (h1 e he).trans (h2 e' he')

/-- Canonical `1 × 1` square twist (`\label{fig:sqtwist}`): `4` vertices, `12` creases, `5`
rectangular faces, and `4` non-rectangular trapezoid faces. -/
def unitSquareTwist : SquareTwistPattern (Fin 12) (Fin 4) (Fin 5) (Fin 4) where
  vertexCrease := unitTwistVertexCrease
  vertexCrease_injective := by decide
  boundary := unitTwistBoundary
  rectOf := unitTwistRectOf
  nonrectOf := unitTwistNonrectOf
  mem_boundary_inl g e := by simp [unitTwistBoundary]
  mem_boundary_inr f e := by simp [unitTwistBoundary]
  boundary_inr_nonempty f := ⟨⟨f.1, by omega⟩, by fin_cases f <;> decide⟩
  nonrectOf_45 := by decide
  nonrectOf_135 := by decide
  rect_splits_45 := by decide
  face_corner_connected := unitTwist_corner_connected
  baseConfig e := if 4 ≤ e.1 ∧ e.1 < 8 then .valley else .mountain
  baseConfig_valid v := by rw [squareTwistAngles_def]; revert v; decide

/-- The canonical `1 × 1` square twist has `2 ^ 4 = 16` locally valid MV assignments. -/
theorem card_isValid_unitSquareTwist :
    Fintype.card (Subtype unitSquareTwist.IsValid) = 16 := by
  rw [Fintype.card_congr unitSquareTwist.configEquivHypercube, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  norm_num

/-! ### 3.2 Square grid (`S_{m,n}`, `\label{thm:mixing-square-grid}`) -/

/-- Boundary crease finset of cell `p = (r, c)` in the `m × n` square grid `S_{m,n}`. -/
def stampFaceBoundary (m n : ℕ) (p : Fin m × Fin n) : Finset (StampCrease m n) :=
  (if h : 0 < p.1.1 then {.horiz ⟨p.1.1 - 1, by omega⟩ p.2} else ∅) ∪
    (if h : p.1.1 + 1 < m then {.horiz ⟨p.1.1, by omega⟩ p.2} else ∅) ∪
    (if h : 0 < p.2.1 then {.vert p.1 ⟨p.2.1 - 1, by omega⟩} else ∅) ∪
    (if h : p.2.1 + 1 < n then {.vert p.1 ⟨p.2.1, by omega⟩} else ∅)

lemma stampFaceBoundary_def (m n : ℕ) :
    stampFaceBoundary m n = fun p : Fin m × Fin n ↦
      (if h : 0 < p.1.1 then {.horiz ⟨p.1.1 - 1, by omega⟩ p.2} else ∅) ∪
        (if h : p.1.1 + 1 < m then {.horiz ⟨p.1.1, by omega⟩ p.2} else ∅) ∪
        (if h : 0 < p.2.1 then {.vert p.1 ⟨p.2.1 - 1, by omega⟩} else ∅) ∪
        (if h : p.2.1 + 1 < n then {.vert p.1 ⟨p.2.1, by omega⟩} else ∅) := by rfl

lemma stampFaceBoundary_apply (m n : ℕ) (p : Fin m × Fin n) :
    stampFaceBoundary m n p =
      (if h : 0 < p.1.1 then {.horiz ⟨p.1.1 - 1, by omega⟩ p.2} else ∅) ∪
        (if h : p.1.1 + 1 < m then {.horiz ⟨p.1.1, by omega⟩ p.2} else ∅) ∪
        (if h : 0 < p.2.1 then {.vert p.1 ⟨p.2.1 - 1, by omega⟩} else ∅) ∪
        (if h : p.2.1 + 1 < n then {.vert p.1 ⟨p.2.1, by omega⟩} else ∅) := by rfl

private lemma mem_dite_singleton {α : Type*} (P : Prop) [Decidable P] (x : α) (f : P → α) :
    x ∈ (if h : P then ({f h} : Finset α) else ∅) ↔ ∃ h : P, x = f h := by
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma mem_stampFaceBoundary_horiz {m n : ℕ} (r : Fin (m - 1)) (c : Fin n) (p : Fin m × Fin n) :
    StampCrease.horiz r c ∈ stampFaceBoundary m n p ↔
      p = (⟨r.1, by omega⟩, c) ∨ p = (⟨r.1 + 1, by omega⟩, c) := by
  rcases p with ⟨⟨pr, hpr⟩, ⟨pc, hpc⟩⟩
  have hr := r.2
  simp only [stampFaceBoundary_apply, Finset.mem_union, mem_dite_singleton,
    StampCrease.horiz.injEq, reduceCtorEq, exists_false, or_false, Prod.mk.injEq, Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> [exact Or.inr ⟨by omega, by omega⟩;
      exact Or.inl ⟨by omega, by omega⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨by omega, rfl, rfl⟩
    · exact Or.inl ⟨by omega, by omega, rfl⟩

@[simp, grind =]
lemma mem_stampFaceBoundary_vert {m n : ℕ} (r : Fin m) (c : Fin (n - 1)) (p : Fin m × Fin n) :
    StampCrease.vert r c ∈ stampFaceBoundary m n p ↔
      p = (r, ⟨c.1, by omega⟩) ∨ p = (r, ⟨c.1 + 1, by omega⟩) := by
  rcases p with ⟨⟨pr, hpr⟩, ⟨pc, hpc⟩⟩
  have hc := c.2
  simp only [stampFaceBoundary_apply, Finset.mem_union, mem_dite_singleton,
    StampCrease.vert.injEq, reduceCtorEq, exists_false, false_or, Prod.mk.injEq, Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> [exact Or.inr ⟨by omega, by omega⟩;
      exact Or.inl ⟨by omega, by omega⟩]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inr ⟨by omega, rfl, rfl⟩
    · exact Or.inl ⟨by omega, rfl, by omega⟩

private lemma flip_ite_toInt (P : Prop) [Decidable P] (s : CreaseSign) :
    (if P then s.flip else s).toInt = (if P then (-1 : ℤ) else 1) * s.toInt := by
  split_ifs <;> simp

private lemma mul_four_unit {s₁ s₂ s₃ s₄ : ℤ} (x₁ x₂ x₃ x₄ : ℤ) (hs : s₁ * s₂ * s₃ * s₄ = 1) :
    (s₁ * x₁) * (s₂ * x₂) * (s₃ * x₃) * (s₄ * x₄) = x₁ * x₂ * x₃ * x₄ := by
  calc (s₁ * x₁) * (s₂ * x₂) * (s₃ * x₃) * (s₄ * x₄)
      = (s₁ * s₂ * s₃ * s₄) * (x₁ * x₂ * x₃ * x₄) := by ring
    _ = x₁ * x₂ * x₃ * x₄ := by rw [hs, one_mul]

/-- Flipping any single square face `p` preserves `IsLocallyMaekawaGrid`. -/
theorem isLocallyMaekawaGrid_faceFlip_iff {m n : ℕ} (f : MVAssignment (StampCrease m n))
    (p : Fin m × Fin n) :
    IsLocallyMaekawaGrid (faceFlip (stampFaceBoundary m n) p f) ↔ IsLocallyMaekawaGrid f := by
  simp only [isLocallyMaekawaGrid_iff,
    MVAssignment.satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four,
    stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three, faceFlip_apply,
    flip_ite_toInt, mem_stampFaceBoundary_horiz, mem_stampFaceBoundary_vert]
  refine forall_congr' fun r ↦ forall_congr' fun c ↦ ?_
  let p00 : Fin m × Fin n := (⟨r.1, by omega⟩, ⟨c.1, by omega⟩)
  let p10 : Fin m × Fin n := (⟨r.1 + 1, by omega⟩, ⟨c.1, by omega⟩)
  let p01 : Fin m × Fin n := (⟨r.1, by omega⟩, ⟨c.1 + 1, by omega⟩)
  let p11 : Fin m × Fin n := (⟨r.1 + 1, by omega⟩, ⟨c.1 + 1, by omega⟩)
  have hsign :
      (if p = p00 ∨ p = p10 then (-1 : ℤ) else 1) *
        (if p = p00 ∨ p = p01 then (-1 : ℤ) else 1) *
        (if p = p01 ∨ p = p11 then (-1 : ℤ) else 1) *
        (if p = p10 ∨ p = p11 then (-1 : ℤ) else 1) = 1 := by
    by_cases h1 : p = p00 <;> by_cases h2 : p = p10 <;>
      by_cases h3 : p = p01 <;> by_cases h4 : p = p11 <;>
      simp_all [p00, p10, p01, p11, Fin.ext_iff]
  change _ = (-1 : ℤ) ↔ _
  rw [mul_four_unit _ _ _ _ hsign]

/-- **Universal square-grid face flippability** (`\label{thm:mixing-square-grid}`): every square
face `p` of `S_{m,n}` is flippable from any locally flat-foldable configuration. -/
theorem isFlippableFace_stampGrid {m n : ℕ} {f : MVAssignment (StampCrease m n)}
    (hf : IsLocallyMaekawaGrid f) (p : Fin m × Fin n) :
    IsFlippableFace IsLocallyMaekawaGrid (stampFaceBoundary m n) f p :=
  (isLocallyMaekawaGrid_faceFlip_iff f p).mpr hf

/-- **Commutativity of square-grid face flips** (`\label{thm:mixing-square-grid}`). -/
theorem faceFlip_stampFaceBoundary_comm {m n : ℕ} (p q : Fin m × Fin n)
    (f : MVAssignment (StampCrease m n)) :
    faceFlip (stampFaceBoundary m n) p (faceFlip (stampFaceBoundary m n) q f) =
      faceFlip (stampFaceBoundary m n) q (faceFlip (stampFaceBoundary m n) p f) :=
  faceFlip_comm (stampFaceBoundary m n) p q f

/-- Multi-face flip on `StampCrease m n` flipping the subset of faces `{p | u p = true}`. -/
def stampMultiFlip {m n : ℕ} (u : Fin m × Fin n → Bool)
    (f : MVAssignment (StampCrease m n)) : MVAssignment (StampCrease m n) :=
  fun e ↦
    if (Finset.univ.filter fun p : Fin m × Fin n ↦
        u p = true ∧ e ∈ stampFaceBoundary m n p).card % 2 = 1
    then (f e).flip else f e

lemma stampMultiFlip_def {m n : ℕ} (u : Fin m × Fin n → Bool)
    (f : MVAssignment (StampCrease m n)) :
    stampMultiFlip u f = fun e ↦
      if (Finset.univ.filter fun p : Fin m × Fin n ↦
          u p = true ∧ e ∈ stampFaceBoundary m n p).card % 2 = 1
      then (f e).flip else f e := by rfl

private lemma filter_two_mod_two_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) (u : α → Bool) :
    ((Finset.univ.filter fun p : α ↦ u p = true ∧ (p = a ∨ p = b)).card % 2 = 1) ↔
      bne (u a) (u b) = true := by
  have hcard : (Finset.univ.filter fun p : α ↦ u p = true ∧ (p = a ∨ p = b)).card =
      (if u a = true then 1 else 0) + (if u b = true then 1 else 0) := by
    rw [show (Finset.univ.filter fun p : α ↦ u p = true ∧ (p = a ∨ p = b)) =
        ({a, b} : Finset α).filter (fun p ↦ u p = true) by ext p; simp [and_comm],
      Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_pair hab]
  rw [hcard]; cases u a <;> cases u b <;> decide

@[simp, grind =]
lemma stampMultiFlip_horiz {m n : ℕ} (u : Fin m × Fin n → Bool)
    (f : MVAssignment (StampCrease m n)) (r : Fin (m - 1)) (c : Fin n) :
    stampMultiFlip u f (.horiz r c) =
      if bne (u (⟨r.1, by omega⟩, c)) (u (⟨r.1 + 1, by omega⟩, c)) then
        (f (.horiz r c)).flip else f (.horiz r c) := by
  rw [stampMultiFlip_def]; simp only [mem_stampFaceBoundary_horiz]
  exact if_congr (filter_two_mod_two_eq_one (by simp [Fin.ext_iff]) u) rfl rfl

@[simp, grind =]
lemma stampMultiFlip_vert {m n : ℕ} (u : Fin m × Fin n → Bool)
    (f : MVAssignment (StampCrease m n)) (r : Fin m) (c : Fin (n - 1)) :
    stampMultiFlip u f (.vert r c) =
      if bne (u (r, ⟨c.1, by omega⟩)) (u (r, ⟨c.1 + 1, by omega⟩)) then
        (f (.vert r c)).flip else f (.vert r c) := by
  rw [stampMultiFlip_def]; simp only [mem_stampFaceBoundary_vert]
  exact if_congr (filter_two_mod_two_eq_one (by simp [Fin.ext_iff]) u) rfl rfl

@[simp]
lemma stampMultiFlip_false {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    stampMultiFlip (fun _ ↦ false) f = f := by ext e; cases e <;> simp

@[simp]
lemma stampMultiFlip_true {m n : ℕ} (f : MVAssignment (StampCrease m n)) :
    stampMultiFlip (fun _ ↦ true) f = f := by ext e; cases e <;> simp

@[simp]
lemma stampMultiFlip_not {m n : ℕ} (u : Fin m × Fin n → Bool)
    (f : MVAssignment (StampCrease m n)) :
    stampMultiFlip (fun p ↦ !(u p)) f = stampMultiFlip u f := by
  ext e; cases e with
  | horiz r c =>
    simp only [stampMultiFlip_horiz]
    cases u (⟨r.1, by omega⟩, c) <;> cases u (⟨r.1 + 1, by omega⟩, c) <;> rfl
  | vert r c =>
    simp only [stampMultiFlip_vert]
    cases u (r, ⟨c.1, by omega⟩) <;> cases u (r, ⟨c.1 + 1, by omega⟩) <;> rfl

private lemma flip_ite_bne_update {α : Type*} [DecidableEq α] (u : α → Bool) (p a b : α)
    (hab : a ≠ b) (s : CreaseSign) :
    (if bne (Function.update u p (!(u p)) a) (Function.update u p (!(u p)) b) then s.flip else s) =
      if p = a ∨ p = b then (if bne (u a) (u b) then s.flip else s).flip
      else if bne (u a) (u b) then s.flip else s := by
  by_cases hpa : p = a
  · subst hpa
    simp only [Function.update_self, Function.update_of_ne hab.symm, true_or, ↓reduceIte]
    cases u p <;> cases u b <;> cases s <;> rfl
  · by_cases hpb : p = b
    · subst hpb
      simp only [Function.update_self, Function.update_of_ne hab, or_true, ↓reduceIte]
      cases u a <;> cases u p <;> cases s <;> rfl
    · simp [Function.update_of_ne (Ne.symm hpa), Function.update_of_ne (Ne.symm hpb), hpa, hpb]

/-- Toggling `u` at `p` applies `faceFlip (stampFaceBoundary m n) p`. -/
theorem stampMultiFlip_update_not {m n : ℕ} (u : Fin m × Fin n → Bool) (p : Fin m × Fin n)
    (f : MVAssignment (StampCrease m n)) :
    stampMultiFlip (Function.update u p (!(u p))) f =
      faceFlip (stampFaceBoundary m n) p (stampMultiFlip u f) := by
  ext e; cases e with
  | horiz r c =>
    simp only [stampMultiFlip_horiz, faceFlip_apply, mem_stampFaceBoundary_horiz]
    exact flip_ite_bne_update u p (⟨r.1, by omega⟩, c) (⟨r.1 + 1, by omega⟩, c)
      (by simp [Fin.ext_iff]) (f (.horiz r c))
  | vert r c =>
    simp only [stampMultiFlip_vert, faceFlip_apply, mem_stampFaceBoundary_vert]
    exact flip_ite_bne_update u p (r, ⟨c.1, by omega⟩) (r, ⟨c.1 + 1, by omega⟩)
      (by simp [Fin.ext_iff]) (f (.vert r c))

/-- Symmetric-difference composition law for `stampMultiFlip`. -/
theorem stampMultiFlip_bne {m n : ℕ} (u v : Fin m × Fin n → Bool)
    (f : MVAssignment (StampCrease m n)) :
    stampMultiFlip (fun p ↦ bne (u p) (v p)) f = stampMultiFlip u (stampMultiFlip v f) := by
  ext e; cases e with
  | horiz r c =>
    simp only [stampMultiFlip_horiz]
    cases u (⟨r.1, by omega⟩, c) <;> cases u (⟨r.1 + 1, by omega⟩, c) <;>
      cases v (⟨r.1, by omega⟩, c) <;> cases v (⟨r.1 + 1, by omega⟩, c) <;> simp
  | vert r c =>
    simp only [stampMultiFlip_vert]
    cases u (r, ⟨c.1, by omega⟩) <;> cases u (r, ⟨c.1 + 1, by omega⟩) <;>
      cases v (r, ⟨c.1, by omega⟩) <;> cases v (r, ⟨c.1 + 1, by omega⟩) <;> simp

/-- `stampMultiFlip u` preserves `IsLocallyMaekawaGrid`. -/
theorem isLocallyMaekawaGrid_stampMultiFlip_iff {m n : ℕ} (u : Fin m × Fin n → Bool)
    (f : MVAssignment (StampCrease m n)) :
    IsLocallyMaekawaGrid (stampMultiFlip u f) ↔ IsLocallyMaekawaGrid f := by
  suffices ∀ k : ℕ, ∀ v : Fin m × Fin n → Bool,
      (Finset.univ.filter fun p ↦ v p = true).card = k →
        (IsLocallyMaekawaGrid (stampMultiFlip v f) ↔ IsLocallyMaekawaGrid f) from
    this _ u rfl
  intro k; induction k with
  | zero =>
    intro v hk
    have hv : v = fun _ ↦ false := funext fun p ↦ by
      have hnot : p ∉ Finset.univ.filter (fun q ↦ v q = true) := by
        rw [Finset.card_eq_zero.mp hk]; exact Finset.notMem_empty p
      cases hvp : v p
      · rfl
      · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hvp⟩))
    rw [hv, stampMultiFlip_false]
  | succ k ih =>
    intro v hk
    obtain ⟨p, hp⟩ :=
      Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun p ↦ v p = true).card)
    have hvp : v p = true := (Finset.mem_filter.mp hp).2
    let v' := Function.update v p false
    have hv_eq : v = Function.update v' p (!(v' p)) := funext fun q ↦ by
      by_cases hqp : q = p
      · subst hqp; simp [v', hvp]
      · simp [v', hqp]
    have hk' : (Finset.univ.filter fun q ↦ v' q = true).card = k := by
      have hset : (Finset.univ.filter fun q ↦ v' q = true) =
          (Finset.univ.filter fun q ↦ v q = true).erase p := by
        ext q; by_cases hqp : q = p
        · subst hqp; simp [v']
        · simp [v', hqp]
      rw [hset, Finset.card_erase_of_mem hp, hk]; rfl
    rw [hv_eq, stampMultiFlip_update_not, isLocallyMaekawaGrid_faceFlip_iff, ih v' hk']

private lemma bne_eq_of_flip_ite {s : CreaseSign} {b₁ b₂ : Bool}
    (h : (if b₁ then s.flip else s) = if b₂ then s.flip else s) : b₁ = b₂ := by
  cases s <;> cases b₁ <;> cases b₂ <;> simp_all

private lemma bne_swap_eq {a b c e : Bool} (h : bne a b = bne c e) : bne a c = bne b e := by
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all

private lemma eq_of_bne_eq_false {a b : Bool} (h : bne a b = false) : b = a := by
  cases a <;> cases b <;> simp_all

private lemma eq_not_of_bne_eq_true {a b : Bool} (h : bne a b = true) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Two face indicators `u, v` (`1 ≤ m`, `1 ≤ n`) give the same multi-face flip iff `v = u` or
`v = fun p ↦ !(u p)`. -/
theorem stampMultiFlip_eq_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : MVAssignment (StampCrease m n)) (u v : Fin m × Fin n → Bool) :
    stampMultiFlip u f = stampMultiFlip v f ↔ v = u ∨ v = fun p ↦ !(u p) := by
  constructor
  · intro heq
    let d : Fin m × Fin n → Bool := fun p ↦ bne (u p) (v p)
    have hhoriz : ∀ (r : Fin (m - 1)) (c : Fin n),
        d (⟨r.1, by omega⟩, c) = d (⟨r.1 + 1, by omega⟩, c) := fun r c ↦ by
      have h := congrFun heq (.horiz r c)
      rw [stampMultiFlip_horiz, stampMultiFlip_horiz] at h
      exact bne_swap_eq (bne_eq_of_flip_ite h)
    have hvert : ∀ (r : Fin m) (c : Fin (n - 1)),
        d (r, ⟨c.1, by omega⟩) = d (r, ⟨c.1 + 1, by omega⟩) := fun r c ↦ by
      have h := congrFun heq (.vert r c)
      rw [stampMultiFlip_vert, stampMultiFlip_vert] at h
      exact bne_swap_eq (bne_eq_of_flip_ite h)
    have hadj_const : ∀ {p q : Fin m × Fin n}, (rectGridGraph m n).Adj p q → d p = d q := by
      intro p q hadj; rw [rectGridGraph_adj_iff_step] at hadj
      rcases hadj with hup | hdown | hleft | hright
      · obtain ⟨hr, hc⟩ := isUpStep_iff.mp hup
        have hp : d p = d (⟨q.1.1 + 1, by omega⟩, p.2) := congrArg d (by ext <;> simp [hr])
        have hq : d q = d (⟨q.1.1, by omega⟩, p.2) := congrArg d (by ext <;> simp [hc])
        rw [hp, hq]; exact (hhoriz ⟨q.1.1, by omega⟩ p.2).symm
      · obtain ⟨hr, hc⟩ := isDownStep_iff.mp hdown
        have hp : d p = d (⟨p.1.1, by omega⟩, p.2) := congrArg d (by ext <;> simp)
        have hq : d q = d (⟨p.1.1 + 1, by omega⟩, p.2) :=
          congrArg d (by ext <;> simp [hr, hc.symm])
        rw [hp, hq]; exact hhoriz ⟨p.1.1, by omega⟩ p.2
      · obtain ⟨hr, hc⟩ := isLeftStep_iff.mp hleft
        have hp : d p = d (p.1, ⟨q.2.1 + 1, by omega⟩) := congrArg d (by ext <;> simp [hc])
        have hq : d q = d (p.1, ⟨q.2.1, by omega⟩) := congrArg d (by ext <;> simp [hr])
        rw [hp, hq]; exact (hvert p.1 ⟨q.2.1, by omega⟩).symm
      · obtain ⟨hr, hc⟩ := isRightStep_iff.mp hright
        have hp : d p = d (p.1, ⟨p.2.1, by omega⟩) := congrArg d (by ext <;> simp)
        have hq : d q = d (p.1, ⟨p.2.1 + 1, by omega⟩) :=
          congrArg d (by ext <;> simp [hr.symm, hc])
        rw [hp, hq]; exact hvert p.1 ⟨p.2.1, by omega⟩
    have hwalk_const : ∀ {p q : Fin m × Fin n}, (rectGridGraph m n).Walk p q → d p = d q := by
      intro p q w; induction w with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_const hadj).trans ih
    let p₀ : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
    have hd_all : ∀ p : Fin m × Fin n, d p = d p₀ := fun p ↦
      hwalk_const (reachable_rectGridGraph p p₀).some
    cases hd0 : d p₀
    · exact Or.inl (funext fun p ↦ eq_of_bne_eq_false ((hd_all p).trans hd0))
    · exact Or.inr (funext fun p ↦ eq_not_of_bne_eq_true ((hd_all p).trans hd0))
  · rintro (rfl | rfl); exacts [rfl, (stampMultiFlip_not u f).symm]

/-- Canonical accordion locally flat-foldable MV assignment on `StampCrease m n`. -/
def baseStampMV (m n : ℕ) : MVAssignment (StampCrease m n)
  | .horiz _ _ => .mountain
  | .vert r _ => if r.1 % 2 = 0 then .mountain else .valley

@[simp, grind =] lemma baseStampMV_horiz {m n : ℕ} (r : Fin (m - 1)) (c : Fin n) :
    baseStampMV m n (.horiz r c) = .mountain := by rfl
@[simp, grind =] lemma baseStampMV_vert {m n : ℕ} (r : Fin m) (c : Fin (n - 1)) :
    baseStampMV m n (.vert r c) = if r.1 % 2 = 0 then .mountain else .valley := by rfl

/-- Local flat-foldability of the reference grid assignment `baseStampMV m n`. -/
theorem isLocallyMaekawaGrid_baseStampMV (m n : ℕ) : IsLocallyMaekawaGrid (baseStampMV m n) := by
  rw [isLocallyMaekawaGrid_iff]; intro r c
  rw [MVAssignment.satisfiesMaekawa_fin_four_iff_prod_toInt_eq_neg_one, Fin.prod_univ_four,
    stampVertexMV_zero, stampVertexMV_one, stampVertexMV_two, stampVertexMV_three,
    baseStampMV_horiz, baseStampMV_horiz, baseStampMV_vert, baseStampMV_vert]
  by_cases hr : r.1 % 2 = 0
  · simp [hr, show (r.1 + 1) % 2 ≠ 0 by omega]
  · simp [hr, show (r.1 + 1) % 2 = 0 by omega]

/-- Canonical 2-to-1 covering map `Φ : (Fin m × Fin n → Bool) → Subtype IsLocallyMaekawaGrid`. -/
def stampPhi (m n : ℕ) (u : Fin m × Fin n → Bool) :
    Subtype (IsLocallyMaekawaGrid (m := m) (n := n)) :=
  ⟨stampMultiFlip u (baseStampMV m n),
    (isLocallyMaekawaGrid_stampMultiFlip_iff u (baseStampMV m n)).mpr
      (isLocallyMaekawaGrid_baseStampMV m n)⟩

lemma stampPhi_def (m n : ℕ) :
    stampPhi m n = fun u ↦ ⟨stampMultiFlip u (baseStampMV m n),
      (isLocallyMaekawaGrid_stampMultiFlip_iff u (baseStampMV m n)).mpr
        (isLocallyMaekawaGrid_baseStampMV m n)⟩ := by rfl

@[simp, grind =] lemma stampPhi_coe (m n : ℕ) (u : Fin m × Fin n → Bool) :
    (stampPhi m n u).1 = stampMultiFlip u (baseStampMV m n) := by rfl

/-- Antipodal fiber characterization of `stampPhi m n` (`1 ≤ m`, `1 ≤ n`). -/
theorem stampPhi_eq_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (u v : Fin m × Fin n → Bool) :
    stampPhi m n u = stampPhi m n v ↔ v = u ∨ v = fun p ↦ !(u p) := by
  rw [Subtype.ext_iff, stampPhi_coe, stampPhi_coe]
  exact stampMultiFlip_eq_iff hm hn (baseStampMV m n) u v

private lemma card_fiber_stampPhi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u : Fin m × Fin n → Bool) :
    (Finset.univ.filter fun v : Fin m × Fin n → Bool ↦ stampPhi m n v = stampPhi m n u).card =
      2 := by
  rw [show (Finset.univ.filter fun v : Fin m × Fin n → Bool ↦ stampPhi m n v = stampPhi m n u) =
      {u, fun p ↦ !(u p)} by ext v; simp [eq_comm, stampPhi_eq_iff hm hn u v],
    Finset.card_pair]
  exact fun h ↦ Bool.not_ne_self _ (congrFun h (⟨0, hm⟩, ⟨0, hn⟩)).symm

/-- **Surjectivity of `stampPhi m n`** (`\label{thm:mixing-square-grid}`). -/
theorem surjective_stampPhi {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Surjective (stampPhi m n) := by
  let img := Finset.univ.image (stampPhi m n)
  have hsum : ∑ τ ∈ img,
      (Finset.univ.filter fun v : Fin m × Fin n → Bool ↦ stampPhi m n v = τ).card =
      Fintype.card (Fin m × Fin n → Bool) := by
    rw [← Finset.card_univ]
    exact (Finset.card_eq_sum_card_image (stampPhi m n) Finset.univ).symm
  have hfib_two : ∀ τ ∈ img,
      (Finset.univ.filter fun v : Fin m × Fin n → Bool ↦ stampPhi m n v = τ).card = 2 := by
    intro τ hτ; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hτ; exact card_fiber_stampPhi hm hn u
  rw [Finset.sum_congr rfl hfib_two, Finset.sum_const, smul_eq_mul, mul_comm, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  have hpow : 2 ^ (m * n) = 2 * 2 ^ (m * n - 1) := by
    have : 1 ≤ m * n := Nat.mul_pos hm hn
    conv_lhs => rw [show m * n = 1 + (m * n - 1) by omega, pow_add, pow_one]
  have himg_card : img.card = Fintype.card (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) := by
    rw [Fintype.card_subtype, card_isLocallyMaekawaGrid hm hn]; omega
  intro τ
  have hmem : τ ∈ img := by rw [Finset.eq_univ_of_card img himg_card]; exact Finset.mem_univ τ
  obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
  exact ⟨u, hu⟩

/-- **Existence and antipodal uniqueness of square-grid multi-face flips**
(`\label{thm:mixing-square-grid}`): between any two locally valid configurations `σ, τ` on
`S_{m,n}` (`1 ≤ m`, `1 ≤ n`), there exists a face indicator `u` transforming `σ` into `τ`, unique
up to complementation. -/
theorem exists_stampMultiFlip_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (σ τ : Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) :
    ∃ u : Fin m × Fin n → Bool,
      stampMultiFlip u σ.1 = τ.1 ∧
        ∀ v : Fin m × Fin n → Bool,
          stampMultiFlip v σ.1 = τ.1 ↔ v = u ∨ v = fun p ↦ !(u p) := by
  obtain ⟨uσ, rfl⟩ := surjective_stampPhi hm hn σ
  obtain ⟨uτ, rfl⟩ := surjective_stampPhi hm hn τ
  have hkey : stampMultiFlip (fun p ↦ bne (uτ p) (uσ p)) (stampMultiFlip uσ (baseStampMV m n)) =
      stampMultiFlip uτ (baseStampMV m n) := by
    rw [← stampMultiFlip_bne]; congr 1; ext p; cases uτ p <;> cases uσ p <;> rfl
  refine ⟨fun p ↦ bne (uτ p) (uσ p), hkey, fun v ↦ ?_⟩
  simp only [stampPhi_coe, ← hkey]
  rw [eq_comm, stampMultiFlip_eq_iff hm hn]

/-! #### Cayley graph isomorphism for the square grid -/

/-- All-ones span `⟨(1, …, 1)⟩ ≤ (Fin m × Fin n → ZMod 2)`. -/
def stampAllOnesSubmodule (m n : ℕ) : Submodule (ZMod 2) (Fin m × Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}

lemma stampAllOnesSubmodule_def (m n : ℕ) :
    stampAllOnesSubmodule m n = Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)} := by rfl

/-- Standard basis generating set of `(Fin m × Fin n → ZMod 2) ⧸ stampAllOnesSubmodule m n`. -/
def stampCayleyGenerators (m n : ℕ) :
    Set ((Fin m × Fin n → ZMod 2) ⧸ stampAllOnesSubmodule m n) :=
  Set.range fun p : Fin m × Fin n ↦ Submodule.Quotient.mk (Pi.single p (1 : ZMod 2))

lemma stampCayleyGenerators_def (m n : ℕ) :
    stampCayleyGenerators m n =
      Set.range fun p : Fin m × Fin n ↦ Submodule.Quotient.mk (Pi.single p (1 : ZMod 2)) := by rfl

private lemma zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
private lemma zmod2_eq_of_decide : ∀ a b : ZMod 2, decide (a = 1) = decide (b = 1) → a = b := by
  decide
private lemma zmod2_decide_add_one : ∀ a : ZMod 2, decide (a + 1 = 1) = !decide (a = 1) := by
  decide
private lemma zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide
private lemma zmod2_sub_eq_add : ∀ a b : ZMod 2, a - b = a + b := by decide
private lemma zmod2_add_add_one : ∀ a : ZMod 2, a + (a + 1) = 1 := by decide
private lemma zmod2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
private lemma zmod2_eq_add_one_of_add_eq_one : ∀ a b : ZMod 2, a + b = 1 → b = a + 1 := by decide
private lemma decide_ite_zmod2 : ∀ x : Bool, decide ((if x then (1 : ZMod 2) else 0) = 1) = x := by
  decide

private lemma mem_stampAllOnesSubmodule_iff {m n : ℕ} (x : Fin m × Fin n → ZMod 2) :
    x ∈ stampAllOnesSubmodule m n ↔ x = 0 ∨ x = fun _ ↦ (1 : ZMod 2) := by
  rw [stampAllOnesSubmodule_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, by simp [h0]⟩) fun h1 ↦ ⟨1, by simp [h1]⟩⟩
  subst hc; rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

private def zmodVecToBool {m n : ℕ} (u : Fin m × Fin n → ZMod 2) : Fin m × Fin n → Bool :=
  fun p ↦ decide (u p = 1)

private def boolToZModVec {m n : ℕ} (b : Fin m × Fin n → Bool) : Fin m × Fin n → ZMod 2 :=
  fun p ↦ if b p then 1 else 0

private lemma zmodVecToBool_boolToZModVec {m n : ℕ} (b : Fin m × Fin n → Bool) :
    zmodVecToBool (boolToZModVec b) = b := by
  ext p; exact decide_ite_zmod2 (b p)

private lemma zmodVecToBool_eq_iff {m n : ℕ} (u v : Fin m × Fin n → ZMod 2) :
    zmodVecToBool u = zmodVecToBool v ↔ u = v :=
  ⟨fun h ↦ funext fun p ↦ zmod2_eq_of_decide (u p) (v p) (congrFun h p), fun h ↦ h ▸ rfl⟩

private lemma zmodVecToBool_add_allOnes {m n : ℕ} (u : Fin m × Fin n → ZMod 2) :
    zmodVecToBool (u + fun _ ↦ (1 : ZMod 2)) = fun p ↦ !(zmodVecToBool u p) := by
  ext p; exact zmod2_decide_add_one (u p)

private lemma zmodVec_add_self {m n : ℕ} (u : Fin m × Fin n → ZMod 2) : u + u = 0 := by
  ext p; exact zmod2_add_self (u p)

private lemma zmodVec_sub_eq_add {m n : ℕ} (u v : Fin m × Fin n → ZMod 2) : u - v = u + v := by
  ext p; exact zmod2_sub_eq_add (u p) (v p)

private lemma zmodVecToBool_add_single {m n : ℕ} (u : Fin m × Fin n → ZMod 2)
    (p : Fin m × Fin n) :
    zmodVecToBool (u + Pi.single p (1 : ZMod 2)) =
      Function.update (zmodVecToBool u) p (!(zmodVecToBool u p)) := by
  ext q
  by_cases hqp : q = p
  · subst hqp
    simp only [zmodVecToBool, Pi.add_apply, Pi.single_eq_same, Function.update_self]
    exact zmod2_decide_add_one (u q)
  · simp [zmodVecToBool, Pi.add_apply, Pi.single_eq_of_ne hqp, Function.update_of_ne hqp]

private lemma stampPhi_zmodVec_eq_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u v : Fin m × Fin n → ZMod 2) :
    stampPhi m n (zmodVecToBool u) = stampPhi m n (zmodVecToBool v) ↔
      (Submodule.Quotient.mk u : (Fin m × Fin n → ZMod 2) ⧸ stampAllOnesSubmodule m n) =
        Submodule.Quotient.mk v := by
  rw [stampPhi_eq_iff hm hn, Submodule.Quotient.eq, mem_stampAllOnesSubmodule_iff,
    zmodVec_sub_eq_add, ← zmodVecToBool_add_allOnes, zmodVecToBool_eq_iff, zmodVecToBool_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl (zmodVec_add_self v)
    · exact Or.inr (funext fun p ↦ zmod2_add_add_one (u p))
  · rintro (h0 | h1)
    · exact Or.inl (funext fun p ↦ zmod2_eq_of_add_eq_zero (u p) (v p) (congrFun h0 p))
    · exact Or.inr (funext fun p ↦ zmod2_eq_add_one_of_add_eq_one (u p) (v p) (congrFun h1 p))

private noncomputable def stampQuotEquiv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((Fin m × Fin n → ZMod 2) ⧸ stampAllOnesSubmodule m n) ≃
      Subtype (IsLocallyMaekawaGrid (m := m) (n := n)) := by
  refine Equiv.ofBijective
    (Quotient.lift (fun u : Fin m × Fin n → ZMod 2 ↦ stampPhi m n (zmodVecToBool u))
      fun u v huv ↦ (stampPhi_zmodVec_eq_iff hm hn u v).mpr (Quotient.sound huv))
    ⟨fun x y hxy ↦ ?_, fun τ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (stampPhi_zmodVec_eq_iff hm hn u v).mp hxy
  · obtain ⟨b, rfl⟩ := surjective_stampPhi hm hn τ
    refine ⟨Submodule.Quotient.mk (boolToZModVec b), ?_⟩
    change stampPhi m n (zmodVecToBool (boolToZModVec b)) = stampPhi m n b
    rw [zmodVecToBool_boolToZModVec]

private lemma stampQuotEquiv_mk {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u : Fin m × Fin n → ZMod 2) :
    stampQuotEquiv hm hn (Submodule.Quotient.mk u) = stampPhi m n (zmodVecToBool u) := by rfl

/-- **Quotient Cayley graph isomorphism for the square grid** (`\label{thm:mixing-square-grid}`):
for `1 ≤ m` and `1 ≤ n`, the origami flip graph of `S_{m,n}` is isomorphic to the Cayley graph of
`(Fin m × Fin n → ZMod 2) ⧸ ⟨(1, …, 1)⟩` generated by the standard basis vectors. -/
noncomputable def stampFlipGraphIsoCayley {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    origamiFlipGraph (IsLocallyMaekawaGrid (m := m) (n := n)) (stampFaceBoundary m n) ≃g
      SimpleGraph.addCayley (stampCayleyGenerators m n) where
  toEquiv := (stampQuotEquiv hm hn).symm
  map_rel_iff' {σ τ} := by
    obtain ⟨x, rfl⟩ := (stampQuotEquiv hm hn).surjective σ
    obtain ⟨y, rfl⟩ := (stampQuotEquiv hm hn).surjective τ
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp only [Equiv.symm_apply_apply, SimpleGraph.addCayley_adj' (stampCayleyGenerators m n),
      origamiFlipGraph_adj, (stampQuotEquiv hm hn).injective.ne_iff]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨g, ⟨p, rfl⟩, h1 | h2⟩
      · refine ⟨p, ?_⟩
        rw [← Submodule.Quotient.mk_add] at h1
        simpa only [stampQuotEquiv_mk, Subtype.ext_iff, stampPhi_coe, zmodVecToBool_add_single,
          stampMultiFlip_update_not] using congrArg (stampQuotEquiv hm hn) h1
      · refine ⟨p, ?_⟩
        have h1 : (Submodule.Quotient.mk (u + Pi.single p 1) :
            (Fin m × Fin n → ZMod 2) ⧸ stampAllOnesSubmodule m n) = Submodule.Quotient.mk v := by
          rw [Submodule.Quotient.mk_add, h2, add_assoc, ← Submodule.Quotient.mk_add,
            zmodVec_add_self, Submodule.Quotient.mk_zero, add_zero]
        simpa only [stampQuotEquiv_mk, Subtype.ext_iff, stampPhi_coe, zmodVecToBool_add_single,
          stampMultiFlip_update_not] using congrArg (stampQuotEquiv hm hn) h1
    · rintro ⟨p, hp⟩
      simp only [stampQuotEquiv_mk, stampPhi_coe] at hp
      refine ⟨Submodule.Quotient.mk (Pi.single p 1), ⟨p, rfl⟩, Or.inl ?_⟩
      rw [← Submodule.Quotient.mk_add]
      apply (stampQuotEquiv hm hn).injective; ext1
      simp only [stampQuotEquiv_mk, stampPhi_coe, zmodVecToBool_add_single,
        stampMultiFlip_update_not, hp]

/-- Nonempty graph-isomorphism form of `stampFlipGraphIsoCayley`. -/
theorem nonempty_stampFlipGraphIsoCayley {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nonempty (origamiFlipGraph (IsLocallyMaekawaGrid (m := m) (n := n)) (stampFaceBoundary m n) ≃g
      SimpleGraph.addCayley (stampCayleyGenerators m n)) :=
  ⟨stampFlipGraphIsoCayley hm hn⟩

/-! #### Strong Markov lumping and mixing bound (`\label{thm:mixing-square-grid}`) -/

/-- Flattened 2-to-1 covering map `(Fin (m * n) → Bool) → Subtype IsLocallyMaekawaGrid`. -/
def stampLumpingMap (m n : ℕ) (w : Fin (m * n) → Bool) :
    Subtype (IsLocallyMaekawaGrid (m := m) (n := n)) :=
  stampPhi m n (fun p ↦ w (finProdFinEquiv p))

lemma stampLumpingMap_def (m n : ℕ) :
    stampLumpingMap m n = fun w ↦ stampPhi m n (fun p ↦ w (finProdFinEquiv p)) := by rfl

@[simp, grind =]
lemma stampLumpingMap_apply (m n : ℕ) (w : Fin (m * n) → Bool) :
    stampLumpingMap m n w = stampPhi m n (fun p ↦ w (finProdFinEquiv p)) := by rfl

/-- Surjectivity of `stampLumpingMap m n` for `1 ≤ m` and `1 ≤ n`. -/
theorem surjective_stampLumpingMap {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Surjective (stampLumpingMap m n) := by
  intro τ; obtain ⟨u, rfl⟩ := surjective_stampPhi hm hn τ
  exact ⟨fun i ↦ u (finProdFinEquiv.symm i), by simp only [stampLumpingMap_apply,
    Equiv.symm_apply_apply]⟩

private lemma stampLumpingMap_flipBoolAt {m n : ℕ} (w : Fin (m * n) → Bool)
    (p : Fin m × Fin n) :
    stampLumpingMap m n (flipBoolAt (finProdFinEquiv p) w) =
      faceFlipStep IsLocallyMaekawaGrid (stampFaceBoundary m n) (stampLumpingMap m n w) p := by
  rw [faceFlipStep_apply_of_pos IsLocallyMaekawaGrid (stampFaceBoundary m n)
    (stampLumpingMap m n w) p (isFlippableFace_stampGrid (stampLumpingMap m n w).2 p)]
  ext1; simp only [stampLumpingMap_apply, stampPhi_coe, ← stampMultiFlip_update_not]
  congr 1; ext q
  by_cases hqp : q = p
  · subst hqp; simp [flipBoolAt_apply]
  · simp [Function.update_of_ne hqp, flipBoolAt_apply, finProdFinEquiv.injective.ne hqp]

/-- **Strong Markov lumping** (`\label{thm:mixing-square-grid}`): `stampLumpingMap m n` lumps
`coordFlipLazyMatrix (m * n) (m * n)` onto the square-grid `faceFlipMatrix`. -/
theorem isMarkovLumping_stampGrid {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    IsMarkovLumping (coordFlipLazyMatrix (m * n) (m * n))
      (faceFlipMatrix (IsLocallyMaekawaGrid (m := m) (n := n)) (stampFaceBoundary m n))
      (stampLumpingMap m n) := by
  classical
  rw [isMarkovLumping_iff]
  have hd_ne : ((m * n : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.mul_pos hm hn)).ne'
  have hhalf : 1 - ((m * n : ℕ) : ℝ) / (2 * ((m * n : ℕ) : ℝ)) = 1 / 2 := by
    field_simp [hd_ne]; ring
  intro w τ
  have hterm : ∀ w' : Fin (m * n) → Bool,
      (if stampLumpingMap m n w' = τ then coordFlipLazyMatrix (m * n) (m * n) w w' else 0) =
        (1 / 2 : ℝ) * (if w = w' ∧ stampLumpingMap m n w' = τ then 1 else 0) +
          (1 / (2 * ((m * n : ℕ) : ℝ))) *
            ∑ i : Fin (m * n),
              if flipBoolAt i w = w' ∧ stampLumpingMap m n w' = τ then (1 : ℝ) else 0 := by
    intro w'
    rw [coordFlipLazyMatrix_apply, hhalf, ← Finset.sum_boole]
    by_cases hq : stampLumpingMap m n w' = τ
    · simp only [hq, and_true, ↓reduceIte]; congr 1; split_ifs <;> ring
    · simp only [hq, and_false, ↓reduceIte, Finset.sum_const_zero, mul_zero, add_zero]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single w (by intro w' _ hw'; simp [hw'.symm])
    (by intro h; exact absurd (Finset.mem_univ w) h)]
  have hflip_sum : (∑ i : Fin (m * n), ∑ w' : Fin (m * n) → Bool,
      if flipBoolAt i w = w' ∧ stampLumpingMap m n w' = τ then (1 : ℝ) else 0) =
      ∑ i : Fin (m * n), if stampLumpingMap m n (flipBoolAt i w) = τ then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_eq_single (flipBoolAt i w) (by intro w' _ hw'; simp [hw'.symm])
        (by intro h; exact absurd (Finset.mem_univ _) h)]; simp
  rw [hflip_sum, faceFlipMatrix_apply, show Fintype.card (Fin m × Fin n) = m * n by simp]
  simp only [true_and]; congr 2
  rw [← finProdFinEquiv.sum_comp]
  simp only [stampLumpingMap_flipBoolAt, Finset.sum_boole]

/-- `stampLumpingMap m n` pushes forward `uniformDist` to `uniformDist`. -/
theorem pushforwardDist_stampLumpingMap_uniformDist {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    pushforwardDist (stampLumpingMap m n) (uniformDist (Fin (m * n) → Bool)) =
      uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n))) := by
  ext τ; obtain ⟨w₀, rfl⟩ := surjective_stampLumpingMap hm hn τ
  rw [pushforwardDist_apply, uniformDist_apply]
  have hfib : (Finset.univ.filter fun w : Fin (m * n) → Bool ↦
      stampLumpingMap m n w = stampLumpingMap m n w₀) = {w₀, fun i ↦ !(w₀ i)} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, stampLumpingMap_apply]
    rw [eq_comm, stampPhi_eq_iff hm hn]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (funext fun i ↦ ?_))
      (fun h2 ↦ Or.inr (funext fun i ↦ ?_)),
      fun h ↦ h.elim (fun h1 ↦ Or.inl (h1 ▸ rfl)) fun h2 ↦ Or.inr (h2 ▸ rfl)⟩
    · simpa only [Equiv.apply_symm_apply] using congrFun h1 (finProdFinEquiv.symm i)
    · simpa only [Equiv.apply_symm_apply] using congrFun h2 (finProdFinEquiv.symm i)
  have hne : w₀ ≠ fun i ↦ !(w₀ i) := fun h ↦
    Bool.not_ne_self _ (congrFun h ⟨0, Nat.mul_pos hm hn⟩).symm
  have hsum : (∑ w : Fin (m * n) → Bool,
      if stampLumpingMap m n w = stampLumpingMap m n w₀ then
        uniformDist (Fin (m * n) → Bool) w else 0) = 2 * ((2 : ℝ) ^ (m * n))⁻¹ := by
    simp only [uniformDist_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← Finset.sum_filter, hfib, Finset.sum_pair hne]; ring
  rw [hsum, Fintype.card_subtype, card_isLocallyMaekawaGrid hm hn, Nat.cast_pow, Nat.cast_ofNat]
  have : 1 ≤ m * n := Nat.mul_pos hm hn
  rw [show (2 : ℝ) ^ (m * n) = 2 * (2 : ℝ) ^ (m * n - 1) by
    conv_lhs => rw [show m * n = 1 + (m * n - 1) by omega, pow_add, pow_one]]
  field_simp

/-- **Square-grid mixing bound** (`\label{thm:mixing-square-grid}`): for the `m × n` square grid
`S_{m,n}` with `1 ≤ m`, `1 ≤ n`, and `2 ≤ m * n`, the `1 / 4`-mixing time of the lazy face-flip
Markov chain is at most `5 * (m * n) * Real.log (m * n)`. -/
theorem mixingTime_squareGrid_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 2 ≤ m * n) :
    ((faceFlipMatrix (IsLocallyMaekawaGrid (m := m) (n := n))
      (stampFaceBoundary m n)).mixingTime
      (uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n)))) (1 / 4) : ℝ) ≤
      5 * ((m * n : ℕ) : ℝ) * Real.log (m * n) := by
  classical
  have hd_pos : 0 < m * n := by omega
  have hex : ∃ t : ℕ,
      (coordFlipLazyMatrix (m * n) (m * n)).maxTvDist
        (uniformDist (Fin (m * n) → Bool)) t ≤ 1 / 4 :=
    ⟨_, (isPrimitive_coordFlipLazyMatrix hd_pos le_rfl).maxTvDist_mixingTime_le
      (isStochasticMatrix_coordFlipLazyMatrix hd_pos le_rfl)
      (isStationaryMeasure_coordFlipLazyMatrix hd_pos le_rfl)
      (isProbDist_uniformDist _) (by norm_num)⟩
  have hlump_le :
      (faceFlipMatrix (IsLocallyMaekawaGrid (m := m) (n := n))
          (stampFaceBoundary m n)).mixingTime
        (uniformDist (Subtype (IsLocallyMaekawaGrid (m := m) (n := n)))) (1 / 4) ≤
      (coordFlipLazyMatrix (m * n) (m * n)).mixingTime
        (uniformDist (Fin (m * n) → Bool)) (1 / 4) := by
    rw [← pushforwardDist_stampLumpingMap_uniformDist hm hn]
    exact (isMarkovLumping_stampGrid hm hn).mixingTime_le
      (surjective_stampLumpingMap hm hn) (uniformDist (Fin (m * n) → Bool)) hex
  have hup := mixingTime_coordFlipLazyMatrix_quarter_le hmn le_rfl
  rw [show Real.log ↑(m * n) = Real.log (↑m * ↑n) by rw [Nat.cast_mul]] at hup
  exact (Nat.cast_le.mpr hlump_le).trans hup

end Papers.arxiv_2502_04279
