module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Garner, Amir Mirzendehdel, "Automatic
   Ply Partitioning for Laminar Composite Process Planning", arXiv:2502.04586 (v1),
   https://arxiv.org/abs/2502.04586v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Polygon.Basic
public import PaperLib.Geometry.Polygon.Convex.Basic
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import PaperLib.Geometry.Polygon.InteriorSector
public import PaperLib.Geometry.Polygon.OrientedArea
public import Mathlib.Basic.Real.Sign

import Mathlib.Topology.Order.Compact

/-!
# Stay-Out Zone Projections and Polygonal Ply-Quality Constraints

Formalization under standard Lean axioms of the stay-out zone offset projection geometry and the
polygonal vertex-cone ply-quality constraints for laminar composite process planning:

* **Stay-out zone projections and seam-centerline disjointness**: orthogonal offset projection
  `stayOutProj` of planar subsets onto the fiber-transverse axis through the ply origin, two-axis
  orthonormal frame decomposition in `EuclideanSpace ℝ (Fin 2)`, exact equivalence between
  seam-centerline disjointness and complement membership `x ∉ stayOutProj O dPerp S`, and closed
  interval characterization `Set.Icc (sInf ...) (sSup ...)` for compact connected stay-out zones.
* **Polygonal stay-out intervals and linear disjunctions**: vertex-attained extreme offsets
  `polyMinOffset` and `polyMaxOffset` on `Polygon (EuclideanSpace ℝ (Fin 2)) n`, exact identity
  `stayOutProj O dPerp (poly.hull ℝ) = Set.Icc (polyMinOffset O dPerp poly)
  (polyMaxOffset O dPerp poly)`, and two-branch linear-inequality disjunctions for closed-hull and
  open-interior stay-out avoidance.
* **Polygonal ply-quality vertex cones and local offset extrema**: Euclidean incident edge vectors
  `vertexOutEdge` and `vertexInEdge`, counterclockwise planar interior angles
  `vertexInteriorAngle` via `EuclideanGeometry.planeToComplexL2`, small and flimsy sub-ply vertex
  predicates and finite filters (`IsSmallSubPlyVertex`, `smallSubPlyVertices`,
  `IsFlimsySubPlyVertex`, `flimsySubPlyVertices`), disjointness and partition of cone-pointing
  vertices, strict local offset extremality along both incident edges at non-collinear cone
  vertices, vanishing of flimsy vertices on convex polygons, the ply-quality offset distance
  constraint `SatisfiesPlyQuality` with its piecewise-linear disjunction equivalence, and concrete
  convex (`Polygon.unitSquarePolygon`) and non-convex reflex (`Polygon.dartPolygon`) benchmarks.

## Main declarations

* `Papers.arxiv_2502_04586.stayOutProj`,
  `Papers.arxiv_2502_04586.disjoint_seamLine_iff_notMem_stayOutProj`,
  `Papers.arxiv_2502_04586.stayOutProj_eq_Icc_sInf_sSup`.
* `Papers.arxiv_2502_04586.polyMinOffset`, `Papers.arxiv_2502_04586.polyMaxOffset`,
  `Papers.arxiv_2502_04586.stayOutProj_hull_eq_Icc`,
  `Papers.arxiv_2502_04586.notMem_stayOutProj_hull_iff`,
  `Papers.arxiv_2502_04586.notMem_Ioo_polyOffset_iff`,
  `Papers.arxiv_2502_04586.stayOutProj_interior_hull_eq_Ioo`,
  `Papers.arxiv_2502_04586.notMem_stayOutProj_interior_hull_iff`.
* `Papers.arxiv_2502_04586.vertexOutEdge`, `Papers.arxiv_2502_04586.vertexInEdge`,
  `Papers.arxiv_2502_04586.vertexInteriorAngle`,
  `Papers.arxiv_2502_04586.IsSmallSubPlyVertex`, `Papers.arxiv_2502_04586.smallSubPlyVertices`,
  `Papers.arxiv_2502_04586.IsFlimsySubPlyVertex`,
  `Papers.arxiv_2502_04586.flimsySubPlyVertices`.
* `Papers.arxiv_2502_04586.disjoint_smallSubPlyVertices_flimsySubPlyVertices`,
  `Papers.arxiv_2502_04586.mem_union_smallSubPlyVertices_flimsySubPlyVertices_iff`,
  `Papers.arxiv_2502_04586.inner_vertexInEdge_mul_inner_vertexOutEdge_pos`,
  `Papers.arxiv_2502_04586.flimsySubPlyVertices_eq_empty_of_forall_angle_le_pi`,
  `Papers.arxiv_2502_04586.SatisfiesPlyQuality`,
  `Papers.arxiv_2502_04586.satisfiesPlyQuality_iff_linear`,
  `Papers.arxiv_2502_04586.smallSubPlyVertices_unitSquarePolygon`,
  `Papers.arxiv_2502_04586.flimsySubPlyVertices_dartPolygon`,
  `Papers.arxiv_2502_04586.smallSubPlyVertices_dartPolygon`.

## Source correspondence

* `method.tex` (`arXiv:2502.04586v1`):
  - Section 4.2 ("Stay-out zones", lines 96–104, Eq. (8)): `stayOutProj`,
    `disjoint_seamLine_iff_notMem_stayOutProj`, `stayOutProj_eq_Icc_sInf_sSup`, `polyMinOffset`,
    `polyMaxOffset`, `stayOutProj_hull_eq_Icc`, `notMem_stayOutProj_hull_iff`,
    `notMem_Ioo_polyOffset_iff`, `stayOutProj_interior_hull_eq_Ioo`,
    `notMem_stayOutProj_interior_hull_iff`.
  - Section 4.3 ("Ply quality", lines 119–155, Eqs. (9)–(11)): `vertexOutEdge`, `vertexInEdge`,
    `vertexInteriorAngle`, `IsSmallSubPlyVertex`, `smallSubPlyVertices`, `IsFlimsySubPlyVertex`,
    `flimsySubPlyVertices`, `disjoint_smallSubPlyVertices_flimsySubPlyVertices`,
    `mem_union_smallSubPlyVertices_flimsySubPlyVertices_iff`,
    `inner_vertexInEdge_mul_inner_vertexOutEdge_pos`,
    `flimsySubPlyVertices_eq_empty_of_forall_angle_le_pi`, `SatisfiesPlyQuality`,
    `satisfiesPlyQuality_iff_linear`, and concrete convex/reflex polygon witnesses on
    `Polygon.unitSquarePolygon` and `Polygon.dartPolygon`.

## Formalization Notes

None.
-/

public section

open EuclideanGeometry Set
open scoped EuclideanGeometry InnerProductSpace

namespace Papers.arxiv_2502_04586

private lemma inner_fin_two (u w : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, w⟫_ℝ = u 0 * w 0 + u 1 * w 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp
  ring

/-! ### Section 1: Orthonormal Frame Decomposition and Stay-Out Zone Projections -/

/-- Every vector in `EuclideanSpace ℝ (Fin 2)` decomposes into its orthogonal projections along any
pair of unit orthogonal vectors `(d, dPerp)`. -/
private theorem eq_inner_smul_add_inner_smul_of_orthonormal
    {d dPerp : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1) (hdPerp : ‖dPerp‖ = 1)
    (horth : ⟪d, dPerp⟫_ℝ = 0) (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, d⟫_ℝ • d + ⟪v, dPerp⟫_ℝ • dPerp := by
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq d
    rw [hd, one_pow, inner_fin_two] at h
    linear_combination h
  have hp_sq : dPerp 0 ^ 2 + dPerp 1 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq dPerp
    rw [hdPerp, one_pow, inner_fin_two] at h
    linear_combination h
  have hdp : d 0 * dPerp 0 + d 1 * dPerp 1 = 0 := by rwa [inner_fin_two] at horth
  have hac : d 0 ^ 2 + dPerp 0 ^ 2 = 1 := by
    linear_combination dPerp 1 ^ 2 * hd_sq + (1 - d 0 ^ 2) * hp_sq +
      (d 0 * dPerp 0 - d 1 * dPerp 1) * hdp
  have hbe : d 1 ^ 2 + dPerp 1 ^ 2 = 1 := by linear_combination hd_sq + hp_sq - hac
  have hcross : d 0 * d 1 + dPerp 0 * dPerp 1 = 0 := by
    linear_combination -(d 0 * d 1 + dPerp 0 * dPerp 1) * hac +
      d 0 * d 1 * (hd_sq - hbe) + dPerp 0 * dPerp 1 * (hac - hd_sq) +
      (d 0 * dPerp 1 + d 1 * dPerp 0) * hdp
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_fin_two]
    linear_combination -v 0 * hac - v 1 * hcross
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_fin_two]
    linear_combination -v 1 * hbe - v 0 * hcross

/-- Transverse offset projection `(fun p ↦ ⟪p - O, dPerp⟫_ℝ) '' S` of a planar region `S` onto the
coordinate axis directed along `dPerp` through the ply origin `O`. -/
noncomputable def stayOutProj (O dPerp : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) : Set ℝ :=
  (fun p ↦ ⟪p - O, dPerp⟫_ℝ) '' S

/-- Definitional unfolding of `stayOutProj`. -/
theorem stayOutProj_def (O dPerp : EuclideanSpace ℝ (Fin 2))
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    stayOutProj O dPerp S = (fun p ↦ ⟪p - O, dPerp⟫_ℝ) '' S := by rfl

/-- Membership characterization for `stayOutProj`: an offset `x` belongs to `stayOutProj O dPerp S`
if and only if some point `p ∈ S` has transverse offset `⟪p - O, dPerp⟫_ℝ = x`. -/
@[simp, grind =] theorem mem_stayOutProj_iff {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {x : ℝ} :
    x ∈ stayOutProj O dPerp S ↔ ∃ p ∈ S, ⟪p - O, dPerp⟫_ℝ = x := by rfl

/-- Every point `p ∈ S` projects its transverse offset `⟪p - O, dPerp⟫_ℝ` into
`stayOutProj O dPerp S`. -/
theorem offset_mem_stayOutProj {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ S) :
    ⟪p - O, dPerp⟫_ℝ ∈ stayOutProj O dPerp S := by
  exact ⟨p, hp, rfl⟩

/-- The stay-out projection of the empty set is empty. -/
@[simp, grind =] theorem stayOutProj_empty (O dPerp : EuclideanSpace ℝ (Fin 2)) :
    stayOutProj O dPerp ∅ = ∅ := by simp [stayOutProj_def]

/-- The stay-out projection of a singleton `{p}` is `{⟪p - O, dPerp⟫_ℝ}`. -/
@[simp, grind =] theorem stayOutProj_singleton (O dPerp p : EuclideanSpace ℝ (Fin 2)) :
    stayOutProj O dPerp {p} = {⟪p - O, dPerp⟫_ℝ} := by simp [stayOutProj_def]

/-- Stay-out offset projection distributes over binary set unions. -/
theorem stayOutProj_union (O dPerp : EuclideanSpace ℝ (Fin 2))
    (S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))) :
    stayOutProj O dPerp (S₁ ∪ S₂) = stayOutProj O dPerp S₁ ∪ stayOutProj O dPerp S₂ := by
  exact image_union _ S₁ S₂

/-- Stay-out offset projection is monotone with respect to set inclusion. -/
theorem stayOutProj_mono {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin 2))} (hsub : S₁ ⊆ S₂) :
    stayOutProj O dPerp S₁ ⊆ stayOutProj O dPerp S₂ := by
  exact image_mono hsub

/-- `stayOutProj O dPerp S` is nonempty if and only if `S` is nonempty. -/
@[simp, grind =] theorem stayOutProj_nonempty_iff {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} :
    (stayOutProj O dPerp S).Nonempty ↔ S.Nonempty := by exact image_nonempty

/-- Centerline disjointness characterization for stay-out zones: for an orthonormal frame
`(d, dPerp)` in `EuclideanSpace ℝ (Fin 2)`, the seam centerline `{O + x • dPerp + t • d | t : ℝ}`
at offset `x` is disjoint from `S` if and only if `x ∉ stayOutProj O dPerp S`. -/
theorem disjoint_seamLine_iff_notMem_stayOutProj
    {O d dPerp : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1) (hdPerp : ‖dPerp‖ = 1)
    (horth : ⟪d, dPerp⟫_ℝ = 0) (S : Set (EuclideanSpace ℝ (Fin 2))) (x : ℝ) :
    Disjoint {p : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, p = O + x • dPerp + t • d} S ↔
      x ∉ stayOutProj O dPerp S := by
  rw [Set.disjoint_left, mem_stayOutProj_iff]
  constructor
  · rintro hdisj ⟨p, hpS, rfl⟩
    refine hdisj ⟨⟪p - O, d⟫_ℝ, ?_⟩ hpS
    have hdecomp := eq_inner_smul_add_inner_smul_of_orthonormal hd hdPerp horth (p - O)
    calc
      p = O + (p - O) := (add_sub_cancel O p).symm
      _ = O + (⟪p - O, d⟫_ℝ • d + ⟪p - O, dPerp⟫_ℝ • dPerp) := congrArg (O + ·) hdecomp
      _ = O + ⟪p - O, dPerp⟫_ℝ • dPerp + ⟪p - O, d⟫_ℝ • d := by abel
  · rintro hx p ⟨t, rfl⟩ hpS
    refine hx ⟨O + x • dPerp + t • d, hpS, ?_⟩
    have hsub : O + x • dPerp + t • d - O = x • dPerp + t • d := by abel
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hdPerp, horth]
    ring

private noncomputable def offsetAffineMap (O dPerp : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
  AffineMap.mk' (fun p ↦ ⟪p - O, dPerp⟫_ℝ) (innerSL ℝ dPerp).toLinearMap O fun p ↦ by
    simp [real_inner_comm]

private theorem continuous_offsetFun (O dPerp : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ ⟪p - O, dPerp⟫_ℝ) :=
  (continuous_id.sub continuous_const).inner continuous_const

/-- The stay-out projection of a compact planar set is compact. -/
theorem isCompact_stayOutProj {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact S) :
    IsCompact (stayOutProj O dPerp S) := by
  exact hK.image (continuous_offsetFun O dPerp)

/-- The stay-out projection of a connected planar set is connected. -/
theorem isConnected_stayOutProj {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsConnected S) :
    IsConnected (stayOutProj O dPerp S) := by
  exact hC.image _ (continuous_offsetFun O dPerp).continuousOn

/-- The stay-out projection of a convex planar set is convex over `ℝ`. -/
theorem convex_stayOutProj {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hconv : Convex ℝ S) :
    Convex ℝ (stayOutProj O dPerp S) := by
  exact hconv.affine_image (offsetAffineMap O dPerp)

/-- Every compact connected stay-out zone projects onto the closed interval between its infimum and
supremum transverse offsets. -/
theorem stayOutProj_eq_Icc_sInf_sSup {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact S) (hC : IsConnected S) :
    stayOutProj O dPerp S =
      Set.Icc (sInf (stayOutProj O dPerp S)) (sSup (stayOutProj O dPerp S)) := by
  exact eq_Icc_of_connected_compact (isConnected_stayOutProj hC) (isCompact_stayOutProj hK)

/-! ### Section 2: Polygonal Stay-Out Zones and Two-Branch Linear Disjunctions -/

/-- Minimum transverse offset `min_i ⟪poly i - O, dPerp⟫_ℝ` across the vertices of a nonempty
planar polygon `poly`. -/
noncomputable def polyMinOffset {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟪poly i - O, dPerp⟫_ℝ

/-- Definitional unfolding of `polyMinOffset`. -/
theorem polyMinOffset_def {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polyMinOffset O dPerp poly =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ ⟪poly i - O, dPerp⟫_ℝ := by rfl

/-- Maximum transverse offset `max_i ⟪poly i - O, dPerp⟫_ℝ` across the vertices of a nonempty
planar polygon `poly`. -/
noncomputable def polyMaxOffset {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪poly i - O, dPerp⟫_ℝ

/-- Definitional unfolding of `polyMaxOffset`. -/
theorem polyMaxOffset_def {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polyMaxOffset O dPerp poly =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ ⟪poly i - O, dPerp⟫_ℝ := by rfl

/-- Universal lower-bound characterization of `polyMinOffset`. -/
@[simp, grind =] theorem le_polyMinOffset_iff {n : ℕ} [NeZero n]
    {O dPerp : EuclideanSpace ℝ (Fin 2)} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {c : ℝ} :
    c ≤ polyMinOffset O dPerp poly ↔ ∀ i : Fin n, c ≤ ⟪poly i - O, dPerp⟫_ℝ := by
  simp [polyMinOffset_def]

/-- Existential strict upper-bound characterization of `polyMinOffset`. -/
@[simp, grind =] theorem polyMinOffset_lt_iff {n : ℕ} [NeZero n]
    {O dPerp : EuclideanSpace ℝ (Fin 2)} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {c : ℝ} :
    polyMinOffset O dPerp poly < c ↔ ∃ i : Fin n, ⟪poly i - O, dPerp⟫_ℝ < c := by
  simp [polyMinOffset_def]

/-- Universal upper-bound characterization of `polyMaxOffset`. -/
@[simp, grind =] theorem polyMaxOffset_le_iff {n : ℕ} [NeZero n]
    {O dPerp : EuclideanSpace ℝ (Fin 2)} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {c : ℝ} :
    polyMaxOffset O dPerp poly ≤ c ↔ ∀ i : Fin n, ⟪poly i - O, dPerp⟫_ℝ ≤ c := by
  simp [polyMaxOffset_def]

/-- Existential strict lower-bound characterization of `polyMaxOffset`. -/
@[simp, grind =] theorem lt_polyMaxOffset_iff {n : ℕ} [NeZero n]
    {O dPerp : EuclideanSpace ℝ (Fin 2)} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {c : ℝ} :
    c < polyMaxOffset O dPerp poly ↔ ∃ i : Fin n, c < ⟪poly i - O, dPerp⟫_ℝ := by
  simp [polyMaxOffset_def]

/-- `polyMinOffset` bounds every vertex offset of `poly` from below. -/
theorem polyMinOffset_le_vertex {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    polyMinOffset O dPerp poly ≤ ⟪poly i - O, dPerp⟫_ℝ := by
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- `polyMaxOffset` bounds every vertex offset of `poly` from above. -/
theorem vertex_le_polyMaxOffset {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (i : Fin n) :
    ⟪poly i - O, dPerp⟫_ℝ ≤ polyMaxOffset O dPerp poly := by
  exact Finset.le_sup' (fun j ↦ ⟪poly j - O, dPerp⟫_ℝ) (Finset.mem_univ i)

/-- Some vertex of `poly` attains `polyMinOffset O dPerp poly`. -/
theorem exists_vertex_eq_polyMinOffset {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    ∃ i : Fin n, ⟪poly i - O, dPerp⟫_ℝ = polyMinOffset O dPerp poly := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j : Fin n ↦ ⟪poly j - O, dPerp⟫_ℝ)
  exact ⟨i, hi.symm⟩

/-- Some vertex of `poly` attains `polyMaxOffset O dPerp poly`. -/
theorem exists_vertex_eq_polyMaxOffset {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    ∃ i : Fin n, ⟪poly i - O, dPerp⟫_ℝ = polyMaxOffset O dPerp poly := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ ⟪poly j - O, dPerp⟫_ℝ)
  exact ⟨i, hi.symm⟩

/-- For any nonempty polygon `poly`, `polyMinOffset O dPerp poly ≤ polyMaxOffset O dPerp poly`. -/
theorem polyMinOffset_le_polyMaxOffset {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polyMinOffset O dPerp poly ≤ polyMaxOffset O dPerp poly := by
  exact (polyMinOffset_le_vertex O dPerp poly ⟨0, NeZero.pos n⟩).trans
    (vertex_le_polyMaxOffset O dPerp poly ⟨0, NeZero.pos n⟩)

/-- Cyclic vertex relabelling preserves `polyMinOffset`. -/
@[simp, grind =] theorem polyMinOffset_rotate {n : ℕ} [NeZero n]
    (O dPerp : EuclideanSpace ℝ (Fin 2)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polyMinOffset O dPerp poly.rotate = polyMinOffset O dPerp poly := by
  refine le_antisymm (le_polyMinOffset_iff.mpr fun i ↦ ?_) (le_polyMinOffset_iff.mpr fun i ↦ ?_)
  · exact (polyMinOffset_le_vertex O dPerp poly.rotate ((finRotate n).symm i)).trans_eq
      (by simp [Polygon.rotate_apply])
  · simpa [Polygon.rotate_apply] using polyMinOffset_le_vertex O dPerp poly (finRotate n i)

/-- Cyclic vertex relabelling preserves `polyMaxOffset`. -/
@[simp, grind =] theorem polyMaxOffset_rotate {n : ℕ} [NeZero n]
    (O dPerp : EuclideanSpace ℝ (Fin 2)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polyMaxOffset O dPerp poly.rotate = polyMaxOffset O dPerp poly := by
  refine le_antisymm (polyMaxOffset_le_iff.mpr fun i ↦ ?_) (polyMaxOffset_le_iff.mpr fun i ↦ ?_)
  · simpa [Polygon.rotate_apply] using vertex_le_polyMaxOffset O dPerp poly (finRotate n i)
  · have heq : ⟪poly i - O, dPerp⟫_ℝ = ⟪poly.rotate ((finRotate n).symm i) - O, dPerp⟫_ℝ := by
      simp [Polygon.rotate_apply]
    exact heq.trans_le (vertex_le_polyMaxOffset O dPerp poly.rotate ((finRotate n).symm i))

/-- Reversing vertex cyclic order preserves `polyMinOffset`. -/
@[simp, grind =] theorem polyMinOffset_reverse {n : ℕ} [NeZero n]
    (O dPerp : EuclideanSpace ℝ (Fin 2)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polyMinOffset O dPerp poly.reverse = polyMinOffset O dPerp poly := by
  refine le_antisymm (le_polyMinOffset_iff.mpr fun i ↦ ?_) (le_polyMinOffset_iff.mpr fun i ↦ ?_)
  · simpa [Polygon.reverse_apply] using polyMinOffset_le_vertex O dPerp poly.reverse (-i)
  · simpa [Polygon.reverse_apply] using polyMinOffset_le_vertex O dPerp poly (-i)

/-- Reversing vertex cyclic order preserves `polyMaxOffset`. -/
@[simp, grind =] theorem polyMaxOffset_reverse {n : ℕ} [NeZero n]
    (O dPerp : EuclideanSpace ℝ (Fin 2)) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    polyMaxOffset O dPerp poly.reverse = polyMaxOffset O dPerp poly := by
  refine le_antisymm (polyMaxOffset_le_iff.mpr fun i ↦ ?_) (polyMaxOffset_le_iff.mpr fun i ↦ ?_)
  · simpa [Polygon.reverse_apply] using vertex_le_polyMaxOffset O dPerp poly (-i)
  · simpa [Polygon.reverse_apply] using vertex_le_polyMaxOffset O dPerp poly.reverse (-i)

/-- The stay-out projection of the convex hull `poly.hull ℝ` of a nonempty polygon `poly` equals
the closed interval `Set.Icc (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly)`. -/
theorem stayOutProj_hull_eq_Icc {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) :
    stayOutProj O dPerp (poly.hull ℝ) =
      Set.Icc (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly) := by
  refine Subset.antisymm ?_ ?_
  · have hconv_slab : Convex ℝ (offsetAffineMap O dPerp ⁻¹'
        Set.Icc (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly)) :=
      (convex_Icc _ _).affine_preimage (offsetAffineMap O dPerp)
    have hsub : poly.hull ℝ ⊆ offsetAffineMap O dPerp ⁻¹'
        Set.Icc (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly) := by
      rw [Polygon.hull_def]
      refine convexHull_min ?_ hconv_slab
      rintro _ ⟨i, rfl⟩
      exact ⟨polyMinOffset_le_vertex O dPerp poly i, vertex_le_polyMaxOffset O dPerp poly i⟩
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_stayOutProj_iff.mp hx
    exact hsub hp
  · obtain ⟨imin, himin⟩ := exists_vertex_eq_polyMinOffset O dPerp poly
    obtain ⟨imax, himax⟩ := exists_vertex_eq_polyMaxOffset O dPerp poly
    have hmin_mem : polyMinOffset O dPerp poly ∈ stayOutProj O dPerp (poly.hull ℝ) :=
      mem_stayOutProj_iff.mpr ⟨poly imin, poly.apply_mem_hull ℝ imin, himin⟩
    have hmax_mem : polyMaxOffset O dPerp poly ∈ stayOutProj O dPerp (poly.hull ℝ) :=
      mem_stayOutProj_iff.mpr ⟨poly imax, poly.apply_mem_hull ℝ imax, himax⟩
    exact (convex_stayOutProj (poly.convex_hull ℝ)).ordConnected.out hmin_mem hmax_mem

/-- If all vertices of `poly` have nonnegative transverse offset from `O`, then every point in
`poly.hull ℝ` projects to a nonnegative offset. -/
theorem nonneg_of_mem_stayOutProj_hull {n : ℕ} [NeZero n] {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hO : ∀ i : Fin n, 0 ≤ ⟪poly i - O, dPerp⟫_ℝ) {x : ℝ}
    (hx : x ∈ stayOutProj O dPerp (poly.hull ℝ)) : 0 ≤ x := by
  rw [stayOutProj_hull_eq_Icc] at hx
  exact (le_polyMinOffset_iff.mpr hO).trans hx.1

/-- Two-branch linear-inequality disjunction for avoiding the closed convex hull of a polygonal
stay-out zone `poly`: `x ∉ stayOutProj O dPerp (poly.hull ℝ)` if and only if
`x < polyMinOffset O dPerp poly ∨ polyMaxOffset O dPerp poly < x`. -/
theorem notMem_stayOutProj_hull_iff {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (x : ℝ) :
    x ∉ stayOutProj O dPerp (poly.hull ℝ) ↔
      x < polyMinOffset O dPerp poly ∨ polyMaxOffset O dPerp poly < x := by
  rw [stayOutProj_hull_eq_Icc, Set.mem_Icc, not_and_or, not_le, not_le]

/-- Seam-centerline disjointness from `poly.hull ℝ` reduces to the strict two-branch linear
disjunction `x < polyMinOffset O dPerp poly ∨ polyMaxOffset O dPerp poly < x`. -/
theorem disjoint_seamLine_hull_iff {n : ℕ} [NeZero n]
    {O d dPerp : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1) (hdPerp : ‖dPerp‖ = 1)
    (horth : ⟪d, dPerp⟫_ℝ = 0) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (x : ℝ) :
    Disjoint {p : EuclideanSpace ℝ (Fin 2) | ∃ t : ℝ, p = O + x • dPerp + t • d} (poly.hull ℝ) ↔
      x < polyMinOffset O dPerp poly ∨ polyMaxOffset O dPerp poly < x := by
  rw [disjoint_seamLine_iff_notMem_stayOutProj hd hdPerp horth, notMem_stayOutProj_hull_iff]

/-- Two-branch closed linear-inequality disjunction for avoiding the open stay-out offset interval
`Set.Ioo (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly)`. -/
theorem notMem_Ioo_polyOffset_iff {n : ℕ} [NeZero n] (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (x : ℝ) :
    x ∉ Set.Ioo (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly) ↔
      x ≤ polyMinOffset O dPerp poly ∨ polyMaxOffset O dPerp poly ≤ x := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt]

private lemma convex_combo_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {p₀ p₁ : E} (hp₀ : p₀ ∈ interior C) (hp₁ : p₁ ∈ C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) : (1 - t) • p₀ + t • p₁ ∈ interior C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp₀ ⊢
  obtain ⟨r, hr, hball⟩ := hp₀
  refine ⟨(1 - t) * r, mul_pos (sub_pos.mpr ht1) hr, fun q hq ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  let q₀ := p₀ + (1 - t)⁻¹ • (q - ((1 - t) • p₀ + t • p₁))
  have hq₀_dist : dist q₀ p₀ < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1t.le)]
    rw [Metric.mem_ball, dist_eq_norm] at hq
    calc (1 - t)⁻¹ * ‖q - ((1 - t) • p₀ + t • p₁)‖
        < (1 - t)⁻¹ * ((1 - t) * r) := mul_lt_mul_of_pos_left hq (inv_pos.mpr h1t)
      _ = r := by field_simp
  have hq_eq : q = (1 - t) • q₀ + t • p₁ := by
    dsimp [q₀]
    rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
    abel
  rw [hq_eq]
  exact hC (hball (Metric.mem_ball.mpr hq₀_dist)) hp₁ h1t.le ht0 (by linarith)

private lemma isOpen_stayOutProj_of_isOpen {O dPerp : EuclideanSpace ℝ (Fin 2)}
    (hd : dPerp ≠ 0) {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (stayOutProj O dPerp U) := by
  rw [Metric.isOpen_iff]
  intro y hy
  obtain ⟨p, hpU, rfl⟩ := mem_stayOutProj_iff.mp hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  have hnorm : 0 < ‖dPerp‖ := norm_pos_iff.mpr hd
  refine ⟨r * ‖dPerp‖, mul_pos hr hnorm, fun z hz ↦ ?_⟩
  let q := p + ((z - ⟪p - O, dPerp⟫_ℝ) / ‖dPerp‖ ^ 2) • dPerp
  have hq_dist : dist q p < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_pos (sq_pos_of_pos hnorm)]
    rw [Metric.mem_ball, Real.dist_eq] at hz
    calc |z - ⟪p - O, dPerp⟫_ℝ| / ‖dPerp‖ ^ 2 * ‖dPerp‖
        = |z - ⟪p - O, dPerp⟫_ℝ| / ‖dPerp‖ := by field_simp
      _ < (r * ‖dPerp‖) / ‖dPerp‖ := div_lt_div_of_pos_right hz hnorm
      _ = r := by field_simp
  refine mem_stayOutProj_iff.mpr ⟨q, hball (Metric.mem_ball.mpr hq_dist), ?_⟩
  dsimp [q]
  rw [add_sub_right_comm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- For a nonempty polygon `poly` whose convex hull has nonempty planar interior and a nonzero
transverse normal `dPerp`, the stay-out projection of the open interior `interior (poly.hull ℝ)`
is exactly the open offset interval `Set.Ioo (polyMinOffset O dPerp poly)
(polyMaxOffset O dPerp poly)`. -/
theorem stayOutProj_interior_hull_eq_Ioo {n : ℕ} [NeZero n] {O dPerp : EuclideanSpace ℝ (Fin 2)}
    (hd : dPerp ≠ 0) (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (hne : (interior (poly.hull ℝ)).Nonempty) :
    stayOutProj O dPerp (interior (poly.hull ℝ)) =
      Set.Ioo (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly) := by
  refine Subset.antisymm ?_ ?_
  · have hsub : stayOutProj O dPerp (interior (poly.hull ℝ)) ⊆
        Set.Icc (polyMinOffset O dPerp poly) (polyMaxOffset O dPerp poly) := by
      rw [← stayOutProj_hull_eq_Icc]
      exact stayOutProj_mono interior_subset
    have hopen : IsOpen (stayOutProj O dPerp (interior (poly.hull ℝ))) :=
      isOpen_stayOutProj_of_isOpen hd isOpen_interior
    rw [← hopen.interior_eq, ← interior_Icc]
    exact interior_mono hsub
  · intro y hy
    obtain ⟨p₀, hp₀⟩ := hne
    rcases lt_trichotomy y ⟪p₀ - O, dPerp⟫_ℝ with hy_lt | rfl | hy_gt
    · obtain ⟨imin, himin⟩ := exists_vertex_eq_polyMinOffset O dPerp poly
      have ha_lt : polyMinOffset O dPerp poly < ⟪p₀ - O, dPerp⟫_ℝ := hy.1.trans hy_lt
      let t : ℝ := (⟪p₀ - O, dPerp⟫_ℝ - y) / (⟪p₀ - O, dPerp⟫_ℝ - polyMinOffset O dPerp poly)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy_lt.le) (sub_nonneg.mpr ha_lt.le)
      have ht1 : t < 1 := (div_lt_one (sub_pos.mpr ha_lt)).mpr (by linarith [hy.1])
      refine mem_stayOutProj_iff.mpr ⟨(1 - t) • p₀ + t • poly imin,
        convex_combo_mem_interior (poly.convex_hull ℝ) hp₀ (poly.apply_mem_hull ℝ imin) ht0 ht1, ?_⟩
      have hsub_eq : (1 - t) • p₀ + t • poly imin - O =
          (1 - t) • (p₀ - O) + t • (poly imin - O) := by
        ext k; simp; ring
      rw [hsub_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, himin]
      dsimp [t]; field_simp; ring
    · exact mem_stayOutProj_iff.mpr ⟨p₀, hp₀, rfl⟩
    · obtain ⟨imax, himax⟩ := exists_vertex_eq_polyMaxOffset O dPerp poly
      have h_lt_b : ⟪p₀ - O, dPerp⟫_ℝ < polyMaxOffset O dPerp poly := hy_gt.trans hy.2
      let t : ℝ := (y - ⟪p₀ - O, dPerp⟫_ℝ) / (polyMaxOffset O dPerp poly - ⟪p₀ - O, dPerp⟫_ℝ)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy_gt.le) (sub_nonneg.mpr h_lt_b.le)
      have ht1 : t < 1 := (div_lt_one (sub_pos.mpr h_lt_b)).mpr (by linarith [hy.2])
      refine mem_stayOutProj_iff.mpr ⟨(1 - t) • p₀ + t • poly imax,
        convex_combo_mem_interior (poly.convex_hull ℝ) hp₀ (poly.apply_mem_hull ℝ imax) ht0 ht1, ?_⟩
      have hsub_eq : (1 - t) • p₀ + t • poly imax - O =
          (1 - t) • (p₀ - O) + t • (poly imax - O) := by
        ext k; simp; ring
      rw [hsub_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left, himax]
      dsimp [t]; field_simp; ring

/-- Closed two-branch linear disjunction for avoiding the open interior of a polygonal stay-out
zone `poly`. -/
theorem notMem_stayOutProj_interior_hull_iff {n : ℕ} [NeZero n]
    {O dPerp : EuclideanSpace ℝ (Fin 2)} (hd : dPerp ≠ 0)
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (hne : (interior (poly.hull ℝ)).Nonempty)
    (x : ℝ) :
    x ∉ stayOutProj O dPerp (interior (poly.hull ℝ)) ↔
      x ≤ polyMinOffset O dPerp poly ∨ polyMaxOffset O dPerp poly ≤ x := by
  rw [stayOutProj_interior_hull_eq_Ioo hd poly hne, notMem_Ioo_polyOffset_iff]

/-! ### Section 3: Planar Vertex Cones, Small/Flimsy Sub-Ply Vertices, and Local Extrema -/

/-- Outgoing edge displacement vector `poly (finRotate n k) - poly k` at vertex `k` of a planar
polygon in `EuclideanSpace ℝ (Fin 2)`. -/
def vertexOutEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  poly (finRotate n k) - poly k

/-- Definitional unfolding of `vertexOutEdge`. -/
theorem vertexOutEdge_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    vertexOutEdge poly k = poly (finRotate n k) - poly k := by rfl

/-- Coordinate evaluation of `vertexOutEdge`. -/
@[simp, grind =] theorem vertexOutEdge_apply {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) (j : Fin 2) :
    vertexOutEdge poly k j = poly (finRotate n k) j - poly k j := by rfl

/-- `vertexOutEdge` coincides with `Polygon.edgeVec`. -/
theorem vertexOutEdge_eq_edgeVec {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    vertexOutEdge poly k = poly.edgeVec k := by rfl

/-- Incoming edge displacement vector `poly ((finRotate n).symm k) - poly k` at vertex `k` of a
planar polygon in `EuclideanSpace ℝ (Fin 2)`. -/
def vertexInEdge {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    EuclideanSpace ℝ (Fin 2) :=
  poly ((finRotate n).symm k) - poly k

/-- Definitional unfolding of `vertexInEdge`. -/
theorem vertexInEdge_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    vertexInEdge poly k = poly ((finRotate n).symm k) - poly k := by rfl

/-- Coordinate evaluation of `vertexInEdge`. -/
@[simp, grind =] theorem vertexInEdge_apply {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) (j : Fin 2) :
    vertexInEdge poly k j = poly ((finRotate n).symm k) j - poly k j := by rfl

/-- `EuclideanGeometry.planeToComplexL2` sends `vertexOutEdge poly k` to
`(poly.map planeToComplexL2).outVec k`. -/
@[grind =] theorem planeToComplexL2_vertexOutEdge {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    planeToComplexL2 (vertexOutEdge poly k) = (poly.map planeToComplexL2).outVec k := by
  rw [vertexOutEdge_def, Polygon.outVec_def, map_sub, Polygon.map_apply, Polygon.map_apply]

/-- `EuclideanGeometry.planeToComplexL2` sends `vertexInEdge poly k` to
`(poly.map planeToComplexL2).inVec k`. -/
@[grind =] theorem planeToComplexL2_vertexInEdge {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    planeToComplexL2 (vertexInEdge poly k) = (poly.map planeToComplexL2).inVec k := by
  rw [vertexInEdge_def, Polygon.inVec_def, map_sub, Polygon.map_apply, Polygon.map_apply]

/-- Cyclic vertex relabelling shifts `vertexOutEdge` along `finRotate n`. -/
@[simp, grind =] theorem vertexOutEdge_rotate {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : vertexOutEdge poly.rotate k = vertexOutEdge poly (finRotate n k) := by
  simp [vertexOutEdge_def, Polygon.rotate_apply]

/-- Cyclic vertex relabelling shifts `vertexInEdge` along `finRotate n`. -/
@[simp, grind =] theorem vertexInEdge_rotate {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : vertexInEdge poly.rotate k = vertexInEdge poly (finRotate n k) := by
  simp only [vertexInEdge_def, Polygon.rotate_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Orientation reversal swaps `vertexOutEdge` with `vertexInEdge` at index `-k`. -/
@[simp, grind =] theorem vertexOutEdge_reverse {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : vertexOutEdge poly.reverse k = vertexInEdge poly (-k) := by
  rw [vertexOutEdge_def, vertexInEdge_def, Polygon.reverse_apply, Polygon.reverse_apply]
  congr 2
  exact ((finRotate n).symm_apply_eq.mpr (Fin.finRotate_neg_finRotate k).symm).symm

/-- Orientation reversal swaps `vertexInEdge` with `vertexOutEdge` at index `-k`. -/
@[simp, grind =] theorem vertexInEdge_reverse {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : vertexInEdge poly.reverse k = vertexOutEdge poly (-k) := by
  simpa using (vertexOutEdge_reverse poly.reverse (-k)).symm

/-- Every outgoing edge displacement vector of a simple planar polygon is nonzero. -/
theorem vertexOutEdge_ne_zero_of_isSimple {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) (k : Fin n) : vertexOutEdge poly k ≠ 0 := by
  exact sub_ne_zero.mpr (hS.hasNondegenerateEdges k).symm

/-- Every incoming edge displacement vector of a simple planar polygon is nonzero. -/
theorem vertexInEdge_ne_zero_of_isSimple {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) (k : Fin n) : vertexInEdge poly k ≠ 0 := by
  have h := hS.hasNondegenerateEdges ((finRotate n).symm k)
  rw [Equiv.apply_symm_apply] at h
  exact sub_ne_zero.mpr h

/-- Counterclockwise planar interior angle at vertex `k` of `poly`, measured in `[0, 2π)` from
`vertexOutEdge poly k` to `vertexInEdge poly k` via `EuclideanGeometry.planeToComplexL2`. -/
noncomputable def vertexInteriorAngle {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : ℝ :=
  (poly.map planeToComplexL2).interiorAngle k

/-- Definitional unfolding of `vertexInteriorAngle`. -/
theorem vertexInteriorAngle_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : vertexInteriorAngle poly k = (poly.map planeToComplexL2).interiorAngle k := by
  rfl

/-- Expression of `vertexInteriorAngle` as `Polygon.ccwAngle` between the complexified incident
edge displacement vectors. -/
theorem vertexInteriorAngle_eq_ccwAngle {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) :
    vertexInteriorAngle poly k =
      Polygon.ccwAngle (planeToComplexL2 (vertexOutEdge poly k))
        (planeToComplexL2 (vertexInEdge poly k)) := by
  rw [vertexInteriorAngle_def, Polygon.interiorAngle_def, planeToComplexL2_vertexOutEdge,
    planeToComplexL2_vertexInEdge]

/-- Every planar vertex interior angle is nonnegative (`0 ≤ vertexInteriorAngle poly k`). -/
theorem vertexInteriorAngle_nonneg {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : 0 ≤ vertexInteriorAngle poly k := by
  rw [vertexInteriorAngle_def, Polygon.interiorAngle_def]
  exact Polygon.ccwAngle_nonneg _ _

/-- Every planar vertex interior angle is strictly less than `2π`. -/
theorem vertexInteriorAngle_lt_two_pi {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (k : Fin n) : vertexInteriorAngle poly k < 2 * Real.pi := by
  rw [vertexInteriorAngle_def, Polygon.interiorAngle_def]
  exact Polygon.ccwAngle_lt_two_pi _ _

/-- At every vertex of a simple planar polygon, `0 < vertexInteriorAngle poly k`. -/
theorem vertexInteriorAngle_pos_of_isSimple {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hS : poly.IsSimple ℝ) (k : Fin n) : 0 < vertexInteriorAngle poly k := by
  rw [vertexInteriorAngle_def, Polygon.interiorAngle_def]
  exact hS.map_planeToComplexL2.ccwAngle_outVec_inVec_pos k

/-- Cyclic vertex relabelling shifts `vertexInteriorAngle` along `finRotate n`. -/
@[simp, grind =] theorem vertexInteriorAngle_rotate {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (k : Fin n) :
    vertexInteriorAngle poly.rotate k = vertexInteriorAngle poly (finRotate n k) := by
  rw [vertexInteriorAngle_def, vertexInteriorAngle_def,
    show poly.rotate.map planeToComplexL2 = (poly.map planeToComplexL2).rotate by ext i; simp,
    Polygon.interiorAngle_rotate]

/-- Every vertex of a strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` has
interior angle strictly in `(0, π)`. -/
theorem vertexInteriorAngle_mem_Ioo_pi_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) :
    0 < vertexInteriorAngle poly k ∧ vertexInteriorAngle poly k < Real.pi := by
  rw [vertexInteriorAngle_eq_ccwAngle, Polygon.ccwAngle_mem_Ioo_pi_iff]
  set k' := (finRotate n).symm k
  have hturn := hconv.areaForm_edgeVec_pos k'
  have hk' : finRotate n k' = k := Equiv.apply_symm_apply _ _
  rw [hk', Polygon.edgeVec_def, Polygon.edgeVec_def, hk', vsub_eq_sub, vsub_eq_sub] at hturn
  have hout_ne : planeToComplexL2 (vertexOutEdge poly k) ≠ 0 := fun h ↦
    vertexOutEdge_ne_zero_of_isSimple hconv.isSimple k
      (planeToComplexL2.injective (h.trans planeToComplexL2.map_zero.symm))
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.mpr hout_ne)
  simp only [planeToComplexL2_re, planeToComplexL2_im, vertexInEdge_apply, vertexOutEdge_apply,
    stdPlaneOrientation_areaForm_apply, PiLp.sub_apply] at hturn ⊢
  linarith

/-- Every vertex of a strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` has
interior angle at most `π`. -/
theorem vertexInteriorAngle_le_pi_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation) (k : Fin n) :
    vertexInteriorAngle poly k ≤ Real.pi :=
  (vertexInteriorAngle_mem_Ioo_pi_of_isStrictlyPosConvex hconv k).2.le

/-- Predicate characterizing vertices `k` of `poly` whose incident edges form a convex or straight
cone (`vertexInteriorAngle poly k ∈ [0, π]`) pointing to a single side of the seam direction
(`Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ`),
governing small corner sub-ply avoidance. -/
def IsSmallSubPlyVertex {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) (k : Fin n) : Prop :=
  vertexInteriorAngle poly k ∈ Set.Icc 0 Real.pi ∧
    Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ

/-- Definitional unfolding of `IsSmallSubPlyVertex`. -/
theorem isSmallSubPlyVertex_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) (k : Fin n) :
    IsSmallSubPlyVertex poly dPerp k ↔
      vertexInteriorAngle poly k ∈ Set.Icc 0 Real.pi ∧
        Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ := by
  rfl

/-- Logical equivalence for `IsSmallSubPlyVertex`. -/
@[grind =] theorem isSmallSubPlyVertex_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {dPerp : EuclideanSpace ℝ (Fin 2)} {k : Fin n} :
    IsSmallSubPlyVertex poly dPerp k ↔
      vertexInteriorAngle poly k ∈ Set.Icc 0 Real.pi ∧
        Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ := by
  rfl

/-- Predicate characterizing reflex vertices `k` of `poly` (`vertexInteriorAngle poly k ∈ (π, 2π)`)
whose incident edges point to a single side of the seam direction
(`Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ`),
governing flimsy sub-ply avoidance. -/
def IsFlimsySubPlyVertex {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) (k : Fin n) : Prop :=
  vertexInteriorAngle poly k ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
    Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ

/-- Definitional unfolding of `IsFlimsySubPlyVertex`. -/
theorem isFlimsySubPlyVertex_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) (k : Fin n) :
    IsFlimsySubPlyVertex poly dPerp k ↔
      vertexInteriorAngle poly k ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
        Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ := by
  rfl

/-- Logical equivalence for `IsFlimsySubPlyVertex`. -/
@[grind =] theorem isFlimsySubPlyVertex_iff {n : ℕ} {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {dPerp : EuclideanSpace ℝ (Fin 2)} {k : Fin n} :
    IsFlimsySubPlyVertex poly dPerp k ↔
      vertexInteriorAngle poly k ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
        Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ := by
  rfl

/-- Finite set of polygon vertices whose incident edges form a small-sub-ply cone relative to the
transverse normal `dPerp`. -/
noncomputable def smallSubPlyVertices {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) : Finset (Fin n) :=
  let _ := Classical.decPred (IsSmallSubPlyVertex poly dPerp)
  Finset.univ.filter (IsSmallSubPlyVertex poly dPerp)

/-- Definitional filter characterization of `smallSubPlyVertices`. -/
theorem smallSubPlyVertices_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) [DecidablePred (IsSmallSubPlyVertex poly dPerp)] :
    smallSubPlyVertices poly dPerp = Finset.univ.filter (IsSmallSubPlyVertex poly dPerp) := by
  rw [smallSubPlyVertices]; congr!

/-- Membership criterion for `smallSubPlyVertices`. -/
@[simp, grind =] theorem mem_smallSubPlyVertices_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {dPerp : EuclideanSpace ℝ (Fin 2)} {k : Fin n} :
    k ∈ smallSubPlyVertices poly dPerp ↔ IsSmallSubPlyVertex poly dPerp k := by
  simp [smallSubPlyVertices]

/-- Finite set of reflex polygon vertices whose incident edges form a flimsy-sub-ply cone relative
to the transverse normal `dPerp`. -/
noncomputable def flimsySubPlyVertices {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) : Finset (Fin n) :=
  let _ := Classical.decPred (IsFlimsySubPlyVertex poly dPerp)
  Finset.univ.filter (IsFlimsySubPlyVertex poly dPerp)

/-- Definitional filter characterization of `flimsySubPlyVertices`. -/
theorem flimsySubPlyVertices_def {n : ℕ} (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n)
    (dPerp : EuclideanSpace ℝ (Fin 2)) [DecidablePred (IsFlimsySubPlyVertex poly dPerp)] :
    flimsySubPlyVertices poly dPerp = Finset.univ.filter (IsFlimsySubPlyVertex poly dPerp) := by
  rw [flimsySubPlyVertices]; congr!

/-- Membership criterion for `flimsySubPlyVertices`. -/
@[simp, grind =] theorem mem_flimsySubPlyVertices_iff {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {dPerp : EuclideanSpace ℝ (Fin 2)} {k : Fin n} :
    k ∈ flimsySubPlyVertices poly dPerp ↔ IsFlimsySubPlyVertex poly dPerp k := by
  simp [flimsySubPlyVertices]

/-- Negating the transverse normal `dPerp` preserves `smallSubPlyVertices`. -/
@[simp, grind =] theorem smallSubPlyVertices_neg {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (dPerp : EuclideanSpace ℝ (Fin 2)) :
    smallSubPlyVertices poly (-dPerp) = smallSubPlyVertices poly dPerp := by
  ext k; simp [isSmallSubPlyVertex_iff, inner_neg_right, Real.sign_neg]

/-- Negating the transverse normal `dPerp` preserves `flimsySubPlyVertices`. -/
@[simp, grind =] theorem flimsySubPlyVertices_neg {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (dPerp : EuclideanSpace ℝ (Fin 2)) :
    flimsySubPlyVertices poly (-dPerp) = flimsySubPlyVertices poly dPerp := by
  ext k; simp [isFlimsySubPlyVertex_iff, inner_neg_right, Real.sign_neg]

/-- The small and flimsy sub-ply vertex sets of any planar polygon are disjoint. -/
theorem disjoint_smallSubPlyVertices_flimsySubPlyVertices {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (dPerp : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (smallSubPlyVertices poly dPerp) (flimsySubPlyVertices poly dPerp) := by
  refine Finset.disjoint_left.mpr fun k hs hf ↦ ?_
  rw [mem_smallSubPlyVertices_iff, isSmallSubPlyVertex_iff] at hs
  rw [mem_flimsySubPlyVertices_iff, isFlimsySubPlyVertex_iff] at hf
  linarith [hs.1.2, hf.1.1]

/-- Exact partition of cone-pointing vertices: a vertex `k` belongs to
`smallSubPlyVertices poly dPerp ∪ flimsySubPlyVertices poly dPerp` if and only if its incoming and
outgoing incident edges have equal `Real.sign` projections onto `dPerp`. -/
theorem mem_union_smallSubPlyVertices_flimsySubPlyVertices_iff {n : ℕ}
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (dPerp : EuclideanSpace ℝ (Fin 2)) (k : Fin n) :
    k ∈ smallSubPlyVertices poly dPerp ∪ flimsySubPlyVertices poly dPerp ↔
      Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ = Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ := by
  rw [Finset.mem_union, mem_smallSubPlyVertices_iff, mem_flimsySubPlyVertices_iff,
    isSmallSubPlyVertex_iff, isFlimsySubPlyVertex_iff]
  refine ⟨fun h ↦ h.elim (·.2) (·.2), fun hsign ↦ ?_⟩
  rcases le_or_gt (vertexInteriorAngle poly k) Real.pi with hle | hgt
  · exact Or.inl ⟨⟨vertexInteriorAngle_nonneg poly k, hle⟩, hsign⟩
  · exact Or.inr ⟨⟨hgt, vertexInteriorAngle_lt_two_pi poly k⟩, hsign⟩

/-- At any non-collinear vertex (`vertexInteriorAngle poly k ∉ {0, π}`) with nonzero incident edges
and nonzero transverse normal `dPerp`, equality of `Real.sign` projections forces both incident
edges to lie strictly in the same open half-plane of `dPerp`, yielding a strictly positive product
`0 < ⟪vertexInEdge poly k, dPerp⟫_ℝ * ⟪vertexOutEdge poly k, dPerp⟫_ℝ`. -/
theorem inner_vertexInEdge_mul_inner_vertexOutEdge_pos {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {dPerp : EuclideanSpace ℝ (Fin 2)} {k : Fin n}
    (h0 : vertexInteriorAngle poly k ≠ 0) (hpi : vertexInteriorAngle poly k ≠ Real.pi)
    (hin : vertexInEdge poly k ≠ 0) (hout : vertexOutEdge poly k ≠ 0) (hd : dPerp ≠ 0)
    (hsign : Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ =
      Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ) :
    0 < ⟪vertexInEdge poly k, dPerp⟫_ℝ * ⟪vertexOutEdge poly k, dPerp⟫_ℝ := by
  set u := vertexOutEdge poly k
  set v := vertexInEdge poly k
  set a := ⟪v, dPerp⟫_ℝ
  set b := ⟪u, dPerp⟫_ℝ
  obtain ha_neg | ha_zero | ha_pos := lt_trichotomy a 0
  · have hb_neg : b < 0 := by
      rw [Real.sign_of_neg ha_neg] at hsign
      obtain hb_neg | hb_zero | hb_pos := lt_trichotomy b 0
      · exact hb_neg
      · rw [hb_zero] at hsign; norm_num at hsign
      · rw [Real.sign_of_pos hb_pos] at hsign; norm_num at hsign
    exact mul_pos_of_neg_of_neg ha_neg hb_neg
  · exfalso
    have hb_zero : b = 0 := by
      rw [ha_zero, Real.sign_zero, eq_comm, Real.sign_eq_zero_iff] at hsign; exact hsign
    have ha_coord : v 0 * dPerp 0 + v 1 * dPerp 1 = 0 := by
      change ⟪v, dPerp⟫_ℝ = 0 at ha_zero; rwa [inner_fin_two] at ha_zero
    have hb_coord : u 0 * dPerp 0 + u 1 * dPerp 1 = 0 := by
      change ⟪u, dPerp⟫_ℝ = 0 at hb_zero; rwa [inner_fin_two] at hb_zero
    have hd_coord : dPerp 0 ≠ 0 ∨ dPerp 1 ≠ 0 := by
      by_contra h; push Not at h; exact hd (by ext j; fin_cases j <;> simp [h.1, h.2])
    have hdet : v 1 * u 0 - v 0 * u 1 = 0 := by
      rcases hd_coord with hd0 | hd1
      · refine (mul_eq_zero.mp ?_).resolve_left hd0
        linear_combination v 1 * hb_coord - u 1 * ha_coord
      · refine (mul_eq_zero.mp ?_).resolve_left hd1
        linear_combination -v 0 * hb_coord + u 0 * ha_coord
    have hu_sq_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
      have hu_norm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hout)
      have h := real_inner_self_eq_norm_sq u
      rw [inner_fin_two] at h
      nlinarith
    set r : ℝ := (v 0 * u 0 + v 1 * u 1) / (u 0 ^ 2 + u 1 ^ 2)
    have hv_smul : v = r • u := by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, smul_eq_mul, r]
        rw [div_mul_eq_mul_div, eq_div_iff hu_sq_pos.ne']
        linear_combination -u 1 * hdet
      · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul, r]
        rw [div_mul_eq_mul_div, eq_div_iff hu_sq_pos.ne']
        linear_combination u 0 * hdet
    have hr_ne : r ≠ 0 := fun hr0 ↦ hin (by rw [hv_smul, hr0, zero_smul])
    set zu := planeToComplexL2 u
    set zv := planeToComplexL2 v
    have hzu_ne : zu ≠ 0 := fun h ↦
      hout (planeToComplexL2.injective (h.trans planeToComplexL2.map_zero.symm))
    have hzv_ne : zv ≠ 0 := fun h ↦
      hin (planeToComplexL2.injective (h.trans planeToComplexL2.map_zero.symm))
    have hzv_smul : zv = r • zu := by simp [zu, zv, hv_smul]
    have hang_eq := vertexInteriorAngle_eq_ccwAngle poly k
    rcases lt_or_gt_of_ne hr_ne with hr_neg | hr_pos
    · refine hpi (hang_eq.trans
        ((Polygon.ccwAngle_eq_pi_iff hzu_ne).mpr ⟨-r, neg_pos.mpr hr_neg, ?_⟩))
      change zv = -(-r • zu)
      rw [hzv_smul, neg_smul, neg_neg]
    · exact h0 (hang_eq.trans
        ((Polygon.ccwAngle_eq_zero_iff hzu_ne hzv_ne).mpr ⟨r, hr_pos, hzv_smul⟩))
  · have hb_pos : 0 < b := by
      rw [Real.sign_of_pos ha_pos] at hsign
      obtain hb_neg | hb_zero | hb_pos := lt_trichotomy b 0
      · rw [Real.sign_of_neg hb_neg] at hsign; norm_num at hsign
      · rw [hb_zero] at hsign; norm_num at hsign
      · exact hb_pos
    exact mul_pos ha_pos hb_pos

/-- Strict local offset extremality at non-collinear cone vertices: moving any positive distance
`t > 0` along either incident edge from `poly k` strictly increases `p ↦ ⟪p - O, dPerp⟫_ℝ` on both
edges or strictly decreases it on both edges. -/
theorem strict_offset_extremum_of_same_sign {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {O dPerp : EuclideanSpace ℝ (Fin 2)} {k : Fin n}
    (h0 : vertexInteriorAngle poly k ≠ 0) (hpi : vertexInteriorAngle poly k ≠ Real.pi)
    (hin : vertexInEdge poly k ≠ 0) (hout : vertexOutEdge poly k ≠ 0) (hd : dPerp ≠ 0)
    (hsign : Real.sign ⟪vertexInEdge poly k, dPerp⟫_ℝ =
      Real.sign ⟪vertexOutEdge poly k, dPerp⟫_ℝ) :
    (∀ t : ℝ, 0 < t →
      ⟪poly k - O, dPerp⟫_ℝ < ⟪poly k + t • vertexInEdge poly k - O, dPerp⟫_ℝ ∧
        ⟪poly k - O, dPerp⟫_ℝ < ⟪poly k + t • vertexOutEdge poly k - O, dPerp⟫_ℝ) ∨
    (∀ t : ℝ, 0 < t →
      ⟪poly k + t • vertexInEdge poly k - O, dPerp⟫_ℝ < ⟪poly k - O, dPerp⟫_ℝ ∧
        ⟪poly k + t • vertexOutEdge poly k - O, dPerp⟫_ℝ < ⟪poly k - O, dPerp⟫_ℝ) := by
  have hprod := inner_vertexInEdge_mul_inner_vertexOutEdge_pos h0 hpi hin hout hd hsign
  have hstep (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
      ⟪poly k + t • w - O, dPerp⟫_ℝ = ⟪poly k - O, dPerp⟫_ℝ + t * ⟪w, dPerp⟫_ℝ := by
    rw [show poly k + t • w - O = (poly k - O) + t • w by abel, inner_add_left,
      real_inner_smul_left]
  rcases mul_pos_iff.mp hprod with ⟨hin_pos, hout_pos⟩ | ⟨hin_neg, hout_neg⟩
  · exact Or.inl fun t ht ↦ by rw [hstep, hstep]; exact ⟨by nlinarith, by nlinarith⟩
  · exact Or.inr fun t ht ↦ by rw [hstep, hstep]; exact ⟨by nlinarith, by nlinarith⟩

/-- If all interior angles of `poly` are at most `π` (no reflex vertices), then
`flimsySubPlyVertices poly dPerp` is empty for every transverse normal `dPerp`. -/
theorem flimsySubPlyVertices_eq_empty_of_forall_angle_le_pi {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : ∀ k : Fin n, vertexInteriorAngle poly k ≤ Real.pi)
    (dPerp : EuclideanSpace ℝ (Fin 2)) :
    flimsySubPlyVertices poly dPerp = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_
  rw [mem_flimsySubPlyVertices_iff, isFlimsySubPlyVertex_iff] at hk
  linarith [hk.1.1, hconv k]

/-- Every strictly positively convex polygon in `EuclideanSpace ℝ (Fin 2)` has no flimsy sub-ply
vertices in any fiber orientation. -/
theorem flimsySubPlyVertices_eq_empty_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex stdPlaneOrientation)
    (dPerp : EuclideanSpace ℝ (Fin 2)) :
    flimsySubPlyVertices poly dPerp = ∅ := by
  exact flimsySubPlyVertices_eq_empty_of_forall_angle_le_pi
    (vertexInteriorAngle_le_pi_of_isStrictlyPosConvex hconv) dPerp

/-! ### Section 4: Ply-Quality Offset Distance Constraints and Linear Disjunctions -/

/-- Ply-quality minimum offset distance constraint requiring the seam offset `x` to maintain at
least `xFlimMin` transverse clearance from every vertex in `flimsySubPlyVertices poly dPerp` and at
least `xSmallMin` transverse clearance from every vertex in `smallSubPlyVertices poly dPerp`. -/
def SatisfiesPlyQuality {n : ℕ} (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (xFlimMin xSmallMin x : ℝ) : Prop :=
  (∀ k ∈ flimsySubPlyVertices poly dPerp, xFlimMin ≤ |x - ⟪poly k - O, dPerp⟫_ℝ|) ∧
    (∀ k ∈ smallSubPlyVertices poly dPerp, xSmallMin ≤ |x - ⟪poly k - O, dPerp⟫_ℝ|)

/-- Definitional unfolding of `SatisfiesPlyQuality`. -/
theorem satisfiesPlyQuality_def {n : ℕ} (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (xFlimMin xSmallMin x : ℝ) :
    SatisfiesPlyQuality O dPerp poly xFlimMin xSmallMin x ↔
      (∀ k ∈ flimsySubPlyVertices poly dPerp, xFlimMin ≤ |x - ⟪poly k - O, dPerp⟫_ℝ|) ∧
        (∀ k ∈ smallSubPlyVertices poly dPerp, xSmallMin ≤ |x - ⟪poly k - O, dPerp⟫_ℝ|) := by
  rfl

/-- Logical equivalence for `SatisfiesPlyQuality`. -/
@[grind =] theorem satisfiesPlyQuality_iff {n : ℕ} {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n} {xFlimMin xSmallMin x : ℝ} :
    SatisfiesPlyQuality O dPerp poly xFlimMin xSmallMin x ↔
      (∀ k ∈ flimsySubPlyVertices poly dPerp, xFlimMin ≤ |x - ⟪poly k - O, dPerp⟫_ℝ|) ∧
        (∀ k ∈ smallSubPlyVertices poly dPerp, xSmallMin ≤ |x - ⟪poly k - O, dPerp⟫_ℝ|) := by
  rfl

/-- Exact two-branch linear-inequality disjunction for absolute-value clearance:
`c ≤ |x - v| ↔ x ≤ v - c ∨ v + c ≤ x` unconditionally for all real numbers `c, x, v`. -/
private theorem le_abs_sub_iff_le_sub_or_add_le (c x v : ℝ) :
    c ≤ |x - v| ↔ x ≤ v - c ∨ v + c ≤ x := by
  rw [le_abs]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inr (by linarith)) (fun h2 ↦ Or.inl (by linarith))⟩

/-- Piecewise-linear two-branch characterization of `SatisfiesPlyQuality`. -/
theorem satisfiesPlyQuality_iff_linear {n : ℕ} (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (xFlimMin xSmallMin x : ℝ) :
    SatisfiesPlyQuality O dPerp poly xFlimMin xSmallMin x ↔
      (∀ k ∈ flimsySubPlyVertices poly dPerp,
        x ≤ ⟪poly k - O, dPerp⟫_ℝ - xFlimMin ∨ ⟪poly k - O, dPerp⟫_ℝ + xFlimMin ≤ x) ∧
      (∀ k ∈ smallSubPlyVertices poly dPerp,
        x ≤ ⟪poly k - O, dPerp⟫_ℝ - xSmallMin ∨ ⟪poly k - O, dPerp⟫_ℝ + xSmallMin ≤ x) := by
  simp_rw [satisfiesPlyQuality_iff, le_abs_sub_iff_le_sub_or_add_le]

/-- On any polygon whose vertex interior angles never exceed `π`, `SatisfiesPlyQuality` reduces to
the `smallSubPlyVertices` clearance constraint alone. -/
theorem satisfiesPlyQuality_iff_of_forall_angle_le_pi {n : ℕ} {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : ∀ k : Fin n, vertexInteriorAngle poly k ≤ Real.pi) (xFlimMin xSmallMin x : ℝ) :
    SatisfiesPlyQuality O dPerp poly xFlimMin xSmallMin x ↔
      ∀ k ∈ smallSubPlyVertices poly dPerp, xSmallMin ≤ |x - ⟪poly k - O, dPerp⟫_ℝ| := by
  rw [satisfiesPlyQuality_iff, flimsySubPlyVertices_eq_empty_of_forall_angle_le_pi hconv]
  simp

/-- Decreasing the required minimum clearances `(xFlimMin, xSmallMin)` preserves
`SatisfiesPlyQuality`. -/
theorem SatisfiesPlyQuality.mono {n : ℕ} {O dPerp : EuclideanSpace ℝ (Fin 2)}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    {xFlimMin xFlimMin' xSmallMin xSmallMin' x : ℝ}
    (hFlim : xFlimMin' ≤ xFlimMin) (hSmall : xSmallMin' ≤ xSmallMin)
    (h : SatisfiesPlyQuality O dPerp poly xFlimMin xSmallMin x) :
    SatisfiesPlyQuality O dPerp poly xFlimMin' xSmallMin' x := by
  exact ⟨fun k hk ↦ hFlim.trans (h.1 k hk), fun k hk ↦ hSmall.trans (h.2 k hk)⟩

/-- When `xFlimMin ≤ 0` and `xSmallMin ≤ 0`, `SatisfiesPlyQuality` holds unconditionally for every
seam offset `x`. -/
theorem satisfiesPlyQuality_of_nonpos {n : ℕ} (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) {xFlimMin xSmallMin : ℝ}
    (hFlim : xFlimMin ≤ 0) (hSmall : xSmallMin ≤ 0) (x : ℝ) :
    SatisfiesPlyQuality O dPerp poly xFlimMin xSmallMin x := by
  exact ⟨fun _ _ ↦ hFlim.trans (abs_nonneg _), fun _ _ ↦ hSmall.trans (abs_nonneg _)⟩

/-- Cyclic vertex relabelling preserves `SatisfiesPlyQuality`. -/
@[simp, grind =] theorem satisfiesPlyQuality_rotate_iff {n : ℕ} (O dPerp : EuclideanSpace ℝ (Fin 2))
    (poly : Polygon (EuclideanSpace ℝ (Fin 2)) n) (xFlimMin xSmallMin x : ℝ) :
    SatisfiesPlyQuality O dPerp poly.rotate xFlimMin xSmallMin x ↔
      SatisfiesPlyQuality O dPerp poly xFlimMin xSmallMin x := by
  have hsmall (k : Fin n) :
      IsSmallSubPlyVertex poly.rotate dPerp k ↔ IsSmallSubPlyVertex poly dPerp (finRotate n k) := by
    simp [isSmallSubPlyVertex_iff]
  have hflim (k : Fin n) :
      IsFlimsySubPlyVertex poly.rotate dPerp k ↔
        IsFlimsySubPlyVertex poly dPerp (finRotate n k) := by
    simp [isFlimsySubPlyVertex_iff]
  simp only [satisfiesPlyQuality_iff, mem_flimsySubPlyVertices_iff, mem_smallSubPlyVertices_iff,
    hflim, hsmall, Polygon.rotate_apply]
  refine ⟨fun ⟨hf, hs⟩ ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩,
    fun ⟨hf, hs⟩ ↦ ⟨fun k hk ↦ hf (finRotate n k) hk, fun k hk ↦ hs (finRotate n k) hk⟩⟩
  · have h := hf ((finRotate n).symm k)
    rw [Equiv.apply_symm_apply] at h
    exact h hk
  · have h := hs ((finRotate n).symm k)
    rw [Equiv.apply_symm_apply] at h
    exact h hk

/-! ### Section 5: Concrete Convex and Reflex Polygon Benchmarks -/

/-- The rational Pythagorean transverse vector `!₂[3 / 5, 4 / 5]` in `EuclideanSpace ℝ (Fin 2)` has
unit Euclidean norm. -/
private theorem norm_diagTransverseVec :
    ‖(!₂[(3 : ℝ) / 5, 4 / 5] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  norm_num [Fin.sum_univ_two]

/-- On the convex unit square `Polygon.unitSquarePolygon` with diagonal unit transverse normal
`!₂[3 / 5, 4 / 5]`, the flimsy sub-ply vertex set is empty. -/
theorem flimsySubPlyVertices_unitSquarePolygon :
    flimsySubPlyVertices Polygon.unitSquarePolygon !₂[(3 : ℝ) / 5, 4 / 5] = ∅ := by
  exact flimsySubPlyVertices_eq_empty_of_isStrictlyPosConvex
    Polygon.isStrictlyPosConvex_unitSquarePolygon !₂[(3 : ℝ) / 5, 4 / 5]

/-- On `Polygon.unitSquarePolygon` with diagonal unit transverse normal `!₂[3 / 5, 4 / 5]`,
`smallSubPlyVertices` consists precisely of the two extreme corners `0` (`(0, 0)`) and `2`
(`(1, 1)`). -/
theorem smallSubPlyVertices_unitSquarePolygon :
    smallSubPlyVertices Polygon.unitSquarePolygon !₂[(3 : ℝ) / 5, 4 / 5] = {0, 2} := by
  ext k
  rw [mem_smallSubPlyVertices_iff, isSmallSubPlyVertex_iff]
  have hang : vertexInteriorAngle Polygon.unitSquarePolygon k ∈ Set.Icc 0 Real.pi :=
    ⟨vertexInteriorAngle_nonneg _ k,
      vertexInteriorAngle_le_pi_of_isStrictlyPosConvex
        Polygon.isStrictlyPosConvex_unitSquarePolygon k⟩
  have hrot0 : finRotate 4 0 = 1 ∧ (finRotate 4).symm 0 = 3 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  have hrot1 : finRotate 4 1 = 2 ∧ (finRotate 4).symm 1 = 0 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  have hrot2 : finRotate 4 2 = 3 ∧ (finRotate 4).symm 2 = 1 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  have hrot3 : finRotate 4 3 = 0 ∧ (finRotate 4).symm 3 = 2 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, true_or,
      iff_true]
    refine ⟨hang, ?_⟩
    rw [vertexInEdge_def, vertexOutEdge_def, hrot0.1, hrot0.2, inner_fin_two, inner_fin_two,
      Real.sign_of_pos (by simp), Real.sign_of_pos (by simp)]
  · simp only [Fin.mk_one, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, one_ne_zero,
      Fin.reduceEq, or_self, iff_false, not_and]
    intro _
    rw [vertexInEdge_def, vertexOutEdge_def, hrot1.1, hrot1.2, inner_fin_two, inner_fin_two,
      Real.sign_of_neg (by simp), Real.sign_of_pos (by simp)]
    norm_num
  · simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, or_true,
      iff_true]
    refine ⟨hang, ?_⟩
    rw [vertexInEdge_def, vertexOutEdge_def, hrot2.1, hrot2.2, inner_fin_two, inner_fin_two,
      Real.sign_of_neg (by simp), Real.sign_of_neg (by simp)]
  · simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, iff_false, not_and]
    intro _
    rw [vertexInEdge_def, vertexOutEdge_def, hrot3.1, hrot3.2, inner_fin_two, inner_fin_two,
      Real.sign_of_pos (by simp), Real.sign_of_neg (by simp)]
    norm_num

/-- Vertex `2` (`(1/2, 1/2)`) of the non-convex simple polygon `Polygon.dartPolygon` is a strict
reflex vertex with `Real.pi < vertexInteriorAngle Polygon.dartPolygon 2`. -/
theorem pi_lt_vertexInteriorAngle_dartPolygon_two :
    Real.pi < vertexInteriorAngle Polygon.dartPolygon 2 := by
  have hrot2 : finRotate 4 2 = 3 ∧ (finRotate 4).symm 2 = 1 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  rw [vertexInteriorAngle_eq_ccwAngle, Polygon.pi_lt_ccwAngle_iff, Complex.div_im, ← sub_div]
  have hout_ne : planeToComplexL2 (vertexOutEdge Polygon.dartPolygon 2) ≠ 0 := fun h ↦
    vertexOutEdge_ne_zero_of_isSimple Polygon.isSimple_dartPolygon 2
      (planeToComplexL2.injective (h.trans planeToComplexL2.map_zero.symm))
  refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr hout_ne)
  rw [planeToComplexL2_re, planeToComplexL2_im, planeToComplexL2_re, planeToComplexL2_im,
    vertexInEdge_apply, vertexInEdge_apply, vertexOutEdge_apply, vertexOutEdge_apply, hrot2.1,
    hrot2.2]
  simp
  norm_num

/-- Vertices `0`, `1`, and `3` of `Polygon.dartPolygon` are strictly convex corners with interior
angles in `(0, π)`. -/
theorem vertexInteriorAngle_dartPolygon_le_pi_of_ne_two {k : Fin 4} (hk : k ≠ 2) :
    vertexInteriorAngle Polygon.dartPolygon k ≤ Real.pi := by
  have hrot0 : finRotate 4 0 = 1 ∧ (finRotate 4).symm 0 = 3 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  have hrot1 : finRotate 4 1 = 2 ∧ (finRotate 4).symm 1 = 0 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  have hrot3 : finRotate 4 3 = 0 ∧ (finRotate 4).symm 3 = 2 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  suffices 0 < vertexInteriorAngle Polygon.dartPolygon k ∧
      vertexInteriorAngle Polygon.dartPolygon k < Real.pi from this.2.le
  rw [vertexInteriorAngle_eq_ccwAngle, Polygon.ccwAngle_mem_Ioo_pi_iff, Complex.div_im, ← sub_div]
  have hout_ne : planeToComplexL2 (vertexOutEdge Polygon.dartPolygon k) ≠ 0 := fun h ↦
    vertexOutEdge_ne_zero_of_isSimple Polygon.isSimple_dartPolygon k
      (planeToComplexL2.injective (h.trans planeToComplexL2.map_zero.symm))
  refine div_pos ?_ (Complex.normSq_pos.mpr hout_ne)
  fin_cases k
  · simp [hrot0.1, hrot0.2]
  · simp [hrot1.1, hrot1.2]
  · exact (hk rfl).elim
  · simp [hrot3.1, hrot3.2]

/-- On `Polygon.dartPolygon` with unit transverse normal `!₂[3 / 5, 4 / 5]`,
`flimsySubPlyVertices` equals `{2}`, isolating the reflex vertex `(1/2, 1/2)`. -/
theorem flimsySubPlyVertices_dartPolygon :
    flimsySubPlyVertices Polygon.dartPolygon !₂[(3 : ℝ) / 5, 4 / 5] = {2} := by
  have hrot2 : finRotate 4 2 = 3 ∧ (finRotate 4).symm 2 = 1 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  ext k
  rw [mem_flimsySubPlyVertices_iff, isFlimsySubPlyVertex_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hgt, _⟩, _⟩
    by_contra hk
    linarith [vertexInteriorAngle_dartPolygon_le_pi_of_ne_two hk]
  · rintro rfl
    refine ⟨⟨pi_lt_vertexInteriorAngle_dartPolygon_two, vertexInteriorAngle_lt_two_pi _ 2⟩, ?_⟩
    rw [vertexInEdge_def, vertexOutEdge_def, hrot2.1, hrot2.2, inner_fin_two, inner_fin_two,
      Real.sign_of_pos (by simp; norm_num), Real.sign_of_pos (by simp; norm_num)]

/-- On `Polygon.dartPolygon` with unit transverse normal `!₂[3 / 5, 4 / 5]`,
`smallSubPlyVertices` equals `{0, 1, 3}`, capturing the convex extreme corners `(0, 0)`, `(2, 0)`,
and `(0, 2)`. -/
theorem smallSubPlyVertices_dartPolygon :
    smallSubPlyVertices Polygon.dartPolygon !₂[(3 : ℝ) / 5, 4 / 5] = {0, 1, 3} := by
  have hrot0 : finRotate 4 0 = 1 ∧ (finRotate 4).symm 0 = 3 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  have hrot1 : finRotate 4 1 = 2 ∧ (finRotate 4).symm 1 = 0 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  have hrot3 : finRotate 4 3 = 0 ∧ (finRotate 4).symm 3 = 2 :=
    ⟨by decide, (finRotate 4).symm_apply_eq.mpr (by decide)⟩
  ext k
  rw [mem_smallSubPlyVertices_iff, isSmallSubPlyVertex_iff]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, true_or,
      iff_true]
    refine ⟨⟨vertexInteriorAngle_nonneg _ 0,
        vertexInteriorAngle_dartPolygon_le_pi_of_ne_two (by decide)⟩, ?_⟩
    rw [vertexInEdge_def, vertexOutEdge_def, hrot0.1, hrot0.2, inner_fin_two, inner_fin_two,
      Real.sign_of_pos (by simp), Real.sign_of_pos (by simp)]
  · simp only [Fin.mk_one, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
      iff_true]
    refine ⟨⟨vertexInteriorAngle_nonneg _ 1,
        vertexInteriorAngle_dartPolygon_le_pi_of_ne_two (by decide)⟩, ?_⟩
    rw [vertexInEdge_def, vertexOutEdge_def, hrot1.1, hrot1.2, inner_fin_two, inner_fin_two,
      Real.sign_of_neg (by simp), Real.sign_of_neg (by simp; norm_num)]
  · simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, iff_false, not_and]
    intro hang
    linarith [hang.2, pi_lt_vertexInteriorAngle_dartPolygon_two]
  · simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, or_true,
      iff_true]
    refine ⟨⟨vertexInteriorAngle_nonneg _ 3,
        vertexInteriorAngle_dartPolygon_le_pi_of_ne_two (by decide)⟩, ?_⟩
    rw [vertexInEdge_def, vertexOutEdge_def, hrot3.1, hrot3.2, inner_fin_two, inner_fin_two,
      Real.sign_of_neg (by simp; norm_num), Real.sign_of_neg (by simp)]

/-- Both `smallSubPlyVertices` and `flimsySubPlyVertices` are simultaneously nonempty on the
non-convex reflex polygon `Polygon.dartPolygon` under the unit transverse normal
`!₂[3 / 5, 4 / 5]`. -/
theorem smallSubPlyVertices_and_flimsySubPlyVertices_dartPolygon_nonempty :
    (smallSubPlyVertices Polygon.dartPolygon !₂[(3 : ℝ) / 5, 4 / 5]).Nonempty ∧
      (flimsySubPlyVertices Polygon.dartPolygon !₂[(3 : ℝ) / 5, 4 / 5]).Nonempty := by
  rw [smallSubPlyVertices_dartPolygon, flimsySubPlyVertices_dartPolygon]
  exact ⟨⟨0, by simp⟩, ⟨2, by simp⟩⟩

/-- Joint non-vacuity witness on `Polygon.dartPolygon`: at origin `0` with unit transverse normal
`!₂[3 / 5, 4 / 5]` and strictly positive clearances `xFlimMin = 1 / 5` and `xSmallMin = 1 / 2`, the
interior seam offset `x = 1 / 2` simultaneously cuts through the ply (`x ∈ stayOutProj 0 ...`) and
satisfies `SatisfiesPlyQuality` across both nonempty small and flimsy vertex sets. -/
theorem satisfiesPlyQuality_dartPolygon_witness :
    (1 / 2 : ℝ) ∈ stayOutProj 0 !₂[(3 : ℝ) / 5, 4 / 5] (Polygon.dartPolygon.hull ℝ) ∧
      SatisfiesPlyQuality 0 !₂[(3 : ℝ) / 5, 4 / 5] Polygon.dartPolygon (1 / 5) (1 / 2) (1 / 2) := by
  constructor
  · rw [stayOutProj_hull_eq_Icc, Set.mem_Icc]
    refine ⟨(polyMinOffset_le_vertex 0 _ Polygon.dartPolygon 0).trans ?_,
        (?_ : (1 / 2 : ℝ) ≤ _).trans (vertex_le_polyMaxOffset 0 _ Polygon.dartPolygon 3)⟩
    · rw [inner_fin_two]; simp
    · rw [inner_fin_two]; simp; norm_num
  · rw [satisfiesPlyQuality_iff, flimsySubPlyVertices_dartPolygon, smallSubPlyVertices_dartPolygon]
    constructor
    · intro k hk
      rw [Finset.mem_singleton.mp hk, inner_fin_two]; simp; norm_num
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [inner_fin_two]; simp
      · rcases Finset.mem_insert.mp hk with rfl | hk
        · rw [inner_fin_two]; simp; norm_num
        · rw [Finset.mem_singleton.mp hk, inner_fin_two]; simp; norm_num

end Papers.arxiv_2502_04586
