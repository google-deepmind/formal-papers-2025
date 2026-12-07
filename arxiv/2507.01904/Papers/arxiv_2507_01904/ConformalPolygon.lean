module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. B. Alkalaev, Semyon Mandrygin,
   "Multipoint conformal integrals in $D$ dimensions. Part II: Polygons and basis functions",
   arXiv:2507.01904 (v1), https://arxiv.org/abs/2507.01904. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01904.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Fin

/-!
# Conformal Polygons, Open and Closed Chambers, Angle Sums, and Leg-Factors

This module formalizes Sections 2.2 and 3.1 of Alkalaev and Mandrygin (`arXiv:2507.01904v2`)
under standard Lean axioms:

1. Conformal polygon interior angles `polygonAngle`, their total angle sum $(n - 2)\pi$, and the
   nonparametric regular specialization ($a_i = 1$, $D = n$).
2. Planar convex polygons `convexPolygon`, basis triangles `basisTriangle`, Carathéodory's
   triangle-union decomposition `convexPolygon_eq_iUnion_basisTriangle` for $n \ge 3$, and a
   non-degenerate strictly convex unit-circle realization `regularPolygonVertices`.
3. Open cyclic arcs `cycArcOpen`, open and closed chambers `openChamber`, `closedChamber`,
   vertex-indexed chambers `openChamberAt`, `closedChamberAt`, chamber cardinalities
   `chamberCard`, the full partition of external indices, the balance identity
   $L_n^{(i)} + L_n^{(j)} + L_n^{(k)} + 3 = n$, pairwise closed-chamber intersections, and
   corrected closed/open chamber angle sums.
4. The leg-factor `legFactor` ($\mathrm{V}_n^{\langle ijk \rangle}$), general conformal covariance
   `legFactor_conformal`, specializations to translations, linear isometries, dilations, and
   unit-sphere Euclidean inversion, cyclic equivariance `legFactor_cycAction`, and the $n = 3$
   star-triangle identity.

## Main declarations

* `Papers.arxiv_2507_01904.polygonAngle`,
  `Papers.arxiv_2507_01904.polygonAngle_eq_dualWeight`,
  `Papers.arxiv_2507_01904.sum_polygonAngle_eq`,
  `Papers.arxiv_2507_01904.polygonAngle_nonparametric`.
* `Papers.arxiv_2507_01904.convexPolygon`, `Papers.arxiv_2507_01904.basisTriangle`,
  `Papers.arxiv_2507_01904.convexPolygon_eq_iUnion_basisTriangle`,
  `Papers.arxiv_2507_01904.regularPolygonVertices`.
* `Papers.arxiv_2507_01904.cycArcOpen`, `Papers.arxiv_2507_01904.openChamber`,
  `Papers.arxiv_2507_01904.closedChamber`, `Papers.arxiv_2507_01904.chamberCard`,
  `Papers.arxiv_2507_01904.openChamberAt`, `Papers.arxiv_2507_01904.closedChamberAt`,
  `Papers.arxiv_2507_01904.chamber_balance`,
  `Papers.arxiv_2507_01904.closedChamberAngleSum`,
  `Papers.arxiv_2507_01904.openChamberAngleSum`,
  `Papers.arxiv_2507_01904.cycIntervalSum_eq_closedChamberAngleSum`,
  `Papers.arxiv_2507_01904.cycIntervalDualSum_eq_closedChamberAngleSum`,
  `Papers.arxiv_2507_01904.sum_closedChamberAngleSum`,
  `Papers.arxiv_2507_01904.sum_openChamberAngleSum`.
* `Papers.arxiv_2507_01904.legFactor`, `Papers.arxiv_2507_01904.legFactor_conformal`,
  `Papers.arxiv_2507_01904.legFactor_add`,
  `Papers.arxiv_2507_01904.legFactor_linearIsometry`,
  `Papers.arxiv_2507_01904.legFactor_smul`, `Papers.arxiv_2507_01904.legFactor_inversion`,
  `Papers.arxiv_2507_01904.legFactor_cycAction`,
  `Papers.arxiv_2507_01904.triangleFactor_mul_legFactor_three_eq_conformalIntegral`.

## Source correspondence

* `Arxiv_1.tex` (`arXiv:2507.01904v2`):
  - Eq. `\eqref{angle}` and Section 2.2: `polygonAngle`, `polygonAngle_eq_dualWeight`,
    `sum_polygonAngle_eq`, `polygonAngle_nonparametric`, `convexPolygon`, `basisTriangle`,
    `convexPolygon_eq_iUnion_basisTriangle`, `cycArcOpen`, `openChamber`, `closedChamber`,
    `chamberCard`, `openChamber_union_toFinset_eq_univ`, `chamber_balance`,
    `closedChamber_zero_inter_one`, `closedChamber_one_inter_two`,
    `closedChamber_two_inter_zero`.
  - Section 3.1, Eq. `\eqref{V_n}`, `\eqref{V_transform}`, `\eqref{star-triangle}`:
    `closedChamberAngleSum`, `openChamberAngleSum`,
    `cycIntervalSum_eq_closedChamberAngleSum`, `cycIntervalDualSum_eq_closedChamberAngleSum`,
    `sum_closedChamberAngleSum`, `sum_openChamberAngleSum`, `legFactor`, `legFactor_conformal`,
    `legFactor_add`, `legFactor_linearIsometry`, `legFactor_smul`, `legFactor_inversion`,
    `legFactor_cycAction`, `triangleFactor_mul_legFactor_three_eq_conformalIntegral`.

## Formalization Notes

* `Arxiv_1.tex` (`arXiv:2507.01904v2`), Section 3.1:
  - In lines 616–618, the closed chamber $\bar{\mathbb{C}}_n^{(k)}$ contains $L_n^{(k)} + 2$
    vertices, so $|\mathbf{a}_{i,j}| = \frac{D}{2\pi}(2\pi + \pi L_n^{(k)} - \mathcal{A}_n^{(k)})$
    and $|\mathbf{a}_{i,j}|' = \frac{D}{2\pi}(-\pi - \pi L_n^{(k)} + \mathcal{A}_n^{(k)})$
    rather than $\frac{D}{2\pi}(\pi + \pi L_n^{(k)} - \mathcal{A}_n^{(k)})$ and
    $\frac{D}{2\pi}(-\pi L_n^{(k)} + \mathcal{A}_n^{(k)})$.
  - On line 620, $\mathcal{A}_n^{(i)} + \mathcal{A}_n^{(j)} + \mathcal{A}_n^{(k)} =
    (n - 2)\pi + (\alpha_i + \alpha_j + \alpha_k)$, whereas
    $(n - 2)\pi - (\alpha_i + \alpha_j + \alpha_k)$ is the open-chamber angle sum.
-/

public section

namespace Papers.arxiv_2507_01904

open Module

/-! ### 1. Conformal Polygon Angles, Convex Hull, and Carathéodory Decomposition -/

section PolygonAndCaratheodory

/-- Conformal polygon interior angle $\alpha_i = \frac{2\pi}{D}(\frac{D}{2} - a_i)$ associated
with propagator exponent $a_i$ in $D$ dimensions. -/
noncomputable def polygonAngle (D : ℝ) (a_i : ℝ) : ℝ :=
  (2 * Real.pi / D) * (D / 2 - a_i)

/-- Definitional unfolding of `polygonAngle`. -/
theorem polygonAngle_def (D : ℝ) :
    polygonAngle D = fun a_i ↦ (2 * Real.pi / D) * (D / 2 - a_i) := by
  with_unfolding_all rfl

@[simp]
theorem polygonAngle_apply (D a_i : ℝ) :
    polygonAngle D a_i = (2 * Real.pi / D) * (D / 2 - a_i) := by
  with_unfolding_all rfl

/-- Expression of `polygonAngle` in terms of `dualWeight`. -/
theorem polygonAngle_eq_dualWeight (D a_i : ℝ) :
    polygonAngle D a_i = (2 * Real.pi / D) * dualWeight D a_i := by
  rw [polygonAngle_apply, dualWeight_apply]

/-- Linear form $\alpha_i = \pi - \frac{2\pi}{D} a_i$ of `polygonAngle` when $D \ne 0$. -/
theorem polygonAngle_eq_pi_sub {D : ℝ} (hD : D ≠ 0) (a_i : ℝ) :
    polygonAngle D a_i = Real.pi - (2 * Real.pi / D) * a_i := by
  rw [polygonAngle_apply]; field_simp

/-- Sum of polygon angles over all $n$ vertices equals $(n - 2)\pi$ for nonzero $D$ satisfying
$\sum_i a_i = D$. -/
theorem sum_polygonAngle_eq_of_sum {n : ℕ} {D : ℝ} (hD : D ≠ 0) {a : Fin n → ℝ}
    (ha : ∑ i : Fin n, a i = D) :
    ∑ i : Fin n, polygonAngle D (a i) = ((n : ℝ) - 2) * Real.pi := by
  simp_rw [polygonAngle_eq_pi_sub hD, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ha]
  field_simp

/-- Sum of polygon angles $\sum_{i=0}^{n-1} \alpha_i = (n - 2)\pi$ under `IsConformalWeights`
when $D \ne 0$. -/
theorem sum_polygonAngle_eq {D n : ℕ} (hD : D ≠ 0) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) :
    ∑ i : Fin n, polygonAngle (D : ℝ) (a i) = ((n : ℝ) - 2) * Real.pi :=
  sum_polygonAngle_eq_of_sum (Nat.cast_ne_zero.mpr hD) ((isConformalWeights_iff a).mp ha)

/-- For unit weights $a_i = 1$, conformality $\sum_{i=0}^{n-1} 1 = D$ forces $D = n$. -/
theorem eq_of_isConformalWeights_const_one {D n : ℕ}
    (ha : IsConformalWeights (D := D) (fun _ : Fin n ↦ (1 : ℝ))) : D = n := by
  have h := (isConformalWeights_iff _).mp ha
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  exact Nat.cast_injective h.symm

/-- Nonparametric specialization ($a_i = 1$): for $0 < n$, conformality forces $D = n$ and
every polygon angle equals $\pi (n - 2) / n$. -/
theorem polygonAngle_nonparametric {D n : ℕ} (hn : 0 < n)
    (ha : IsConformalWeights (D := D) (fun _ : Fin n ↦ (1 : ℝ))) :
    D = n ∧ polygonAngle (D : ℝ) 1 = Real.pi * ((n : ℝ) - 2) / n := by
  have hDn : D = n := eq_of_isConformalWeights_const_one ha
  refine ⟨hDn, ?_⟩
  rw [hDn, polygonAngle_apply]
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

/-- Planar convex polygon $P_n \subset \mathbb{R}^2$ spanned by $v : \mathrm{Fin}\,n \to
\mathbb{R}^2$. -/
noncomputable def convexPolygon {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (Set.range v)

/-- Definitional unfolding of `convexPolygon`. -/
theorem convexPolygon_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2)) :
    convexPolygon v = convexHull ℝ (Set.range v) := by
  with_unfolding_all rfl

@[simp]
theorem mem_convexPolygon_iff {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ convexPolygon v ↔ p ∈ convexHull ℝ (Set.range v) := by
  rw [convexPolygon_def]

/-- Basis triangle $\triangle_n^{\langle ijk \rangle} \subset \mathbb{R}^2$ spanned by
$v(i), v(j), v(k)$. -/
noncomputable def basisTriangle {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : OrderedTriple n) : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ ({v t.i, v t.j, v t.k} : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `basisTriangle`. -/
theorem basisTriangle_def {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : OrderedTriple n) :
    basisTriangle v t =
      convexHull ℝ ({v t.i, v t.j, v t.k} : Set (EuclideanSpace ℝ (Fin 2))) := by
  with_unfolding_all rfl

@[simp]
theorem mem_basisTriangle_iff {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : OrderedTriple n) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ basisTriangle v t ↔
      p ∈ convexHull ℝ ({v t.i, v t.j, v t.k} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [basisTriangle_def]

/-- Every basis triangle $\triangle_n^{\langle ijk \rangle}$ is contained in `convexPolygon v`.
-/
theorem basisTriangle_subset_convexPolygon {n : ℕ} (v : Fin n → EuclideanSpace ℝ (Fin 2))
    (t : OrderedTriple n) : basisTriangle v t ⊆ convexPolygon v := by
  rw [basisTriangle_def, convexPolygon_def]
  refine convexHull_mono fun y hy ↦ ?_
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl <;> exact Set.mem_range_self _

/-- Carathéodory triangle decomposition: for $3 \le n$ and any $v$, `convexPolygon v` is the
union of all inscribed basis triangles `basisTriangle v t`. -/
theorem convexPolygon_eq_iUnion_basisTriangle {n : ℕ} (hn : 3 ≤ n)
    (v : Fin n → EuclideanSpace ℝ (Fin 2)) :
    convexPolygon v = ⋃ t : OrderedTriple n, basisTriangle v t := by
  classical
  refine Set.Subset.antisymm ?_ (Set.iUnion_subset (basisTriangle_subset_convexPolygon v))
  intro x hx
  rw [convexPolygon_def, convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨s, hsv, hs_indep, hxs⟩ := hx
  have hs_card : s.card ≤ 3 := by
    have hcard := hs_indep.card_le_finrank_succ
    rw [Fintype.card_coe] at hcard
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : s → EuclideanSpace ℝ (Fin 2)))) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at hle
    exact hcard.trans (Nat.add_le_add_right hle 1)
  have hpre_ex : ∀ y : s, ∃ idx : Fin n, v idx = y.1 := fun y ↦ hsv y.2
  let pre : Finset (Fin n) := s.attach.image fun y ↦ Classical.choose (hpre_ex y)
  have hpre_card : pre.card ≤ 3 := (Finset.card_image_le.trans (by simp)).trans hs_card
  obtain ⟨u, hpre_u, _, hu_card⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ pre) hpre_card (by simpa using hn)
  let t : OrderedTriple n := OrderedTriple.ofFinset u hu_card
  refine Set.mem_iUnion.mpr ⟨t, ?_⟩
  rw [mem_basisTriangle_iff]
  refine convexHull_mono (fun y hy ↦ ?_) hxs
  let idx := Classical.choose (hpre_ex ⟨y, hy⟩)
  have hidx : v idx = y := Classical.choose_spec (hpre_ex ⟨y, hy⟩)
  have hidx_t : idx ∈ t.toFinset := by
    rw [OrderedTriple.toFinset_ofFinset]
    exact hpre_u (Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩)
  rw [OrderedTriple.mem_toFinset] at hidx_t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hidx_t with h_eq | h_eq | h_eq <;> rw [← h_eq, hidx] <;> simp

/-- Vertices of the standard regular convex $n$-gon inscribed on the unit circle in
$\mathbb{R}^2$. -/
noncomputable def regularPolygonVertices (n : ℕ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / n), Real.sin (2 * Real.pi * (i : ℝ) / n)]

/-- Definitional unfolding of `regularPolygonVertices`. -/
theorem regularPolygonVertices_def (n : ℕ) :
    regularPolygonVertices n = fun i : Fin n ↦
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * (i : ℝ) / n),
        Real.sin (2 * Real.pi * (i : ℝ) / n)] := by
  with_unfolding_all rfl

@[simp]
theorem regularPolygonVertices_apply_zero (n : ℕ) (i : Fin n) :
    regularPolygonVertices n i 0 = Real.cos (2 * Real.pi * (i : ℝ) / n) := by
  with_unfolding_all rfl

@[simp]
theorem regularPolygonVertices_apply_one (n : ℕ) (i : Fin n) :
    regularPolygonVertices n i 1 = Real.sin (2 * Real.pi * (i : ℝ) / n) := by
  with_unfolding_all rfl

/-- Every vertex of `regularPolygonVertices n` lies on the unit circle. -/
theorem regularPolygonVertices_norm (n : ℕ) (i : Fin n) :
    ‖regularPolygonVertices n i‖ = 1 := by
  have hsq : ‖regularPolygonVertices n i‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      regularPolygonVertices_apply_zero, regularPolygonVertices_apply_one,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (regularPolygonVertices n i)]

private theorem inner_regularPolygonVertices (n : ℕ) (i j : Fin n) :
    inner ℝ (regularPolygonVertices n i) (regularPolygonVertices n j) =
      Real.cos (2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, regularPolygonVertices_apply_zero,
    regularPolygonVertices_apply_one, regularPolygonVertices_apply_zero,
    regularPolygonVertices_apply_one, Real.cos_sub]
  simp [mul_comm]

/-- Injectivity of `regularPolygonVertices n` for every $n$. -/
theorem regularPolygonVertices_injective (n : ℕ) :
    Function.Injective (regularPolygonVertices n) := by
  intro i j hij
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr i.pos
  have hcos : Real.cos (2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n) = 1 := by
    rw [← inner_regularPolygonVertices, hij, real_inner_self_eq_norm_sq,
      regularPolygonVertices_norm, one_pow]
  have hi_lt : (i : ℝ) < n := Nat.cast_lt.mpr i.isLt
  have hj_lt : (j : ℝ) < n := Nat.cast_lt.mpr j.isLt
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hθ : 2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n =
      2 * Real.pi * (((i : ℝ) - j) / n) := by ring
  have hlow : -(2 * Real.pi) < 2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n := by
    have : -1 < ((i : ℝ) - j) / n := by rw [lt_div_iff₀ hn_pos]; linarith
    rw [hθ]; nlinarith [Real.two_pi_pos]
  have hhigh : 2 * Real.pi * (i : ℝ) / n - 2 * Real.pi * (j : ℝ) / n < 2 * Real.pi := by
    have : ((i : ℝ) - j) / n < 1 := by rw [div_lt_iff₀ hn_pos]; linarith
    rw [hθ]; nlinarith [Real.two_pi_pos]
  have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hlow hhigh).mp hcos
  rw [hθ] at hzero
  have hdiv : ((i : ℝ) - j) / n = 0 := (mul_eq_zero.mp hzero).resolve_left Real.two_pi_pos.ne'
  exact Fin.ext (Nat.cast_injective (sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right
    hn_pos.ne')))

private theorem affineIndependent_of_unit_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : Fin 3 → E} (hp_norm : ∀ r, ‖p r‖ = 1)
    (hp_inj : Function.Injective p) : AffineIndependent ℝ p := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0, Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
  rw [huniv, Finset.sum_pair (by decide)] at hg
  set c₁ := g ⟨1, by decide⟩; set c₂ := g ⟨2, by decide⟩
  have hcomb : (c₁ + c₂) • p 0 = c₁ • p 1 + c₂ • p 2 := by
    have h0 : (c₁ + c₂) • p 0 - (c₁ • p 1 + c₂ • p 2) =
        -(c₁ • (p 1 -ᵥ p 0) + c₂ • (p 2 -ᵥ p 0)) := by simp only [vsub_eq_sub]; module
    rw [hg, neg_zero] at h0; exact sub_eq_zero.mp h0
  have hc : c₁ = 0 ∧ c₂ = 0 := by
    by_cases hsum : c₁ + c₂ = 0
    · have hc2 : c₂ = -c₁ := eq_neg_of_add_eq_zero_right hsum
      have hdiff : c₁ • (p 1 - p 2) = 0 := by
        calc c₁ • (p 1 - p 2) = c₁ • p 1 + c₂ • p 2 := by rw [hc2]; module
          _ = (c₁ + c₂) • p 0 := hcomb.symm
          _ = 0 := by rw [hsum, zero_smul]
      have hc1 : c₁ = 0 := (smul_eq_zero.mp hdiff).resolve_right
        (sub_ne_zero.mpr (hp_inj.ne (by decide)))
      exact ⟨hc1, by simp [hc2, hc1]⟩
    · let t : ℝ := c₂ / (c₁ + c₂)
      have hp0_eq : p 0 = (1 - t) • p 1 + t • p 2 := by
        have ht1 : 1 - t = c₁ / (c₁ + c₂) := by dsimp [t]; field_simp; ring
        rw [ht1]; dsimp [t]
        have h := congrArg ((c₁ + c₂)⁻¹ • ·) hcomb
        rw [smul_smul, inv_mul_cancel₀ hsum, one_smul, smul_add, smul_smul, smul_smul] at h
        simpa [div_eq_inv_mul] using h
      have hsq : ∀ r, ‖p r‖ ^ 2 = 1 := fun r ↦ by rw [hp_norm, one_pow]
      have hexp : ‖(1 - t) • p 1 + t • p 2‖ ^ 2 =
          (1 - t) ^ 2 + t ^ 2 + 2 * t * (1 - t) * inner ℝ (p 1) (p 2) := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, hsq 1, hsq 2, mul_one, mul_one,
          real_inner_smul_left, real_inner_smul_right]; ring
      rw [← hp0_eq, hsq 0] at hexp
      have h12 : 0 < 1 - inner ℝ (p 1) (p 2) := by
        have hpos : 0 < ‖p 1 - p 2‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp_inj.ne (by decide))))
        rw [norm_sub_sq_real, hsq 1, hsq 2] at hpos; linarith
      have hprod : t * (1 - t) * (1 - inner ℝ (p 1) (p 2)) = 0 := by linarith
      rcases (mul_eq_zero.mp hprod).resolve_right h12.ne' |> mul_eq_zero.mp with ht0 | ht1
      · exact absurd (by rw [hp0_eq, ht0, sub_zero, one_smul, zero_smul, add_zero] : p 0 = p 1)
          (hp_inj.ne (by decide))
      · exact absurd (by rw [hp0_eq, show t = 1 by linarith, sub_self, zero_smul, zero_add,
          one_smul] : p 0 = p 2) (hp_inj.ne (by decide))
  rintro ⟨r, hr⟩
  fin_cases r <;> first | exact absurd rfl hr | exact hc.1 | exact hc.2

/-- Every basis triangle of `regularPolygonVertices n` is affinely independent (hence
non-degenerate). -/
theorem regularPolygonVertices_affineIndependent_triple {n : ℕ} (t : OrderedTriple n) :
    AffineIndependent ℝ
      ![regularPolygonVertices n t.i, regularPolygonVertices n t.j,
        regularPolygonVertices n t.k] := by
  refine affineIndependent_of_unit_sphere
      (fun r ↦ by fin_cases r <;> exact regularPolygonVertices_norm n _) ?_
  intro r₁ r₂ h
  have hinj := regularPolygonVertices_injective n
  fin_cases r₁ <;> fin_cases r₂ <;> first
    | rfl | exact absurd (hinj h) t.hij.ne | exact absurd (hinj h) t.hij.ne.symm
    | exact absurd (hinj h) t.hik.ne | exact absurd (hinj h) t.hik.ne.symm
    | exact absurd (hinj h) t.hjk.ne | exact absurd (hinj h) t.hjk.ne.symm

/-- Every basis triangle of `regularPolygonVertices n` is non-collinear. -/
theorem regularPolygonVertices_not_collinear_triple {n : ℕ} (t : OrderedTriple n) :
    ¬ Collinear ℝ ({regularPolygonVertices n t.i, regularPolygonVertices n t.j,
        regularPolygonVertices n t.k} : Set (EuclideanSpace ℝ (Fin 2))) :=
  (affineIndependent_iff_not_collinear_set (k := ℝ)).mp
    (regularPolygonVertices_affineIndependent_triple t)

/-- For $3 \le n$, `regularPolygonVertices n` affinely spans the entire plane $\mathbb{R}^2$. -/
theorem regularPolygonVertices_affineSpan_eq_top {n : ℕ} (hn : 3 ≤ n) :
    affineSpan ℝ (Set.range (regularPolygonVertices n)) = ⊤ := by
  let t₀ : OrderedTriple n :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp [Fin.lt_def], by simp [Fin.lt_def]⟩
  have htop : affineSpan ℝ (Set.range ![regularPolygonVertices n t₀.i,
      regularPolygonVertices n t₀.j, regularPolygonVertices n t₀.k]) = ⊤ := by
    have hind := regularPolygonVertices_affineIndependent_triple t₀
    rw [hind.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  refine top_le_iff.mp (htop ▸ affineSpan_mono ℝ ?_)
  rintro y ⟨r, rfl⟩; fin_cases r <;> exact Set.mem_range_self _

/-- Strict convex position: no vertex of `regularPolygonVertices n` lies in the convex hull of
the remaining vertices. -/
theorem regularPolygonVertices_notMem_convexHull_ne {n : ℕ} (i : Fin n) :
    regularPolygonVertices n i ∉
      convexHull ℝ (regularPolygonVertices n '' {j : Fin n | j ≠ i}) := by
  classical
  let s : Finset (Fin n) := Finset.univ.erase i
  have himg : regularPolygonVertices n '' {j : Fin n | j ≠ i} =
      ((s.image (regularPolygonVertices n) : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by ext y; simp [s]
  rw [himg, Finset.convexHull_eq]
  rintro ⟨w, hw_nonneg, hw_sum, hcenter⟩
  rw [Finset.centerMass_eq_of_sum_1 _ id hw_sum] at hcenter
  have h1 : ∑ y ∈ s.image (regularPolygonVertices n),
      w y * inner ℝ (regularPolygonVertices n i) y = 1 := by
    have h2 := congrArg (inner ℝ (regularPolygonVertices n i)) hcenter
    rw [real_inner_self_eq_norm_sq, regularPolygonVertices_norm, one_pow, inner_sum] at h2
    simpa [id, real_inner_smul_right] using h2
  have hsum_inner : ∑ y ∈ s.image (regularPolygonVertices n),
      w y * (1 - inner ℝ (regularPolygonVertices n i) y) = 0 := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hw_sum, h1, sub_self]
  have hpos_of : ∀ y ∈ s.image (regularPolygonVertices n),
      0 < 1 - inner ℝ (regularPolygonVertices n i) y := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hne : regularPolygonVertices n i ≠ regularPolygonVertices n j :=
      (regularPolygonVertices_injective n).ne (Finset.ne_of_mem_erase hj).symm
    have hsq : 0 < ‖regularPolygonVertices n i - regularPolygonVertices n j‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    rw [norm_sub_sq_real, regularPolygonVertices_norm, regularPolygonVertices_norm] at hsq
    linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
    mul_nonneg (hw_nonneg y hy) (hpos_of y hy).le).mp hsum_inner
  have : ∑ y ∈ s.image (regularPolygonVertices n), w y = 0 := Finset.sum_eq_zero fun y hy ↦
    (mul_eq_zero.mp (hzero y hy)).resolve_right (hpos_of y hy).ne'
  linarith

/-- Carathéodory triangle decomposition specialized to `regularPolygonVertices n` for $3 \le n$.
-/
theorem convexPolygon_regularPolygon_eq_iUnion {n : ℕ} (hn : 3 ≤ n) :
    convexPolygon (regularPolygonVertices n) =
      ⋃ t : OrderedTriple n, basisTriangle (regularPolygonVertices n) t :=
  convexPolygon_eq_iUnion_basisTriangle hn (regularPolygonVertices n)

end PolygonAndCaratheodory

/-! ### 2. Open and Closed Chambers, Balance Relation, and Angle-Chamber Formulas -/

section Chambers

private theorem val_sub_fin_eq {n : ℕ} (a b : Fin n) :
    ((a - b : Fin n) : ℕ) =
      if (b : ℕ) ≤ (a : ℕ) then (a : ℕ) - (b : ℕ) else (a : ℕ) + n - (b : ℕ) := by
  have ha := a.isLt; have hb := b.isLt
  have h := Fin.intCast_val_sub_eq_sub_add_ite a b
  split_ifs with hba
  · have hle : b ≤ a := hba; simp only [hle, ↓reduceIte] at h; omega
  · have hlt : ¬ b ≤ a := fun hle ↦ hba (hle : (b : ℕ) ≤ (a : ℕ))
    simp only [hlt, ↓reduceIte] at h; omega

private theorem val_sub_fin_of_le {n : ℕ} {a b : Fin n} (h : b ≤ a) :
    ((a - b : Fin n) : ℕ) = (a : ℕ) - (b : ℕ) := by
  rw [val_sub_fin_eq]; split_ifs with hle <;> [rfl; exact absurd (h : (b : ℕ) ≤ (a : ℕ)) hle]

private theorem val_sub_fin_of_lt {n : ℕ} {a b : Fin n} (h : a < b) :
    ((a - b : Fin n) : ℕ) = (a : ℕ) + n - (b : ℕ) := by
  rw [val_sub_fin_eq]; split_ifs with hle <;> [exact absurd (hle : b ≤ a) (not_le.mpr h); rfl]

/-- Open cyclic arc `(a, b)_{\mathrm{cyc}} \subset \mathrm{Fin}\,n` of vertices strictly between
`a` and `b` in cyclic order. -/
def cycArcOpen {n : ℕ} (a b : Fin n) : Finset (Fin n) :=
  cycArcClosed a b \ {a, b}

/-- Definitional unfolding of `cycArcOpen`. -/
theorem cycArcOpen_def {n : ℕ} (a b : Fin n) :
    cycArcOpen a b = cycArcClosed a b \ {a, b} := by
  with_unfolding_all rfl

/-- Membership in `cycArcOpen a b` in terms of membership in `cycArcClosed a b`. -/
theorem mem_cycArcOpen_iff_mem_cycArcClosed {n : ℕ} (a b x : Fin n) :
    x ∈ cycArcOpen a b ↔ x ∈ cycArcClosed a b ∧ x ≠ a ∧ x ≠ b := by
  rw [cycArcOpen_def, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  tauto

@[simp]
theorem mem_cycArcOpen_iff {n : ℕ} (a b x : Fin n) :
    x ∈ cycArcOpen a b ↔
      0 < (x - a : Fin n).val ∧ (x - a : Fin n).val < (b - a : Fin n).val := by
  have : NeZero n := x.neZero
  rw [mem_cycArcOpen_iff_mem_cycArcClosed, mem_cycArcClosed_iff]
  have hxa : (x - a : Fin n).val = 0 ↔ x = a :=
    ⟨fun h ↦ sub_eq_zero.mp (Fin.ext h), by rintro rfl; simp⟩
  have hxb : (x - a : Fin n).val = (b - a : Fin n).val ↔ x = b :=
    ⟨fun h ↦ sub_left_injective (Fin.ext h), by rintro rfl; rfl⟩
  exact ⟨fun ⟨hle, ha, hb⟩ ↦
      ⟨Nat.pos_of_ne_zero (mt hxa.mp ha), lt_of_le_of_ne hle (mt hxb.mp hb)⟩,
    fun ⟨hp, hlt⟩ ↦ ⟨hlt.le, mt hxa.mpr hp.ne', mt hxb.mpr hlt.ne⟩⟩

@[simp]
theorem cycArcOpen_self {n : ℕ} (a : Fin n) : cycArcOpen a a = ∅ := by
  have : NeZero n := a.neZero
  ext x; simp

/-- Left endpoint exclusion from `cycArcOpen a b`. -/
theorem left_notMem_cycArcOpen {n : ℕ} (a b : Fin n) : a ∉ cycArcOpen a b := by
  have : NeZero n := a.neZero
  simp

/-- Right endpoint exclusion from `cycArcOpen a b`. -/
theorem right_notMem_cycArcOpen {n : ℕ} (a b : Fin n) : b ∉ cycArcOpen a b := by
  simp

@[simp]
theorem cycArcOpen_cycShift_pow {n : ℕ} (m : ℕ) (a b : Fin n) :
    cycArcOpen ((cycShift n ^ m) a) ((cycShift n ^ m) b) =
      (cycArcOpen a b).image (cycShift n ^ m) := by
  rw [cycArcOpen_def, cycArcOpen_def, cycArcClosed_cycShift_pow]
  have hinj := (cycShift n ^ m).injective
  ext y
  simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hne⟩
    refine ⟨x, ⟨hx, fun h ↦ hne ?_⟩, rfl⟩
    rcases h with rfl | rfl <;> simp
  · rintro ⟨x, ⟨hx, hne⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, fun h ↦ hne ?_⟩
    rcases h with h | h <;> [exact Or.inl (hinj h); exact Or.inr (hinj h)]

/-- When `a ≠ b`, inserting `a` and `b` into `cycArcOpen a b` yields `cycArcClosed a b`. -/
theorem insert_insert_cycArcOpen {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    insert a (insert b (cycArcOpen a b)) = cycArcClosed a b := by
  have : NeZero n := a.neZero
  ext x
  simp only [Finset.mem_insert, mem_cycArcOpen_iff_mem_cycArcClosed]
  constructor
  · rintro (rfl | rfl | ⟨hx, _⟩) <;> [exact (mem_cycArcClosed_iff _ _ _).mpr (by simp);
      exact (mem_cycArcClosed_iff _ _ _).mpr le_rfl; exact hx]
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · by_cases hxb : x = b <;> [exact Or.inr (Or.inl hxb); exact Or.inr (Or.inr ⟨hx, hxa, hxb⟩)]

/-- Decomposition of a cyclic interval sum over distinct endpoints into endpoint weights plus the
open arc sum. -/
theorem cycIntervalSum_eq_add_sum_cycArcOpen {n : ℕ} (a : Fin n → ℝ) {u v : Fin n}
    (huv : u ≠ v) :
    cycIntervalSum a u v = a u + a v + ∑ l ∈ cycArcOpen u v, a l := by
  have : NeZero n := u.neZero
  rw [cycIntervalSum_def, ← insert_insert_cycArcOpen huv, Finset.sum_insert (by simp [huv]),
    Finset.sum_insert (right_notMem_cycArcOpen u v)]
  ring

private theorem mem_cycArcClosed_of_lt {n : ℕ} {u v x : Fin n} (huv : u < v) :
    x ∈ cycArcClosed u v ↔ u ≤ x ∧ x ≤ v := by
  rw [cycArcClosed_of_le huv.le, Finset.mem_Icc]

private theorem mem_cycArcClosed_of_gt {n : ℕ} {u v x : Fin n} (hvu : v < u) :
    x ∈ cycArcClosed u v ↔ u ≤ x ∨ x ≤ v := by
  rw [cycArcClosed_of_lt hvu, Finset.mem_union, Finset.mem_Ici, Finset.mem_Iic]

private theorem mem_cycArcOpen_of_lt {n : ℕ} {u v x : Fin n} (huv : u < v) :
    x ∈ cycArcOpen u v ↔ u < x ∧ x < v := by
  rw [mem_cycArcOpen_iff_mem_cycArcClosed, mem_cycArcClosed_of_lt huv]
  exact ⟨fun ⟨⟨h1, h2⟩, ha, hb⟩ ↦ ⟨lt_of_le_of_ne h1 (Ne.symm ha), lt_of_le_of_ne h2 hb⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2.le⟩, h1.ne', h2.ne⟩⟩

private theorem mem_cycArcOpen_of_gt {n : ℕ} {u v x : Fin n} (hvu : v < u) :
    x ∈ cycArcOpen u v ↔ u < x ∨ x < v := by
  rw [mem_cycArcOpen_iff_mem_cycArcClosed, mem_cycArcClosed_of_gt hvu]
  refine ⟨fun ⟨h, ha, hb⟩ ↦ h.elim (fun h1 ↦ Or.inl (lt_of_le_of_ne h1 (Ne.symm ha)))
      (fun h2 ↦ Or.inr (lt_of_le_of_ne h2 hb)), ?_⟩
  rintro (h1 | h2)
  · exact ⟨Or.inl h1.le, h1.ne', (hvu.trans h1).ne'⟩
  · exact ⟨Or.inr h2.le, (h2.trans hvu).ne, h2.ne⟩

/-- Open chamber $\mathbb{C}_n^{(s)}$ opposite the $s$-th vertex of `t` ($s = 0$ opposite `t.i`,
$s = 1$ opposite `t.j`, $s = 2$ opposite `t.k`). -/
def openChamber {n : ℕ} (t : OrderedTriple n) (s : Fin 3) : Finset (Fin n) :=
  if s = 0 then cycArcOpen t.j t.k
  else if s = 1 then cycArcOpen t.k t.i
  else cycArcOpen t.i t.j

/-- Definitional unfolding of `openChamber`. -/
theorem openChamber_def {n : ℕ} (t : OrderedTriple n) :
    openChamber t = fun s ↦
      if s = 0 then cycArcOpen t.j t.k
      else if s = 1 then cycArcOpen t.k t.i
      else cycArcOpen t.i t.j := by
  with_unfolding_all rfl

@[simp]
theorem openChamber_zero {n : ℕ} (t : OrderedTriple n) :
    openChamber t 0 = cycArcOpen t.j t.k := by
  rw [openChamber_def]; simp

@[simp]
theorem openChamber_one {n : ℕ} (t : OrderedTriple n) :
    openChamber t 1 = cycArcOpen t.k t.i := by
  rw [openChamber_def]; simp

@[simp]
theorem openChamber_two {n : ℕ} (t : OrderedTriple n) :
    openChamber t 2 = cycArcOpen t.i t.j := by
  rw [openChamber_def]; simp

/-- Closed chamber $\bar{\mathbb{C}}_n^{(s)}$ opposite the $s$-th vertex of `t`. -/
def closedChamber {n : ℕ} (t : OrderedTriple n) (s : Fin 3) : Finset (Fin n) :=
  if s = 0 then cycArcClosed t.j t.k
  else if s = 1 then cycArcClosed t.k t.i
  else cycArcClosed t.i t.j

/-- Definitional unfolding of `closedChamber`. -/
theorem closedChamber_def {n : ℕ} (t : OrderedTriple n) :
    closedChamber t = fun s ↦
      if s = 0 then cycArcClosed t.j t.k
      else if s = 1 then cycArcClosed t.k t.i
      else cycArcClosed t.i t.j := by
  with_unfolding_all rfl

@[simp]
theorem closedChamber_zero {n : ℕ} (t : OrderedTriple n) :
    closedChamber t 0 = cycArcClosed t.j t.k := by
  rw [closedChamber_def]; simp

@[simp]
theorem closedChamber_one {n : ℕ} (t : OrderedTriple n) :
    closedChamber t 1 = cycArcClosed t.k t.i := by
  rw [closedChamber_def]; simp

@[simp]
theorem closedChamber_two {n : ℕ} (t : OrderedTriple n) :
    closedChamber t 2 = cycArcClosed t.i t.j := by
  rw [closedChamber_def]; simp

/-- Vertex-indexed open chamber $\mathbb{C}_n^{(v)}$ opposite vertex $v \in \{i, j, k\}$ (empty
otherwise). -/
def openChamberAt {n : ℕ} (t : OrderedTriple n) (v : Fin n) : Finset (Fin n) :=
  if v = t.i then cycArcOpen t.j t.k
  else if v = t.j then cycArcOpen t.k t.i
  else if v = t.k then cycArcOpen t.i t.j
  else ∅

/-- Definitional unfolding of `openChamberAt`. -/
theorem openChamberAt_def {n : ℕ} (t : OrderedTriple n) :
    openChamberAt t = fun v ↦
      if v = t.i then cycArcOpen t.j t.k
      else if v = t.j then cycArcOpen t.k t.i
      else if v = t.k then cycArcOpen t.i t.j
      else ∅ := by
  with_unfolding_all rfl

@[simp]
theorem openChamberAt_i {n : ℕ} (t : OrderedTriple n) :
    openChamberAt t t.i = cycArcOpen t.j t.k := by
  rw [openChamberAt_def]; simp

@[simp]
theorem openChamberAt_j {n : ℕ} (t : OrderedTriple n) :
    openChamberAt t t.j = cycArcOpen t.k t.i := by
  rw [openChamberAt_def]; simp [t.hij.ne.symm]

@[simp]
theorem openChamberAt_k {n : ℕ} (t : OrderedTriple n) :
    openChamberAt t t.k = cycArcOpen t.i t.j := by
  rw [openChamberAt_def]; simp [t.hik.ne.symm, t.hjk.ne.symm]

/-- Off the triple vertices, `openChamberAt t v` is empty. -/
theorem openChamberAt_of_notMem {n : ℕ} {t : OrderedTriple n} {v : Fin n}
    (hv : v ∉ t.toFinset) : openChamberAt t v = ∅ := by
  rw [OrderedTriple.mem_toFinset] at hv; push Not at hv
  rw [openChamberAt_def]; simp [hv.1, hv.2.1, hv.2.2]

/-- Vertex-indexed closed chamber $\bar{\mathbb{C}}_n^{(v)}$ opposite vertex $v \in \{i, j, k\}$
(empty otherwise). -/
def closedChamberAt {n : ℕ} (t : OrderedTriple n) (v : Fin n) : Finset (Fin n) :=
  if v = t.i then cycArcClosed t.j t.k
  else if v = t.j then cycArcClosed t.k t.i
  else if v = t.k then cycArcClosed t.i t.j
  else ∅

/-- Definitional unfolding of `closedChamberAt`. -/
theorem closedChamberAt_def {n : ℕ} (t : OrderedTriple n) :
    closedChamberAt t = fun v ↦
      if v = t.i then cycArcClosed t.j t.k
      else if v = t.j then cycArcClosed t.k t.i
      else if v = t.k then cycArcClosed t.i t.j
      else ∅ := by
  with_unfolding_all rfl

@[simp]
theorem closedChamberAt_i {n : ℕ} (t : OrderedTriple n) :
    closedChamberAt t t.i = cycArcClosed t.j t.k := by
  rw [closedChamberAt_def]; simp

@[simp]
theorem closedChamberAt_j {n : ℕ} (t : OrderedTriple n) :
    closedChamberAt t t.j = cycArcClosed t.k t.i := by
  rw [closedChamberAt_def]; simp [t.hij.ne.symm]

@[simp]
theorem closedChamberAt_k {n : ℕ} (t : OrderedTriple n) :
    closedChamberAt t t.k = cycArcClosed t.i t.j := by
  rw [closedChamberAt_def]; simp [t.hik.ne.symm, t.hjk.ne.symm]

/-- Off the triple vertices, `closedChamberAt t v` is empty. -/
theorem closedChamberAt_of_notMem {n : ℕ} {t : OrderedTriple n} {v : Fin n}
    (hv : v ∉ t.toFinset) : closedChamberAt t v = ∅ := by
  rw [OrderedTriple.mem_toFinset] at hv; push Not at hv
  rw [closedChamberAt_def]; simp [hv.1, hv.2.1, hv.2.2]

private theorem cycOrder_of_lt_lt {n : ℕ} {x y z : Fin n} (hxy : x < y) (hyz : y < z) :
    ((y - x : Fin n) : ℕ) < ((z - x : Fin n) : ℕ) ∧
      ((z - y : Fin n) : ℕ) < ((x - y : Fin n) : ℕ) ∧
      ((x - z : Fin n) : ℕ) < ((y - z : Fin n) : ℕ) := by
  have hxz := hxy.trans hyz; have h1 : (x : ℕ) < (y : ℕ) := hxy
  have h2 : (y : ℕ) < (z : ℕ) := hyz; have hzn := z.isLt
  exact ⟨by rw [val_sub_fin_of_le hxy.le, val_sub_fin_of_le hxz.le]; omega,
    by rw [val_sub_fin_of_le hyz.le, val_sub_fin_of_lt hxy]; omega,
    by rw [val_sub_fin_of_lt hxz, val_sub_fin_of_lt hyz]; omega⟩

private theorem cycAction_cases {n : ℕ} (m : ℕ) (t : OrderedTriple n) :
    let g := cycShift n ^ m; let s := cycAction m t
    (s.i = g t.i ∧ s.j = g t.j ∧ s.k = g t.k) ∨
      (s.i = g t.j ∧ s.j = g t.k ∧ s.k = g t.i) ∨
      (s.i = g t.k ∧ s.j = g t.i ∧ s.k = g t.j) := by
  let g := cycShift n ^ m; have : NeZero n := t.i.neZero
  have hdiff : ∀ u v : Fin n, g u - g v = u - v := fun u v ↦ by
    simp only [g, cycShift_pow_apply]; abel
  have hgt := cycOrder_of_lt_lt t.hij t.hjk
  let s := cycAction m t; have hgs := cycOrder_of_lt_lt s.hij s.hjk
  have hmem_s : ∀ w ∈ s.toFinset, w = g t.i ∨ w = g t.j ∨ w = g t.k := fun w hw ↦ by
    rw [cycAction_toFinset, Finset.mem_image] at hw
    rcases hw with ⟨y, hy, rfl⟩; rw [OrderedTriple.mem_toFinset] at hy; tauto
  rcases hmem_s s.i (by simp) with hi | hi | hi <;>
    rcases hmem_s s.j (by simp) with hj | hj | hj <;>
    rcases hmem_s s.k (by simp) with hk | hk | hk
  all_goals first
    | exact absurd (hi.trans hj.symm) s.hij.ne | exact absurd (hi.trans hk.symm) s.hik.ne
    | exact absurd (hj.trans hk.symm) s.hjk.ne | exact Or.inl ⟨hi, hj, hk⟩
    | exact Or.inr (Or.inl ⟨hi, hj, hk⟩) | exact Or.inr (Or.inr ⟨hi, hj, hk⟩)
    | (exfalso; have h1 := hgs.1; rw [hi, hj, hk, hdiff, hdiff] at h1
       have h2 := hgt.1; have h3 := hgt.2.1; have h4 := hgt.2.2; omega)

private theorem chamberAt_cycAction_aux {n : ℕ} (arc : Fin n → Fin n → Finset (Fin n))
    (f : OrderedTriple n → Fin n → Finset (Fin n))
    (fi : ∀ s : OrderedTriple n, f s s.i = arc s.j s.k)
    (fj : ∀ s : OrderedTriple n, f s s.j = arc s.k s.i)
    (fk : ∀ s : OrderedTriple n, f s s.k = arc s.i s.j)
    (fout : ∀ s : OrderedTriple n, ∀ w, w ∉ s.toFinset → f s w = ∅)
    (harc : ∀ m a b, arc ((cycShift n ^ m) a) ((cycShift n ^ m) b) =
      (arc a b).image (⇑(cycShift n ^ m)))
    (m : ℕ) (t : OrderedTriple n) (v : Fin n) :
    f (cycAction m t) ((cycShift n ^ m) v) = (f t v).image (⇑(cycShift n ^ m)) := by
  let g := cycShift n ^ m
  by_cases hvi : v = t.i
  · subst hvi; rcases cycAction_cases m t with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
    · rw [fi, ← hi, fi, hj, hk, harc]
    · rw [fi, ← hk, fk, hi, hj, harc]
    · rw [fi, ← hj, fj, hk, hi, harc]
  · by_cases hvj : v = t.j
    · subst hvj; rcases cycAction_cases m t with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
      · rw [fj, ← hj, fj, hk, hi, harc]
      · rw [fj, ← hi, fi, hj, hk, harc]
      · rw [fj, ← hk, fk, hi, hj, harc]
    · by_cases hvk : v = t.k
      · subst hvk; rcases cycAction_cases m t with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
        · rw [fk, ← hk, fk, hi, hj, harc]
        · rw [fk, ← hj, fj, hk, hi, harc]
        · rw [fk, ← hi, fi, hj, hk, harc]
      · have hv_not : v ∉ t.toFinset := by rw [OrderedTriple.mem_toFinset]; tauto
        have hgv_not : g v ∉ (cycAction m t).toFinset := by
          rw [cycAction_toFinset, Finset.mem_image]
          rintro ⟨u, hu, hu_eq⟩; exact hv_not (g.injective hu_eq ▸ hu)
        rw [fout _ _ hv_not, fout _ _ hgv_not, Finset.image_empty]

/-- Cyclic shift equivariance of `openChamberAt`. -/
theorem openChamberAt_cycAction {n : ℕ} (m : ℕ) (t : OrderedTriple n) (v : Fin n) :
    openChamberAt (cycAction m t) ((cycShift n ^ m) v) =
      (openChamberAt t v).image (cycShift n ^ m) :=
  chamberAt_cycAction_aux cycArcOpen openChamberAt openChamberAt_i openChamberAt_j openChamberAt_k
    (fun _ _ h ↦ openChamberAt_of_notMem h) cycArcOpen_cycShift_pow m t v

/-- Cyclic shift equivariance of `closedChamberAt`. -/
theorem closedChamberAt_cycAction {n : ℕ} (m : ℕ) (t : OrderedTriple n) (v : Fin n) :
    closedChamberAt (cycAction m t) ((cycShift n ^ m) v) =
      (closedChamberAt t v).image (cycShift n ^ m) :=
  chamberAt_cycAction_aux cycArcClosed closedChamberAt closedChamberAt_i closedChamberAt_j
    closedChamberAt_k (fun _ _ h ↦ closedChamberAt_of_notMem h) cycArcClosed_cycShift_pow m t v

/-- Cardinality $L_n^{(s)} = |\mathbb{C}_n^{(s)}|$ of the $s$-th open chamber of `t`. -/
def chamberCard {n : ℕ} (t : OrderedTriple n) (s : Fin 3) : ℕ :=
  (openChamber t s).card

/-- Definitional unfolding of `chamberCard`. -/
theorem chamberCard_def {n : ℕ} (t : OrderedTriple n) :
    chamberCard t = fun s ↦ (openChamber t s).card := by
  with_unfolding_all rfl

@[simp]
theorem chamberCard_apply {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    chamberCard t s = (openChamber t s).card := by
  with_unfolding_all rfl

/-- Membership characterization of `openChamber t 0`. -/
theorem mem_openChamber_zero_iff {n : ℕ} (t : OrderedTriple n) (x : Fin n) :
    x ∈ openChamber t 0 ↔ t.j < x ∧ x < t.k := by
  rw [openChamber_zero]; exact mem_cycArcOpen_of_lt t.hjk

/-- Membership characterization of `openChamber t 1`. -/
theorem mem_openChamber_one_iff {n : ℕ} (t : OrderedTriple n) (x : Fin n) :
    x ∈ openChamber t 1 ↔ t.k < x ∨ x < t.i := by
  rw [openChamber_one]; exact mem_cycArcOpen_of_gt t.hik

/-- Membership characterization of `openChamber t 2`. -/
theorem mem_openChamber_two_iff {n : ℕ} (t : OrderedTriple n) (x : Fin n) :
    x ∈ openChamber t 2 ↔ t.i < x ∧ x < t.j := by
  rw [openChamber_two]; exact mem_cycArcOpen_of_lt t.hij

/-- Membership characterization of `closedChamber t 0`. -/
theorem mem_closedChamber_zero_iff {n : ℕ} (t : OrderedTriple n) (x : Fin n) :
    x ∈ closedChamber t 0 ↔ t.j ≤ x ∧ x ≤ t.k := by
  rw [closedChamber_zero]; exact mem_cycArcClosed_of_lt t.hjk

/-- Membership characterization of `closedChamber t 1`. -/
theorem mem_closedChamber_one_iff {n : ℕ} (t : OrderedTriple n) (x : Fin n) :
    x ∈ closedChamber t 1 ↔ t.k ≤ x ∨ x ≤ t.i := by
  rw [closedChamber_one]; exact mem_cycArcClosed_of_gt t.hik

/-- Membership characterization of `closedChamber t 2`. -/
theorem mem_closedChamber_two_iff {n : ℕ} (t : OrderedTriple n) (x : Fin n) :
    x ∈ closedChamber t 2 ↔ t.i ≤ x ∧ x ≤ t.j := by
  rw [closedChamber_two]; exact mem_cycArcClosed_of_lt t.hij

/-- Pairwise disjointness of the three open chambers of `t`. -/
theorem openChamber_pairwiseDisjoint {n : ℕ} (t : OrderedTriple n) :
    Pairwise fun a b ↦ Disjoint (openChamber t a) (openChamber t b) := by
  intro a b hab
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hij : (t.i : ℕ) < (t.j : ℕ) := t.hij; have hjk : (t.j : ℕ) < (t.k : ℕ) := t.hjk
  rcases (by fin_cases a <;> decide : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases b <;> decide : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hab
    | (rw [mem_openChamber_zero_iff] at hx₁; rw [mem_openChamber_one_iff] at hx₂)
    | (rw [mem_openChamber_zero_iff] at hx₁; rw [mem_openChamber_two_iff] at hx₂)
    | (rw [mem_openChamber_one_iff] at hx₁; rw [mem_openChamber_zero_iff] at hx₂)
    | (rw [mem_openChamber_one_iff] at hx₁; rw [mem_openChamber_two_iff] at hx₂)
    | (rw [mem_openChamber_two_iff] at hx₁; rw [mem_openChamber_zero_iff] at hx₂)
    | (rw [mem_openChamber_two_iff] at hx₁; rw [mem_openChamber_one_iff] at hx₂)
  all_goals simp only [Fin.lt_def] at hx₁ hx₂; omega

/-- Every open chamber is disjoint from the triple vertex set `{t.i, t.j, t.k}`. -/
theorem disjoint_openChamber_toFinset {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    Disjoint (openChamber t s) t.toFinset := by
  rw [Finset.disjoint_left]
  intro x hx hxt; rw [OrderedTriple.mem_toFinset] at hxt
  have hij : (t.i : ℕ) < (t.j : ℕ) := t.hij; have hjk : (t.j : ℕ) < (t.k : ℕ) := t.hjk
  rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · rw [mem_openChamber_zero_iff] at hx
    rcases hxt with rfl | rfl | rfl <;> simp only [Fin.lt_def] at hx <;> omega
  · rw [mem_openChamber_one_iff] at hx
    rcases hxt with rfl | rfl | rfl <;> simp only [Fin.lt_def] at hx <;> omega
  · rw [mem_openChamber_two_iff] at hx
    rcases hxt with rfl | rfl | rfl <;> simp only [Fin.lt_def] at hx <;> omega

/-- Full partition of `Finset.univ : Finset (Fin n)` into the three open chambers and the three
basis triangle vertices. -/
theorem openChamber_union_toFinset_eq_univ {n : ℕ} (t : OrderedTriple n) :
    openChamber t 0 ∪ openChamber t 1 ∪ openChamber t 2 ∪ t.toFinset = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_openChamber_zero_iff, mem_openChamber_one_iff,
    mem_openChamber_two_iff, OrderedTriple.mem_toFinset, Finset.mem_univ, iff_true]
  rcases lt_trichotomy x t.i with hxi | rfl | hix
  · exact Or.inl (Or.inl (Or.inr (Or.inr hxi)))
  · exact Or.inr (Or.inl rfl)
  · rcases lt_trichotomy x t.j with hxj | rfl | hjx
    · exact Or.inl (Or.inr ⟨hix, hxj⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · rcases lt_trichotomy x t.k with hxk | rfl | hkx
      · exact Or.inl (Or.inl (Or.inl ⟨hjx, hxk⟩))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inl (Or.inr (Or.inl hkx)))

private theorem disjoint_openChamber01_2 {n : ℕ} (t : OrderedTriple n) :
    Disjoint (openChamber t 0 ∪ openChamber t 1) (openChamber t 2) :=
  Finset.disjoint_union_left.mpr
    ⟨openChamber_pairwiseDisjoint t (by decide), openChamber_pairwiseDisjoint t (by decide)⟩

private theorem disjoint_openChambers_toFinset {n : ℕ} (t : OrderedTriple n) :
    Disjoint (openChamber t 0 ∪ openChamber t 1 ∪ openChamber t 2) t.toFinset :=
  Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
    ⟨disjoint_openChamber_toFinset t 0, disjoint_openChamber_toFinset t 1⟩,
    disjoint_openChamber_toFinset t 2⟩

/-- Set complement identity $\triangle_n^{\langle ijk \rangle} =
P_n \setminus (\mathbb{C}_n^{(i)} \cup \mathbb{C}_n^{(j)} \cup \mathbb{C}_n^{(k)})$ on
polygon vertices. -/
theorem toFinset_eq_univ_sdiff_openChambers {n : ℕ} (t : OrderedTriple n) :
    t.toFinset = Finset.univ \ (openChamber t 0 ∪ openChamber t 1 ∪ openChamber t 2) := by
  rw [← openChamber_union_toFinset_eq_univ t,
    Finset.union_sdiff_cancel_left (disjoint_openChambers_toFinset t)]

/-- Chamber balance relation $L_n^{(i)} + L_n^{(j)} + L_n^{(k)} + 3 = n$. -/
theorem chamber_balance {n : ℕ} (t : OrderedTriple n) :
    chamberCard t 0 + chamberCard t 1 + chamberCard t 2 + 3 = n := by
  have hpart := congrArg Finset.card (openChamber_union_toFinset_eq_univ t)
  rw [Finset.card_union_of_disjoint (disjoint_openChambers_toFinset t),
    Finset.card_union_of_disjoint (disjoint_openChamber01_2 t),
    Finset.card_union_of_disjoint (openChamber_pairwiseDisjoint t (by decide)),
    t.card_toFinset, Finset.card_univ, Fintype.card_fin] at hpart
  simpa [chamberCard_apply] using hpart

/-- Closed-chamber intersection $\bar{\mathbb{C}}_n^{(i)} \cap \bar{\mathbb{C}}_n^{(j)} =
\{k\}$. -/
theorem closedChamber_zero_inter_one {n : ℕ} (t : OrderedTriple n) :
    closedChamber t 0 ∩ closedChamber t 1 = {t.k} := by
  ext x
  simp only [Finset.mem_inter, mem_closedChamber_zero_iff, mem_closedChamber_one_iff,
    Finset.mem_singleton]
  have hij : (t.i : ℕ) < (t.j : ℕ) := t.hij; have hjk : (t.j : ℕ) < (t.k : ℕ) := t.hjk
  constructor
  · rintro ⟨⟨hxj, hxk⟩, hkx | hxi⟩
    · exact le_antisymm hxk hkx
    · exfalso; simp only [Fin.le_def] at hxj hxi; omega
  · rintro rfl; exact ⟨⟨t.hjk.le, le_rfl⟩, Or.inl le_rfl⟩

/-- Closed-chamber intersection $\bar{\mathbb{C}}_n^{(j)} \cap \bar{\mathbb{C}}_n^{(k)} =
\{i\}$. -/
theorem closedChamber_one_inter_two {n : ℕ} (t : OrderedTriple n) :
    closedChamber t 1 ∩ closedChamber t 2 = {t.i} := by
  ext x
  simp only [Finset.mem_inter, mem_closedChamber_one_iff, mem_closedChamber_two_iff,
    Finset.mem_singleton]
  have hij : (t.i : ℕ) < (t.j : ℕ) := t.hij; have hjk : (t.j : ℕ) < (t.k : ℕ) := t.hjk
  constructor
  · rintro ⟨hkx | hxi, ⟨hix, hxj⟩⟩
    · exfalso; simp only [Fin.le_def] at hkx hxj; omega
    · exact le_antisymm hxi hix
  · rintro rfl; exact ⟨Or.inr le_rfl, ⟨le_rfl, t.hij.le⟩⟩

/-- Closed-chamber intersection $\bar{\mathbb{C}}_n^{(k)} \cap \bar{\mathbb{C}}_n^{(i)} =
\{j\}$. -/
theorem closedChamber_two_inter_zero {n : ℕ} (t : OrderedTriple n) :
    closedChamber t 2 ∩ closedChamber t 0 = {t.j} := by
  ext x
  simp only [Finset.mem_inter, mem_closedChamber_two_iff, mem_closedChamber_zero_iff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨_, hxj⟩, ⟨hjx, _⟩⟩; exact le_antisymm hxj hjx
  · rintro rfl; exact ⟨⟨t.hij.le, le_rfl⟩, ⟨le_rfl, t.hjk.le⟩⟩

/-- Cardinality of a closed chamber equals `chamberCard t s + 2`. -/
theorem card_closedChamber {n : ℕ} (t : OrderedTriple n) (s : Fin 3) :
    (closedChamber t s).card = chamberCard t s + 2 := by
  have : NeZero n := t.i.neZero
  rw [chamberCard_apply]
  rcases (by fin_cases s <;> decide : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
  · rw [closedChamber_zero, openChamber_zero, ← insert_insert_cycArcOpen t.hjk.ne,
      Finset.card_insert_of_notMem (by simp [t.hjk.ne]),
      Finset.card_insert_of_notMem (right_notMem_cycArcOpen t.j t.k)]
  · rw [closedChamber_one, openChamber_one, ← insert_insert_cycArcOpen t.hik.ne',
      Finset.card_insert_of_notMem (by simp [t.hik.ne']),
      Finset.card_insert_of_notMem (right_notMem_cycArcOpen t.k t.i)]
  · rw [closedChamber_two, openChamber_two, ← insert_insert_cycArcOpen t.hij.ne,
      Finset.card_insert_of_notMem (by simp [t.hij.ne]),
      Finset.card_insert_of_notMem (right_notMem_cycArcOpen t.i t.j)]

private theorem sum_openChambers_add_triple {n : ℕ} (t : OrderedTriple n) (f : Fin n → ℝ) :
    (∑ p ∈ openChamber t 0, f p) + (∑ s ∈ openChamber t 1, f s) +
        (∑ l ∈ openChamber t 2, f l) + (f t.i + f t.j + f t.k) =
      ∑ r : Fin n, f r := by
  have hsum : ∑ r ∈ (openChamber t 0 ∪ openChamber t 1 ∪ openChamber t 2 ∪ t.toFinset), f r =
      ∑ r : Fin n, f r := by rw [openChamber_union_toFinset_eq_univ]
  rw [Finset.sum_union (disjoint_openChambers_toFinset t),
    Finset.sum_union (disjoint_openChamber01_2 t),
    Finset.sum_union (openChamber_pairwiseDisjoint t (by decide))] at hsum
  have htri : ∑ r ∈ t.toFinset, f r = f t.i + f t.j + f t.k := by
    rw [OrderedTriple.toFinset_def, Finset.sum_insert (by simp [t.hij.ne, t.hik.ne]),
      Finset.sum_insert (by simp [t.hjk.ne]), Finset.sum_singleton]; ring
  rwa [htri] at hsum

/-- Total polygon interior angle sum $\mathcal{A}_n^{(s)} = \sum_{l \in \bar{\mathbb{C}}_n^{(s)}}
\alpha_l$ over the $s$-th closed chamber of `t`. -/
noncomputable def closedChamberAngleSum {n : ℕ} (D : ℝ) (a : Fin n → ℝ)
    (t : OrderedTriple n) (s : Fin 3) : ℝ :=
  ∑ l ∈ closedChamber t s, polygonAngle D (a l)

/-- Definitional unfolding of `closedChamberAngleSum`. -/
theorem closedChamberAngleSum_def {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (t : OrderedTriple n) :
    closedChamberAngleSum D a t = fun s ↦ ∑ l ∈ closedChamber t s, polygonAngle D (a l) := by
  with_unfolding_all rfl

@[simp]
theorem closedChamberAngleSum_apply {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (t : OrderedTriple n)
    (s : Fin 3) :
    closedChamberAngleSum D a t s = ∑ l ∈ closedChamber t s, polygonAngle D (a l) := by
  with_unfolding_all rfl

/-- Total polygon interior angle sum $\sum_{l \in \mathbb{C}_n^{(s)}} \alpha_l$ over the $s$-th
open chamber of `t`. -/
noncomputable def openChamberAngleSum {n : ℕ} (D : ℝ) (a : Fin n → ℝ)
    (t : OrderedTriple n) (s : Fin 3) : ℝ :=
  ∑ l ∈ openChamber t s, polygonAngle D (a l)

/-- Definitional unfolding of `openChamberAngleSum`. -/
theorem openChamberAngleSum_def {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (t : OrderedTriple n) :
    openChamberAngleSum D a t = fun s ↦ ∑ l ∈ openChamber t s, polygonAngle D (a l) := by
  with_unfolding_all rfl

@[simp]
theorem openChamberAngleSum_apply {n : ℕ} (D : ℝ) (a : Fin n → ℝ) (t : OrderedTriple n)
    (s : Fin 3) :
    openChamberAngleSum D a t s = ∑ l ∈ openChamber t s, polygonAngle D (a l) := by
  with_unfolding_all rfl

private theorem closedChamberAngleSum_eq_open {n : ℕ} (D : ℝ) (a : Fin n → ℝ)
    (t : OrderedTriple n) :
    closedChamberAngleSum D a t 0 =
        openChamberAngleSum D a t 0 + polygonAngle D (a t.j) + polygonAngle D (a t.k) ∧
      closedChamberAngleSum D a t 1 =
        openChamberAngleSum D a t 1 + polygonAngle D (a t.k) + polygonAngle D (a t.i) ∧
      closedChamberAngleSum D a t 2 =
        openChamberAngleSum D a t 2 + polygonAngle D (a t.i) + polygonAngle D (a t.j) := by
  have : NeZero n := t.i.neZero
  refine ⟨?_, ?_, ?_⟩
  · rw [closedChamberAngleSum_apply, closedChamber_zero, ← insert_insert_cycArcOpen t.hjk.ne,
      Finset.sum_insert (by simp [t.hjk.ne]),
      Finset.sum_insert (right_notMem_cycArcOpen t.j t.k),
      openChamberAngleSum_apply, openChamber_zero]; ring
  · rw [closedChamberAngleSum_apply, closedChamber_one, ← insert_insert_cycArcOpen t.hik.ne',
      Finset.sum_insert (by simp [t.hik.ne']),
      Finset.sum_insert (right_notMem_cycArcOpen t.k t.i),
      openChamberAngleSum_apply, openChamber_one]; ring
  · rw [closedChamberAngleSum_apply, closedChamber_two, ← insert_insert_cycArcOpen t.hij.ne,
      Finset.sum_insert (by simp [t.hij.ne]),
      Finset.sum_insert (right_notMem_cycArcOpen t.i t.j),
      openChamberAngleSum_apply, openChamber_two]; ring

private theorem cycIntervalSum_eq_of_closedChamber {n : ℕ} {D : ℝ} (hD : D ≠ 0) (a : Fin n → ℝ)
    (t : OrderedTriple n) (s : Fin 3) (u v : Fin n)
    (harc : closedChamber t s = cycArcClosed u v) :
    cycIntervalSum a u v =
      (D / (2 * Real.pi)) *
        (2 * Real.pi + Real.pi * (chamberCard t s : ℝ) - closedChamberAngleSum D a t s) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsum : closedChamberAngleSum D a t s =
      ((chamberCard t s : ℝ) + 2) * Real.pi - (2 * Real.pi / D) * cycIntervalSum a u v := by
    rw [closedChamberAngleSum_apply]
    simp_rw [polygonAngle_eq_pi_sub hD, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      card_closedChamber, Nat.cast_add, Nat.cast_ofNat, ← Finset.mul_sum, harc,
      ← cycIntervalSum_def]
  rw [hsum]; field_simp; ring

/-- Corrected angle-chamber expression for $|\mathbf{a}_{i,j}|$:
$$|\mathbf{a}_{i,j}| = \frac{D}{2\pi}\bigl(2\pi + \pi L_n^{(k)} - \mathcal{A}_n^{(k)}\bigr).$$
-/
theorem cycIntervalSum_eq_closedChamberAngleSum {n : ℕ} {D : ℝ} (hD : D ≠ 0) (a : Fin n → ℝ)
    (t : OrderedTriple n) :
    cycIntervalSum a t.i t.j =
      (D / (2 * Real.pi)) *
        (2 * Real.pi + Real.pi * (chamberCard t 2 : ℝ) - closedChamberAngleSum D a t 2) :=
  cycIntervalSum_eq_of_closedChamber hD a t 2 t.i t.j (closedChamber_two t)

/-- Corrected angle-chamber expression for $|\mathbf{a}_{j,k}|$. -/
theorem cycIntervalSum_jk_eq_closedChamberAngleSum {n : ℕ} {D : ℝ} (hD : D ≠ 0) (a : Fin n → ℝ)
    (t : OrderedTriple n) :
    cycIntervalSum a t.j t.k =
      (D / (2 * Real.pi)) *
        (2 * Real.pi + Real.pi * (chamberCard t 0 : ℝ) - closedChamberAngleSum D a t 0) :=
  cycIntervalSum_eq_of_closedChamber hD a t 0 t.j t.k (closedChamber_zero t)

/-- Corrected angle-chamber expression for $|\mathbf{a}_{k,i}|$. -/
theorem cycIntervalSum_ki_eq_closedChamberAngleSum {n : ℕ} {D : ℝ} (hD : D ≠ 0) (a : Fin n → ℝ)
    (t : OrderedTriple n) :
    cycIntervalSum a t.k t.i =
      (D / (2 * Real.pi)) *
        (2 * Real.pi + Real.pi * (chamberCard t 1 : ℝ) - closedChamberAngleSum D a t 1) :=
  cycIntervalSum_eq_of_closedChamber hD a t 1 t.k t.i (closedChamber_one t)

private theorem cycIntervalDualSum_eq_of_closedChamber {n : ℕ} {D : ℝ} (hD : D ≠ 0)
    (a : Fin n → ℝ) (t : OrderedTriple n) (s : Fin 3) (u v : Fin n)
    (harc : closedChamber t s = cycArcClosed u v) :
    cycIntervalDualSum D a u v =
      (D / (2 * Real.pi)) *
        (-Real.pi - Real.pi * (chamberCard t s : ℝ) + closedChamberAngleSum D a t s) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [cycIntervalDualSum_apply, cycIntervalSum_eq_of_closedChamber hD a t s u v harc]
  field_simp; ring

/-- Corrected angle-chamber expression for $|\mathbf{a}_{i,j}|'$:
$$|\mathbf{a}_{i,j}|' = \frac{D}{2\pi}\bigl(-\pi - \pi L_n^{(k)} + \mathcal{A}_n^{(k)}\bigr).$$
-/
theorem cycIntervalDualSum_eq_closedChamberAngleSum {n : ℕ} {D : ℝ} (hD : D ≠ 0) (a : Fin n → ℝ)
    (t : OrderedTriple n) :
    cycIntervalDualSum D a t.i t.j =
      (D / (2 * Real.pi)) *
        (-Real.pi - Real.pi * (chamberCard t 2 : ℝ) + closedChamberAngleSum D a t 2) :=
  cycIntervalDualSum_eq_of_closedChamber hD a t 2 t.i t.j (closedChamber_two t)

/-- Corrected angle-chamber expression for $|\mathbf{a}_{j,k}|'$. -/
theorem cycIntervalDualSum_jk_eq_closedChamberAngleSum {n : ℕ} {D : ℝ} (hD : D ≠ 0)
    (a : Fin n → ℝ) (t : OrderedTriple n) :
    cycIntervalDualSum D a t.j t.k =
      (D / (2 * Real.pi)) *
        (-Real.pi - Real.pi * (chamberCard t 0 : ℝ) + closedChamberAngleSum D a t 0) :=
  cycIntervalDualSum_eq_of_closedChamber hD a t 0 t.j t.k (closedChamber_zero t)

/-- Corrected angle-chamber expression for $|\mathbf{a}_{k,i}|'$. -/
theorem cycIntervalDualSum_ki_eq_closedChamberAngleSum {n : ℕ} {D : ℝ} (hD : D ≠ 0)
    (a : Fin n → ℝ) (t : OrderedTriple n) :
    cycIntervalDualSum D a t.k t.i =
      (D / (2 * Real.pi)) *
        (-Real.pi - Real.pi * (chamberCard t 1 : ℝ) + closedChamberAngleSum D a t 1) :=
  cycIntervalDualSum_eq_of_closedChamber hD a t 1 t.k t.i (closedChamber_one t)

/-- Total open-chamber angle sum identity:
$$\sum_{s=0}^2 \sum_{l \in \mathbb{C}_n^{(s)}} \alpha_l =
(n - 2)\pi - (\alpha_i + \alpha_j + \alpha_k).$$ -/
theorem sum_openChamberAngleSum {D n : ℕ} (hD : D ≠ 0) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) (t : OrderedTriple n) :
    openChamberAngleSum (D : ℝ) a t 0 + openChamberAngleSum (D : ℝ) a t 1 +
        openChamberAngleSum (D : ℝ) a t 2 =
      ((n : ℝ) - 2) * Real.pi -
        (polygonAngle (D : ℝ) (a t.i) + polygonAngle (D : ℝ) (a t.j) +
          polygonAngle (D : ℝ) (a t.k)) := by
  have hpart := sum_openChambers_add_triple t (fun r ↦ polygonAngle (D : ℝ) (a r))
  rw [sum_polygonAngle_eq hD ha] at hpart
  simp only [← openChamberAngleSum_apply] at hpart
  linarith

/-- Corrected total closed-chamber angle sum identity:
$$\mathcal{A}_n^{(i)} + \mathcal{A}_n^{(j)} + \mathcal{A}_n^{(k)} =
(n - 2)\pi + (\alpha_i + \alpha_j + \alpha_k).$$ -/
theorem sum_closedChamberAngleSum {D n : ℕ} (hD : D ≠ 0) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) (t : OrderedTriple n) :
    closedChamberAngleSum (D : ℝ) a t 0 + closedChamberAngleSum (D : ℝ) a t 1 +
        closedChamberAngleSum (D : ℝ) a t 2 =
      ((n : ℝ) - 2) * Real.pi +
        (polygonAngle (D : ℝ) (a t.i) + polygonAngle (D : ℝ) (a t.j) +
          polygonAngle (D : ℝ) (a t.k)) := by
  obtain ⟨h0, h1, h2⟩ := closedChamberAngleSum_eq_open (D : ℝ) a t
  rw [h0, h1, h2]
  linarith [sum_openChamberAngleSum hD ha t]

/-- Refutation witness for the source's unshifted $|\mathbf{a}_{i,j}|$ angle formula at
$n = 4$, $D = 4$, $a_l = 1$, $t = \langle 0, 1, 2 \rangle$. -/
theorem disproof_cycIntervalSum_angle :
    let a : Fin 4 → ℝ := fun _ ↦ 1
    let t : OrderedTriple 4 := ⟨0, 1, 2, by decide, by decide⟩
    IsConformalWeights (D := 4) a ∧
      cycIntervalSum a t.i t.j ≠
        ((4 : ℝ) / (2 * Real.pi)) *
          (Real.pi + Real.pi * (chamberCard t 2 : ℝ) - closedChamberAngleSum 4 a t 2) := by
  dsimp only
  let t : OrderedTriple 4 := ⟨0, 1, 2, by decide, by decide⟩
  refine ⟨by rw [isConformalWeights_iff]; norm_num, fun hbad ↦ ?_⟩
  have hcorr := cycIntervalSum_eq_closedChamberAngleSum (D := 4) (by norm_num) (fun _ ↦ 1) t
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq := hcorr.symm.trans hbad
  field_simp at heq; linarith [Real.pi_pos]

/-- Refutation witness for the source's unshifted $|\mathbf{a}_{i,j}|'$ angle formula at
$n = 4$, $D = 4$, $a_l = 1$, $t = \langle 0, 1, 2 \rangle$. -/
theorem disproof_cycIntervalDualSum_angle :
    let a : Fin 4 → ℝ := fun _ ↦ 1
    let t : OrderedTriple 4 := ⟨0, 1, 2, by decide, by decide⟩
    IsConformalWeights (D := 4) a ∧
      cycIntervalDualSum 4 a t.i t.j ≠
        ((4 : ℝ) / (2 * Real.pi)) *
          (-Real.pi * (chamberCard t 2 : ℝ) + closedChamberAngleSum 4 a t 2) := by
  dsimp only
  let t : OrderedTriple 4 := ⟨0, 1, 2, by decide, by decide⟩
  refine ⟨by rw [isConformalWeights_iff]; norm_num, fun hbad ↦ ?_⟩
  have hcorr := cycIntervalDualSum_eq_closedChamberAngleSum (D := 4) (by norm_num) (fun _ ↦ 1) t
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq := hcorr.symm.trans hbad
  field_simp at heq; linarith [Real.pi_pos]

/-- Refutation witness for the source's sign in the total closed-chamber angle sum at
$n = 4$, $D = 4$, $a_l = 1$, $t = \langle 0, 1, 2 \rangle$. -/
theorem disproof_closedChamberAngleSum :
    let a : Fin 4 → ℝ := fun _ ↦ 1
    let t : OrderedTriple 4 := ⟨0, 1, 2, by decide, by decide⟩
    IsConformalWeights (D := 4) a ∧
      closedChamberAngleSum 4 a t 0 + closedChamberAngleSum 4 a t 1 +
          closedChamberAngleSum 4 a t 2 ≠
        ((4 : ℝ) - 2) * Real.pi -
          (polygonAngle 4 (a t.i) + polygonAngle 4 (a t.j) + polygonAngle 4 (a t.k)) := by
  dsimp only
  let t : OrderedTriple 4 := ⟨0, 1, 2, by decide, by decide⟩
  have ha : IsConformalWeights (D := 4) (fun _ : Fin 4 ↦ (1 : ℝ)) := by
    rw [isConformalWeights_iff]; norm_num
  refine ⟨ha, fun hbad ↦ ?_⟩
  have hcorr := sum_closedChamberAngleSum (D := 4) (by norm_num) ha t
  norm_num only [Nat.cast_ofNat] at hcorr
  have h' := hcorr.symm.trans hbad
  have hpos : 0 < polygonAngle 4 1 := by rw [polygonAngle_apply]; linarith [Real.pi_pos]
  linarith

end Chambers

/-! ### 3. Leg-Factors, Conformal Covariance, Cyclic Equivariance, and Star-Triangle -/

section LegFactor

/-- Leg-factor $\mathrm{V}_n^{\langle ijk \rangle}(\mathbf{a} \mid \mathbf{x})$ associated with
an ordered triple `t : OrderedTriple n` in dimension $D$. -/
noncomputable def legFactor {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) : ℝ :=
  (sqDist x t.i t.j) ^ (cycIntervalDualSum (D : ℝ) a t.i t.j) *
    (sqDist x t.j t.k) ^ (cycIntervalDualSum (D : ℝ) a t.j t.k) *
    (sqDist x t.k t.i) ^ (cycIntervalDualSum (D : ℝ) a t.k t.i) *
    (∏ p ∈ openChamber t 0, (sqDist x t.i p) ^ (-a p)) *
    (∏ s ∈ openChamber t 1, (sqDist x t.j s) ^ (-a s)) *
    (∏ l ∈ openChamber t 2, (sqDist x t.k l) ^ (-a l))

/-- Definitional unfolding of `legFactor`. -/
theorem legFactor_def {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ) :
    legFactor (D := D) t a = fun (x : Fin n → EuclideanSpace ℝ (Fin D)) ↦
      (sqDist x t.i t.j) ^ (cycIntervalDualSum (D : ℝ) a t.i t.j) *
        (sqDist x t.j t.k) ^ (cycIntervalDualSum (D : ℝ) a t.j t.k) *
        (sqDist x t.k t.i) ^ (cycIntervalDualSum (D : ℝ) a t.k t.i) *
        (∏ p ∈ openChamber t 0, (sqDist x t.i p) ^ (-a p)) *
        (∏ s ∈ openChamber t 1, (sqDist x t.j s) ^ (-a s)) *
        (∏ l ∈ openChamber t 2, (sqDist x t.k l) ^ (-a l)) := by
  with_unfolding_all rfl

@[simp]
theorem legFactor_apply {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    legFactor t a x =
      (sqDist x t.i t.j) ^ (cycIntervalDualSum (D : ℝ) a t.i t.j) *
        (sqDist x t.j t.k) ^ (cycIntervalDualSum (D : ℝ) a t.j t.k) *
        (sqDist x t.k t.i) ^ (cycIntervalDualSum (D : ℝ) a t.k t.i) *
        (∏ p ∈ openChamber t 0, (sqDist x t.i p) ^ (-a p)) *
        (∏ s ∈ openChamber t 1, (sqDist x t.j s) ^ (-a s)) *
        (∏ l ∈ openChamber t 2, (sqDist x t.k l) ^ (-a l)) := by
  with_unfolding_all rfl

/-- Reformulation of `legFactor` using vertex-indexed open chambers `openChamberAt`. -/
theorem legFactor_eq_prod_openChamberAt {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    legFactor t a x =
      (sqDist x t.i t.j) ^ (cycIntervalDualSum (D : ℝ) a t.i t.j) *
        (sqDist x t.j t.k) ^ (cycIntervalDualSum (D : ℝ) a t.j t.k) *
        (sqDist x t.k t.i) ^ (cycIntervalDualSum (D : ℝ) a t.k t.i) *
        ∏ v ∈ t.toFinset, ∏ p ∈ openChamberAt t v, (sqDist x v p) ^ (-a p) := by
  have hprod : ∏ v ∈ t.toFinset, ∏ p ∈ openChamberAt t v, (sqDist x v p) ^ (-a p) =
      (∏ p ∈ openChamber t 0, (sqDist x t.i p) ^ (-a p)) *
        (∏ s ∈ openChamber t 1, (sqDist x t.j s) ^ (-a s)) *
        (∏ l ∈ openChamber t 2, (sqDist x t.k l) ^ (-a l)) := by
    rw [OrderedTriple.toFinset_def, Finset.prod_insert (by simp [t.hij.ne, t.hik.ne]),
      Finset.prod_insert (by simp [t.hjk.ne]), Finset.prod_singleton,
      openChamberAt_i, openChamberAt_j, openChamberAt_k,
      openChamber_zero, openChamber_one, openChamber_two, mul_assoc]
  rw [legFactor_apply, hprod]; ring

private theorem prod_openChambers_mul_triple {n : ℕ} (t : OrderedTriple n) (f : Fin n → ℝ) :
    (∏ p ∈ openChamber t 0, f p) * (∏ s ∈ openChamber t 1, f s) *
        (∏ l ∈ openChamber t 2, f l) * (f t.i * f t.j * f t.k) =
      ∏ r : Fin n, f r := by
  have hprod : ∏ r ∈ (openChamber t 0 ∪ openChamber t 1 ∪ openChamber t 2 ∪ t.toFinset), f r =
      ∏ r : Fin n, f r := by rw [openChamber_union_toFinset_eq_univ]
  rw [Finset.prod_union (disjoint_openChambers_toFinset t),
    Finset.prod_union (disjoint_openChamber01_2 t),
    Finset.prod_union (openChamber_pairwiseDisjoint t (by decide))] at hprod
  have htri : ∏ r ∈ t.toFinset, f r = f t.i * f t.j * f t.k := by
    rw [OrderedTriple.toFinset_def, Finset.prod_insert (by simp [t.hij.ne, t.hik.ne]),
      Finset.prod_insert (by simp [t.hjk.ne]), Finset.prod_singleton]; ring
  rwa [htri] at hprod

private theorem sqDist_rpow_conformal {D n : ℕ} {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i)
    (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j * sqDist x i j)
    {u v : Fin n} (huv : u ≠ v) (r : ℝ) :
    (sqDist x' u v) ^ r = (Ω u) ^ r * (Ω v) ^ r * (sqDist x u v) ^ r := by
  rw [hcov u v huv, Real.mul_rpow (mul_nonneg (hΩ u).le (hΩ v).le) (sqDist_nonneg x u v),
    Real.mul_rpow (hΩ u).le (hΩ v).le]

/-- General conformal covariance of the leg-factor: whenever $X'_{ij} = \Omega_i \Omega_j X_{ij}$
for $i \ne j$ with $\Omega_i > 0$ and $\sum_i a_i = D$,
$$\mathrm{V}_n^{\langle ijk \rangle}(\mathbf{a} \mid \mathbf{x}') =
\Bigl(\prod_{r=0}^{n-1} \Omega_r^{-a_r}\Bigr)\,
\mathrm{V}_n^{\langle ijk \rangle}(\mathbf{a} \mid \mathbf{x}).$$ -/
theorem legFactor_conformal {D n : ℕ} (t : OrderedTriple n) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x x' : Fin n → EuclideanSpace ℝ (Fin D)}
    {Ω : Fin n → ℝ} (hΩ : ∀ i, 0 < Ω i)
    (hcov : ∀ i j, i ≠ j → sqDist x' i j = Ω i * Ω j * sqDist x i j) :
    legFactor t a x' = (∏ i : Fin n, (Ω i) ^ (-a i)) * legFactor t a x := by
  have ha_sum : ∑ r : Fin n, a r = (D : ℝ) := (isConformalWeights_iff a).mp ha
  have hsum_all := sum_openChambers_add_triple t a; rw [ha_sum] at hsum_all
  have hij_sum : cycIntervalSum a t.i t.j = a t.i + a t.j + ∑ l ∈ openChamber t 2, a l := by
    simpa [openChamber_two] using cycIntervalSum_eq_add_sum_cycArcOpen a t.hij.ne
  have hjk_sum : cycIntervalSum a t.j t.k = a t.j + a t.k + ∑ p ∈ openChamber t 0, a p := by
    simpa [openChamber_zero] using cycIntervalSum_eq_add_sum_cycArcOpen a t.hjk.ne
  have hki_sum : cycIntervalSum a t.k t.i = a t.k + a t.i + ∑ s ∈ openChamber t 1, a s := by
    simpa [openChamber_one] using cycIntervalSum_eq_add_sum_cycArcOpen a t.hik.ne'
  have hcham : ∀ (v : Fin n) (s : Finset (Fin n)), v ∉ s →
      (∏ p ∈ s, (sqDist x' v p) ^ (-a p)) =
        (Ω v) ^ (-∑ p ∈ s, a p) * (∏ p ∈ s, (Ω p) ^ (-a p)) *
          ∏ p ∈ s, (sqDist x v p) ^ (-a p) := fun v s hdisj ↦ by
    have h1 : ∏ p ∈ s, (sqDist x' v p) ^ (-a p) =
        ∏ p ∈ s, ((Ω v) ^ (-a p) * (Ω p) ^ (-a p) * (sqDist x v p) ^ (-a p)) :=
      Finset.prod_congr rfl fun p hp ↦
        sqDist_rpow_conformal hΩ hcov (by rintro rfl; exact hdisj hp) (-a p)
    rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (hΩ v),
      Finset.sum_neg_distrib]
  have hpow : ∀ u (e₁ e₂ s : ℝ), e₁ + e₂ - s = -a u →
      (Ω u) ^ e₁ * (Ω u) ^ e₂ * (Ω u) ^ (-s) = (Ω u) ^ (-a u) := fun u e₁ e₂ s he ↦ by
    rw [← Real.rpow_add (hΩ u), ← Real.rpow_add (hΩ u), ← sub_eq_add_neg, he]
  have hpow_i : (Ω t.i) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
      (Ω t.i) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
      (Ω t.i) ^ (-∑ p ∈ openChamber t 0, a p) = (Ω t.i) ^ (-a t.i) :=
    hpow t.i _ _ _ (by
      rw [cycIntervalDualSum_apply, cycIntervalDualSum_apply, hij_sum, hki_sum]; linarith)
  have hpow_j : (Ω t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
      (Ω t.j) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
      (Ω t.j) ^ (-∑ s ∈ openChamber t 1, a s) = (Ω t.j) ^ (-a t.j) :=
    hpow t.j _ _ _ (by
      rw [cycIntervalDualSum_apply, cycIntervalDualSum_apply, hij_sum, hjk_sum]; linarith)
  have hpow_k : (Ω t.k) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
      (Ω t.k) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
      (Ω t.k) ^ (-∑ l ∈ openChamber t 2, a l) = (Ω t.k) ^ (-a t.k) :=
    hpow t.k _ _ _ (by
      rw [cycIntervalDualSum_apply, cycIntervalDualSum_apply, hjk_sum, hki_sum]; linarith)
  have h0_not : t.i ∉ openChamber t 0 := fun h ↦
    Finset.disjoint_left.mp (disjoint_openChamber_toFinset t 0) h (by simp)
  have h1_not : t.j ∉ openChamber t 1 := fun h ↦
    Finset.disjoint_left.mp (disjoint_openChamber_toFinset t 1) h (by simp)
  have h2_not : t.k ∉ openChamber t 2 := fun h ↦
    Finset.disjoint_left.mp (disjoint_openChamber_toFinset t 2) h (by simp)
  rw [legFactor_apply, legFactor_apply, sqDist_rpow_conformal hΩ hcov t.hij.ne,
    sqDist_rpow_conformal hΩ hcov t.hjk.ne, sqDist_rpow_conformal hΩ hcov t.hik.ne',
    hcham t.i _ h0_not, hcham t.j _ h1_not, hcham t.k _ h2_not]
  have hΩ_prod := prod_openChambers_mul_triple t (fun r ↦ (Ω r) ^ (-a r))
  set pij := (sqDist x t.i t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j
  set pjk := (sqDist x t.j t.k) ^ cycIntervalDualSum (D : ℝ) a t.j t.k
  set pki := (sqDist x t.k t.i) ^ cycIntervalDualSum (D : ℝ) a t.k t.i
  set P0 := ∏ p ∈ openChamber t 0, (sqDist x t.i p) ^ (-a p)
  set P1 := ∏ s ∈ openChamber t 1, (sqDist x t.j s) ^ (-a s)
  set P2 := ∏ l ∈ openChamber t 2, (sqDist x t.k l) ^ (-a l)
  set Q0 := ∏ p ∈ openChamber t 0, (Ω p) ^ (-a p)
  set Q1 := ∏ s ∈ openChamber t 1, (Ω s) ^ (-a s)
  set Q2 := ∏ l ∈ openChamber t 2, (Ω l) ^ (-a l)
  calc _ = (Q0 * Q1 * Q2 *
      (((Ω t.i) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
          (Ω t.i) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
          (Ω t.i) ^ (-∑ p ∈ openChamber t 0, a p)) *
        ((Ω t.j) ^ cycIntervalDualSum (D : ℝ) a t.i t.j *
          (Ω t.j) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
          (Ω t.j) ^ (-∑ s ∈ openChamber t 1, a s)) *
        ((Ω t.k) ^ cycIntervalDualSum (D : ℝ) a t.j t.k *
          (Ω t.k) ^ cycIntervalDualSum (D : ℝ) a t.k t.i *
          (Ω t.k) ^ (-∑ l ∈ openChamber t 2, a l)))) *
      (pij * pjk * pki * P0 * P1 * P2) := by ring
    _ = (∏ i : Fin n, (Ω i) ^ (-a i)) * (pij * pjk * pki * P0 * P1 * P2) := by
        rw [hpow_i, hpow_j, hpow_k, hΩ_prod]

/-- Translation invariance of `legFactor`. -/
theorem legFactor_add {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) (v : EuclideanSpace ℝ (Fin D)) :
    legFactor t a (fun i ↦ x i + v) = legFactor t a x := by
  have hsq : ∀ i j : Fin n, sqDist (fun r ↦ x r + v) i j = sqDist x i j := fun i j ↦ by
    rw [sqDist_apply, sqDist_apply, add_sub_add_right_eq_sub]
  simp only [legFactor_apply, hsq]

/-- Orthogonal invariance of `legFactor` under any linear isometry equivalence $U \in O(D)$. -/
theorem legFactor_linearIsometry {D n : ℕ} (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D))
    (U : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D)) :
    legFactor t a (fun i ↦ U (x i)) = legFactor t a x := by
  have hsq : ∀ i j : Fin n, sqDist (fun r ↦ U (x r)) i j = sqDist x i j := fun i j ↦ by
    rw [sqDist_apply, sqDist_apply, ← map_sub, U.norm_map]
  simp only [legFactor_apply, hsq]

/-- Dilation covariance of `legFactor` under $x_i \mapsto c x_i$ for $c > 0$ and conformal weights
$\sum_i a_i = D$. -/
theorem legFactor_smul {D n : ℕ} (t : OrderedTriple n) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) (x : Fin n → EuclideanSpace ℝ (Fin D))
    {c : ℝ} (hc : 0 < c) :
    legFactor t a (fun i ↦ c • x i) = (∏ i : Fin n, c ^ (-a i)) * legFactor t a x := by
  refine legFactor_conformal t ha (Ω := fun _ ↦ c) (fun _ ↦ hc) fun i j _ ↦ ?_
  rw [sqDist_apply, sqDist_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow]
  ring

/-- Covariance of `legFactor` under unit-sphere Euclidean inversion
$x_i \mapsto I(x_i) = \|x_i\|^{-2} x_i$ for nonzero points $x_i \ne 0$ and conformal weights
$\sum_i a_i = D$. -/
theorem legFactor_inversion {D n : ℕ} (t : OrderedTriple n) {a : Fin n → ℝ}
    (ha : IsConformalWeights (D := D) a) {x : Fin n → EuclideanSpace ℝ (Fin D)}
    (hx : ∀ i, x i ≠ 0) :
    legFactor t a (fun i ↦ EuclideanSpace.inversion (x i)) =
      (∏ i : Fin n, (‖x i‖ ^ 2) ^ a i) * legFactor t a x := by
  have hΩ : ∀ i : Fin n, 0 < (‖x i‖ ^ 2)⁻¹ := fun i ↦
    inv_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr (hx i)))
  have hcov : ∀ i j : Fin n, i ≠ j →
      sqDist (fun r ↦ EuclideanSpace.inversion (x r)) i j =
        (‖x i‖ ^ 2)⁻¹ * (‖x j‖ ^ 2)⁻¹ * sqDist x i j := fun i j _ ↦ by
    rw [sqDist_apply, sqDist_apply, EuclideanSpace.norm_inversion_sub_inversion_sq (hx i) (hx j)]
    ring
  rw [legFactor_conformal t ha hΩ hcov]
  refine congr_arg (· * legFactor t a x) (Finset.prod_congr rfl fun i _ ↦ ?_)
  have hxi : 0 ≤ ‖x i‖ ^ 2 := sq_nonneg _
  rw [Real.inv_rpow hxi, ← Real.rpow_neg hxi, neg_neg]

/-- Cyclic shift equivariance of `legFactor`: shifting `t` by `cycAction m` matches permuting
`a` and `x` by `cycShift n ^ m`. -/
theorem legFactor_cycAction {D n : ℕ} (m : ℕ) (t : OrderedTriple n) (a : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin D)) :
    legFactor (cycAction m t) a x =
      legFactor t (permConfig (cycShift n ^ m) a) (permConfig (cycShift n ^ m) x) := by
  let g := cycShift n ^ m
  have hinj := g.injective
  have htri_prod : ∏ v ∈ (cycAction m t).toFinset,
        ∏ p ∈ openChamberAt (cycAction m t) v, (sqDist x v p) ^ (-a p) =
      ∏ v ∈ t.toFinset, ∏ p ∈ openChamberAt t v,
        (sqDist (permConfig g x) v p) ^ (-(permConfig g a) p) := by
    rw [cycAction_toFinset, Finset.prod_image (fun u _ v _ h ↦ hinj h)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [openChamberAt_cycAction m t v, Finset.prod_image (fun u _ v _ h ↦ hinj h)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp only [sqDist_apply, permConfig_apply]
  have hdist : ∀ u v : Fin n,
      sqDist x (g u) (g v) = sqDist (permConfig g x) u v := fun u v ↦ by
    simp only [sqDist_apply, permConfig_apply]
  rw [legFactor_eq_prod_openChamberAt, legFactor_eq_prod_openChamberAt, htri_prod]
  rcases cycAction_cases m t with ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩ | ⟨hi, hj, hk⟩
  · rw [hi, hj, hk]; simp only [g, hdist, cycIntervalDualSum_cycShift_pow]
  · rw [hi, hj, hk]; simp only [g, hdist, cycIntervalDualSum_cycShift_pow]; ring
  · rw [hi, hj, hk]; simp only [g, hdist, cycIntervalDualSum_cycShift_pow]; ring

/-- At $n = 3$, the product of `triangleFactor` and `legFactor` reproduces `conformalIntegral`
(the star-triangle uniqueness identity). -/
theorem triangleFactor_mul_legFactor_three_eq_conformalIntegral {D : ℕ} (hD : 0 < D)
    {a : Fin 3 → ℝ} {x : Fin 3 → EuclideanSpace ℝ (Fin D)} (hx : Function.Injective x)
    (ha_pos : ∀ i, 0 < a i) (ha_lt : ∀ i, a i < (D : ℝ) / 2)
    (ha : IsConformalWeights (D := D) a) :
    triangleFactor (D : ℝ) a ⟨0, 1, 2, by decide, by decide⟩ *
        legFactor ⟨0, 1, 2, by decide, by decide⟩ a x =
      conformalIntegral D 3 a x := by
  let t₀ : OrderedTriple 3 := ⟨0, 1, 2, by decide, by decide⟩
  have hsum : ∑ i : Fin 3, a i = (D : ℝ) := (isConformalWeights_iff a).mp ha
  have hsum3 : a 0 + a 1 + a 2 = (D : ℝ) := by simpa [Fin.sum_univ_three, add_assoc] using hsum
  have h01 : cycIntervalDualSum (D : ℝ) a 0 1 = -((D : ℝ) / 2 - a 2) := by
    rw [cycIntervalDualSum_apply, cycIntervalSum_of_le a (by decide : (0 : Fin 3) ≤ 1),
      show (Finset.Icc (0 : Fin 3) 1) = {0, 1} by decide, Finset.sum_pair (by decide)]; linarith
  have h12 : cycIntervalDualSum (D : ℝ) a 1 2 = -((D : ℝ) / 2 - a 0) := by
    rw [cycIntervalDualSum_apply, cycIntervalSum_of_le a (by decide : (1 : Fin 3) ≤ 2),
      show (Finset.Icc (1 : Fin 3) 2) = {1, 2} by decide, Finset.sum_pair (by decide)]; linarith
  have h20 : cycIntervalDualSum (D : ℝ) a 2 0 = -((D : ℝ) / 2 - a 1) := by
    rw [cycIntervalDualSum_apply, cycIntervalSum_of_lt a (by decide : (0 : Fin 3) < 2),
      show (Finset.Ici (2 : Fin 3)) = {2} by decide,
      show (Finset.Iic (0 : Fin 3)) = {0} by decide, Finset.sum_singleton, Finset.sum_singleton]
    linarith
  have hoc : ∀ l : Fin 3, l ∉ openChamber t₀ 0 ∧ l ∉ openChamber t₀ 1 ∧ l ∉ openChamber t₀ 2 :=
    fun l ↦ by
      rw [mem_openChamber_zero_iff, mem_openChamber_one_iff, mem_openChamber_two_iff]
      fin_cases l <;> simp [t₀, Fin.lt_def]
  have hoc0 : openChamber t₀ 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun l ↦ (hoc l).1
  have hoc1 : openChamber t₀ 1 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun l ↦ (hoc l).2.1
  have hoc2 : openChamber t₀ 2 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun l ↦ (hoc l).2.2
  have hleg : legFactor t₀ a x =
      (‖x 0 - x 1‖ ^ 2) ^ (-((D : ℝ) / 2 - a 2)) *
        (‖x 1 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 0)) *
        (‖x 0 - x 2‖ ^ 2) ^ (-((D : ℝ) / 2 - a 1)) := by
    rw [legFactor_apply]
    change (sqDist x 0 1) ^ cycIntervalDualSum (D : ℝ) a 0 1 *
        (sqDist x 1 2) ^ cycIntervalDualSum (D : ℝ) a 1 2 *
        (sqDist x 2 0) ^ cycIntervalDualSum (D : ℝ) a 2 0 *
        (∏ p ∈ openChamber t₀ 0, (sqDist x 0 p) ^ (-a p)) *
        (∏ s ∈ openChamber t₀ 1, (sqDist x 1 s) ^ (-a s)) *
        (∏ l ∈ openChamber t₀ 2, (sqDist x 2 l) ^ (-a l)) = _
    rw [hoc0, hoc1, hoc2, Finset.prod_empty, Finset.prod_empty, Finset.prod_empty,
      h01, h12, h20, sqDist_comm x 2 0, sqDist_apply, sqDist_apply, sqDist_apply]
    ring
  rw [conformalIntegral_three_eq_starTriangleIntegral,
    SpecialFunctions.starTriangleIntegral_eq hD hx ha_pos ha_lt hsum,
    triangleFactor_three ha, hleg]
  simp only [dualWeight_apply]
  ring

end LegFactor

end Papers.arxiv_2507_01904
