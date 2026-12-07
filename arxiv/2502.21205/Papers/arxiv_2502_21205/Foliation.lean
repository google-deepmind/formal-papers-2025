module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gian Paolo Leonardi and Giacomo Vianello, "Stability of axial free-boundary hyperplanes in
circular cones", arXiv:2502.21205v3, https://arxiv.org/abs/2502.21205 (DOI:
https://doi.org/10.1007/s00526-025-03145-9). Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2502_21205.Defs
public import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Foliation Curves, Deformation Flow, Area Formula, and Variations (`arXiv:2502.21205v3`)

Constructs the parametric foliation curves `Γ_x` of a Lipschitz epigraph `Ω` (`foliationCurve`),
proves their foliation, disjointness, boundary invariance, and Lipschitz properties, defines the
free-boundary-preserving deformation flow `Φ[f]` (`deformationFlow`), derives the area-formula
representation of the deformed area `A[f](t)` (`deformedArea`), and establishes the general
first and second lower-right variation identities relating `A[f](t)` and `𝒜[f](s) = A[f](√s)`.

## Main declarations

* `Papers.arxiv_2502_21205.foliationCurve`: the parametric foliation curve `Γ_x(t)`.
* `Papers.arxiv_2502_21205.foliationCurve_zero`,
  `Papers.arxiv_2502_21205.foliationCurve_mem_closure_epigraph`,
  `Papers.arxiv_2502_21205.foliationCurve_mem_epigraph`,
  `Papers.arxiv_2502_21205.foliationCurve_disjoint`,
  `Papers.arxiv_2502_21205.foliationCurve_mem_frontier_iff`,
  `Papers.arxiv_2502_21205.lipschitzWith_foliationCurve`,
  `Papers.arxiv_2502_21205.biUnion_range_foliationCurve`: properties of the foliation `{Γ_x}`
  covering `closure (epigraph ω)`.
* `Papers.arxiv_2502_21205.deformationFlow`,
  `Papers.arxiv_2502_21205.deformationFlow_zero_time`,
  `Papers.arxiv_2502_21205.deformationFlow_eq_of_eq_zero`,
  `Papers.arxiv_2502_21205.deformationFlow_injOn`,
  `Papers.arxiv_2502_21205.deformationFlow_mapsTo_epigraph`,
  `Papers.arxiv_2502_21205.deformationFlow_mapsTo_frontier`,
  `Papers.arxiv_2502_21205.lipschitzOnWith_deformationFlow`,
  `Papers.arxiv_2502_21205.lipschitzWith_deformationFlow`:
  the deformation flow `Φ[f](x, t) = Γ_x(t f(x))`.
* `Papers.arxiv_2502_21205.flowJacobian`,
  `Papers.arxiv_2502_21205.flowJacobian_eq_sqrt_det_gram`,
  `Papers.arxiv_2502_21205.flowJacobian_zero_time`,
  `Papers.arxiv_2502_21205.flowJacobian_eq_one_of_notMem_sliceSupport`: Jacobian `J[f](x, t)`.
* `Papers.arxiv_2502_21205.deformedSlice`, `Papers.arxiv_2502_21205.deformedArea`,
  `Papers.arxiv_2502_21205.integrableOn_flowJacobian`,
  `Papers.arxiv_2502_21205.euclideanHausdorffMeasure_deformedSlice_inter_support_eq_lintegral`,
  `Papers.arxiv_2502_21205.deformedArea_eq_integral`,
  `Papers.arxiv_2502_21205.deformedArea_zero`,
  `Papers.arxiv_2502_21205.deformedArea_eq_integral_sliceSupport`:
  area-formula identity for `A[f](t)`.
* `Papers.arxiv_2502_21205.lowerRightDeriv`, `Papers.arxiv_2502_21205.lowerRightSecondDeriv`,
  `Papers.arxiv_2502_21205.squaredArea`,
  `Papers.arxiv_2502_21205.lowerRightDeriv_eq_zero_of_lowerRightDeriv_squared_ne_top_ne_bot`:
  lower-right first and second variations.

## Source correspondence

* `ArXiv_resub_14_09_25.tex`:
  * Section 2.1, Lemma 2.1 (`ArXiv_resub_14_09_25.tex:234–242`):
    `Papers.arxiv_2502_21205.foliationCurve`, `Papers.arxiv_2502_21205.foliationCurve_zero`,
    `Papers.arxiv_2502_21205.foliationCurve_mem_closure_epigraph`,
    `Papers.arxiv_2502_21205.foliationCurve_disjoint`,
    `Papers.arxiv_2502_21205.foliationCurve_mem_frontier_iff`,
    `Papers.arxiv_2502_21205.lipschitzWith_foliationCurve`,
    `Papers.arxiv_2502_21205.biUnion_range_foliationCurve`.
  * Section 2.2, Eq. (2.5) (`ArXiv_resub_14_09_25.tex:293–295`):
    `Papers.arxiv_2502_21205.deformationFlow`,
    `Papers.arxiv_2502_21205.flowJacobian_zero_time`,
    `Papers.arxiv_2502_21205.deformedSlice`, `Papers.arxiv_2502_21205.deformedArea`,
    `Papers.arxiv_2502_21205.deformedArea_eq_integral`,
    `Papers.arxiv_2502_21205.deformedArea_eq_integral_sliceSupport`.
  * Section 2.2 & Section 3 (lower-right first and second variations, `𝒜[f]`):
    `Papers.arxiv_2502_21205.lowerRightDeriv`,
    `Papers.arxiv_2502_21205.lowerRightSecondDeriv`,
    `Papers.arxiv_2502_21205.squaredArea`,
    `Papers.arxiv_2502_21205.lowerRightDeriv_eq_zero_of_lowerRightDeriv_squared_ne_top_ne_bot`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Measure Set TopologicalSpace Filter Function Module
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2502_21205

section FoliationCurves

variable {d : ℕ}

/-! ### Parametric foliation curves -/

/-- Parametric foliation curve `Γ_x(t) = (x', x_n + ω(x', t) - ω(x', 0), t)`. -/
def foliationCurve (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  mkAmbient (sliceHoriz x) (sliceVert x + ω (sliceHoriz x) t - ω (sliceHoriz x) 0) t

/-- Definitional equation for `foliationCurve`. -/
theorem foliationCurve_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    foliationCurve ω x t =
      mkAmbient (sliceHoriz x) (sliceVert x + ω (sliceHoriz x) t - ω (sliceHoriz x) 0) t := by
  rfl

@[simp, grind =]
theorem ambientHoriz_foliationCurve (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientHoriz (foliationCurve ω x t) = sliceHoriz x := by
  simp [foliationCurve]

@[simp, grind =]
theorem ambientAxis_foliationCurve (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientAxis (foliationCurve ω x t) =
      sliceVert x + ω (sliceHoriz x) t - ω (sliceHoriz x) 0 := by
  simp [foliationCurve]

@[simp, grind =]
theorem ambientTransverse_foliationCurve (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientTransverse (foliationCurve ω x t) = t := by
  simp [foliationCurve]

@[simp, grind =]
theorem ambientSliceProj_foliationCurve (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientSliceProj (foliationCurve ω x t) =
      mkSlice (sliceHoriz x) (sliceVert x + ω (sliceHoriz x) t - ω (sliceHoriz x) 0) := by
  simp [foliationCurve]

@[simp, grind =]
theorem foliationCurve_castSucc_castSucc (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) (i : Fin d) :
    foliationCurve ω x t i.castSucc.castSucc = x i.castSucc := by
  simp [foliationCurve]

@[simp, grind =]
theorem foliationCurve_last_castSucc (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    foliationCurve ω x t (Fin.last d).castSucc =
      sliceVert x + ω (sliceHoriz x) t - ω (sliceHoriz x) 0 := by
  simp [foliationCurve]

@[simp, grind =]
theorem foliationCurve_last (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    foliationCurve ω x t (Fin.last (d + 1)) = t := by
  simp [foliationCurve]

theorem foliationCurve_eq_embedSlice_add (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    foliationCurve ω x t =
      embedSlice x +
        (ω (sliceHoriz x) t - ω (sliceHoriz x) 0) •
          EuclideanSpace.single (Fin.last d).castSucc 1 +
        t • EuclideanSpace.single (Fin.last (d + 1)) 1 := by
  rw [foliationCurve_def, add_sub_assoc, mkAmbient_eq_embedSlice_add]

@[simp]
theorem foliationCurve_zero (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    foliationCurve ω x 0 = embedSlice x := by
  rw [foliationCurve_def, add_sub_cancel_right, embedSlice_def]

theorem foliationCurve_mem_epigraph_iff (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    foliationCurve ω x t ∈ epigraph ω ↔ x ∈ axialSlice ω := by
  simp only [mem_epigraph, mem_axialSlice, ambientHoriz_foliationCurve,
    ambientTransverse_foliationCurve, ambientAxis_foliationCurve]
  constructor <;> intro h <;> linarith

/-- Every point on `foliationCurve ω x` lies in `epigraph ω` when `x ∈ axialSlice ω`. -/
theorem foliationCurve_mem_epigraph {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ axialSlice ω) (t : ℝ) :
    foliationCurve ω x t ∈ epigraph ω :=
  (foliationCurve_mem_epigraph_iff ω x t).2 hx

/-- Every point on `foliationCurve ω x` lies in `closure (epigraph ω)` when `ω` is continuous
and `x ∈ closure (axialSlice ω)`. -/
theorem foliationCurve_mem_closure_epigraph {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ closure (axialSlice ω)) (t : ℝ) :
    foliationCurve ω x t ∈ closure (epigraph ω) := by
  rw [closure_epigraph_eq hω]
  rw [closure_axialSlice_eq hω] at hx
  have hx' : ω (sliceHoriz x) 0 ≤ sliceVert x := hx
  simp only [mem_ofPred_eq, ambientHoriz_foliationCurve, ambientTransverse_foliationCurve,
    ambientAxis_foliationCurve]
  linarith

theorem foliationCurve_eq_iff {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin (d + 1))} {t u : ℝ} :
    foliationCurve ω x t = foliationCurve ω y u ↔ x = y ∧ t = u := by
  constructor
  · intro h
    have ht : t = u := by
      simpa using congrArg ambientTransverse h
    have hx' : sliceHoriz x = sliceHoriz y := by
      simpa using congrArg ambientHoriz h
    have hax : sliceVert x + ω (sliceHoriz x) t - ω (sliceHoriz x) 0 =
        sliceVert y + ω (sliceHoriz y) u - ω (sliceHoriz y) 0 := by
      simpa using congrArg ambientAxis h
    rw [ht, hx'] at hax
    have hxn : sliceVert x = sliceVert y := by linarith
    have hxy : x = y := by
      rw [← mkSlice_sliceHoriz_sliceVert x, ← mkSlice_sliceHoriz_sliceVert y, hx', hxn]
    exact ⟨hxy, ht⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Distinct base points `x ≠ y` generate disjoint foliation curves. -/
theorem foliationCurve_disjoint {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin (d + 1))} (hxy : x ≠ y) :
    Disjoint (range (foliationCurve ω x)) (range (foliationCurve ω y)) := by
  rw [disjoint_left]
  rintro z ⟨t, rfl⟩ ⟨u, htu⟩
  exact hxy (foliationCurve_eq_iff.1 htu.symm).1

theorem foliationCurve_mem_frontier_epigraph_iff {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    foliationCurve ω x t ∈ frontier (epigraph ω) ↔ x ∈ frontier (axialSlice ω) := by
  rw [frontier_epigraph_eq hω, frontier_axialSlice_eq hω]
  simp only [mem_ofPred_eq, ambientAxis_foliationCurve, ambientHoriz_foliationCurve,
    ambientTransverse_foliationCurve]
  constructor <;> intro h <;> linarith

/-- A foliation curve meets `frontier (epigraph ω)` at some time iff the entire curve lies in
`frontier (epigraph ω)`. -/
theorem foliationCurve_mem_frontier_iff {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ∈ closure (axialSlice ω)) :
    (∃ t, foliationCurve ω x t ∈ frontier (epigraph ω)) ↔
      range (foliationCurve ω x) ⊆ frontier (epigraph ω) := by
  constructor
  · rintro ⟨t, ht⟩ y ⟨u, rfl⟩
    have hx_cases : x ∈ axialSlice ω ∨ x ∈ frontier (axialSlice ω) := by
      rwa [closure_eq_self_union_frontier] at hx
    rcases hx_cases with hx_int | hx_bd
    · exfalso
      have hbd : x ∈ frontier (axialSlice ω) :=
        (foliationCurve_mem_frontier_epigraph_iff hω x t).1 ht
      rw [frontier_axialSlice_eq hω] at hbd
      rw [mem_axialSlice] at hx_int
      have hbd' : sliceVert x = ω (sliceHoriz x) 0 := hbd
      linarith
    · exact (foliationCurve_mem_frontier_epigraph_iff hω x u).2 hx_bd
  · intro hsub
    exact ⟨0, hsub ⟨0, rfl⟩⟩

/-- When `ω` is `K`-Lipschitz on `WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`, the joint map
`(x, t) ↦ foliationCurve ω x t` is `(1 + 2 * K)`-Lipschitz on
`WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ)`. -/
theorem lipschitzWith_foliationCurve {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K : ℝ≥0}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd)) :
    LipschitzWith (1 + 2 * K)
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) ↦
        foliationCurve ω p.fst p.snd) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  let base : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) := p - q
  have hdiff : foliationCurve ω p.fst p.snd - foliationCurve ω q.fst q.snd =
      (ambientToSliceProd d).symm base +
        ((ω (sliceHoriz p.fst) p.snd - ω (sliceHoriz q.fst) q.snd) -
          (ω (sliceHoriz p.fst) 0 - ω (sliceHoriz q.fst) 0)) •
          EuclideanSpace.single (Fin.last d).castSucc 1 := by
    ext k
    induction k using Fin.lastCases with
    | last =>
      simp [base]
    | cast j =>
      induction j using Fin.lastCases with
      | last =>
        simp [base, sliceVert_def]
        ring
      | cast i =>
        simp [base, Fin.castSucc_inj, Fin.castSucc_ne_last]
  have hbase_norm : ‖(ambientToSliceProd d).symm base‖ = dist p q := by
    rw [LinearIsometryEquiv.norm_map, dist_eq_norm]
  have he_norm : ‖EuclideanSpace.single (Fin.last d).castSucc (1 : ℝ)‖ = 1 := by
    simp
  have hht_le :
      dist (WithLp.toLp 2 (sliceHoriz p.fst, p.snd))
        (WithLp.toLp 2 (sliceHoriz q.fst, q.snd)) ≤ dist p q := by
    let dht : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
      WithLp.toLp 2 (sliceHoriz (p.fst - q.fst), p.snd - q.snd)
    have hdht : WithLp.toLp 2 (sliceHoriz p.fst, p.snd) -
        WithLp.toLp 2 (sliceHoriz q.fst, q.snd) = dht := by
      apply (WithLp.ext_iff 2).2
      ext <;> simp [dht]
    rw [dist_eq_norm, dist_eq_norm, hdht, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2 dht, WithLp.prod_norm_sq_eq_of_L2 (p - q)]
    change ‖sliceHoriz (p.fst - q.fst)‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2 ≤
      ‖(p - q).fst‖ ^ 2 + ‖(p - q).snd‖ ^ 2
    have hhor : ‖sliceHoriz (p.fst - q.fst)‖ ^ 2 ≤ ‖p.fst - q.fst‖ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 (norm_sliceHoriz_le _)
    have hpq1 : (p - q).fst = p.fst - q.fst := by simp
    have hpq2 : (p - q).snd = p.snd - q.snd := by simp
    rw [hpq1, hpq2]
    linarith
  have hh0_le :
      dist (WithLp.toLp 2 (sliceHoriz p.fst, (0 : ℝ)))
        (WithLp.toLp 2 (sliceHoriz q.fst, (0 : ℝ))) ≤ dist p q := by
    let dh0 : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) :=
      WithLp.toLp 2 (sliceHoriz (p.fst - q.fst), (0 : ℝ))
    have hdh0 : WithLp.toLp 2 (sliceHoriz p.fst, (0 : ℝ)) -
        WithLp.toLp 2 (sliceHoriz q.fst, (0 : ℝ)) = dh0 := by
      apply (WithLp.ext_iff 2).2
      ext <;> simp [dh0]
    rw [dist_eq_norm, dist_eq_norm, hdh0, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2 dh0, WithLp.prod_norm_sq_eq_of_L2 (p - q)]
    change ‖sliceHoriz (p.fst - q.fst)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2 ≤
      ‖(p - q).fst‖ ^ 2 + ‖(p - q).snd‖ ^ 2
    have hhor : ‖sliceHoriz (p.fst - q.fst)‖ ^ 2 ≤ ‖p.fst - q.fst‖ ^ 2 :=
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.2 (norm_sliceHoriz_le _)
    have hpq1 : (p - q).fst = p.fst - q.fst := by simp
    rw [hpq1, norm_zero, zero_pow two_ne_zero, add_zero]
    linarith [sq_nonneg ‖(p - q).snd‖]
  have hω1 : |ω (sliceHoriz p.fst) p.snd - ω (sliceHoriz q.fst) q.snd| ≤
      (K : ℝ) * dist p q := by
    have h := hω.dist_le_mul (WithLp.toLp 2 (sliceHoriz p.fst, p.snd))
      (WithLp.toLp 2 (sliceHoriz q.fst, q.snd))
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hht_le K.coe_nonneg)
  have hω0 : |ω (sliceHoriz p.fst) 0 - ω (sliceHoriz q.fst) 0| ≤
      (K : ℝ) * dist p q := by
    have h := hω.dist_le_mul (WithLp.toLp 2 (sliceHoriz p.fst, (0 : ℝ)))
      (WithLp.toLp 2 (sliceHoriz q.fst, (0 : ℝ)))
    rw [Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hh0_le K.coe_nonneg)
  rw [dist_eq_norm, hdiff]
  calc
    ‖(ambientToSliceProd d).symm base +
        ((ω (sliceHoriz p.fst) p.snd - ω (sliceHoriz q.fst) q.snd) -
          (ω (sliceHoriz p.fst) 0 - ω (sliceHoriz q.fst) 0)) •
          EuclideanSpace.single (Fin.last d).castSucc 1‖
      ≤ ‖(ambientToSliceProd d).symm base‖ +
          ‖((ω (sliceHoriz p.fst) p.snd - ω (sliceHoriz q.fst) q.snd) -
            (ω (sliceHoriz p.fst) 0 - ω (sliceHoriz q.fst) 0)) •
            EuclideanSpace.single (Fin.last d).castSucc 1‖ := norm_add_le _ _
    _ = dist p q + |(ω (sliceHoriz p.fst) p.snd - ω (sliceHoriz q.fst) q.snd) -
          (ω (sliceHoriz p.fst) 0 - ω (sliceHoriz q.fst) 0)| := by
          rw [hbase_norm, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
    _ ≤ dist p q + (|ω (sliceHoriz p.fst) p.snd - ω (sliceHoriz q.fst) q.snd| +
          |ω (sliceHoriz p.fst) 0 - ω (sliceHoriz q.fst) 0|) := by
          gcongr; exact abs_sub _ _
    _ ≤ dist p q + ((K : ℝ) * dist p q + (K : ℝ) * dist p q) := by gcongr
    _ = ((1 + 2 * K : ℝ≥0) : ℝ) * dist p q := by push_cast; ring

/-- The foliation curves `{Γ_x : x ∈ closure (axialSlice ω)}` partition `closure (epigraph ω)`.
-/
theorem biUnion_range_foliationCurve {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) :
    (⋃ x ∈ closure (axialSlice ω), range (foliationCurve ω x)) = closure (epigraph ω) := by
  ext y
  simp only [mem_iUnion, mem_range, exists_prop]
  constructor
  · rintro ⟨x, hx, t, rfl⟩
    exact foliationCurve_mem_closure_epigraph hω hx t
  · intro hy
    rw [closure_epigraph_eq hω] at hy
    let t := ambientTransverse y
    let x := mkSlice (ambientHoriz y) (ambientAxis y - ω (ambientHoriz y) t + ω (ambientHoriz y) 0)
    refine ⟨x, ?_, t, ?_⟩
    · rw [closure_axialSlice_eq hω]
      change ω (sliceHoriz x) 0 ≤ sliceVert x
      simp only [x, sliceHoriz_mkSlice, sliceVert_mkSlice]
      linarith [show ω (ambientHoriz y) t ≤ ambientAxis y from hy]
    · rw [foliationCurve_def]
      simp only [x, t, sliceHoriz_mkSlice, sliceVert_mkSlice]
      rw [show ambientAxis y - ω (ambientHoriz y) (ambientTransverse y) +
          ω (ambientHoriz y) 0 + ω (ambientHoriz y) (ambientTransverse y) -
          ω (ambientHoriz y) 0 = ambientAxis y by ring,
        mkAmbient_ambientHoriz_ambientAxis_ambientTransverse]

end FoliationCurves

section DeformationFlow

variable {d : ℕ}

/-! ### Deformation flow `Φ[f]`, Jacobian, and area formula (Eqs. (2.3)–(2.5)) -/

/-- One-parameter deformation flow `Φ[f](x, t) = Γ_x(t f(x))`. -/
def deformationFlow (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : EuclideanSpace ℝ (Fin (d + 2)) :=
  foliationCurve ω x (t * f x)

/-- Definitional equation for `deformationFlow`. -/
theorem deformationFlow_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    deformationFlow ω f x t = foliationCurve ω x (t * f x) := by
  rfl

@[simp, grind =]
theorem ambientHoriz_deformationFlow (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientHoriz (deformationFlow ω f x t) = sliceHoriz x := by
  simp [deformationFlow]

@[simp, grind =]
theorem ambientAxis_deformationFlow (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientAxis (deformationFlow ω f x t) =
      sliceVert x + ω (sliceHoriz x) (t * f x) - ω (sliceHoriz x) 0 := by
  simp [deformationFlow]

@[simp, grind =]
theorem ambientTransverse_deformationFlow (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    ambientTransverse (deformationFlow ω f x t) = t * f x := by
  simp [deformationFlow]

@[simp]
theorem deformationFlow_zero_time (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    deformationFlow ω f x 0 = embedSlice x := by
  simp [deformationFlow]

theorem deformationFlow_eq_of_eq_zero {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hf : f x = 0) (t : ℝ) :
    deformationFlow ω f x t = embedSlice x := by
  simp [deformationFlow, hf]

theorem deformationFlow_eq_of_notMem_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx_clos : x ∈ closure (axialSlice ω)) (hx_supp : x ∉ sliceSupport ω f) (t : ℝ) :
    deformationFlow ω f x t = embedSlice x :=
  deformationFlow_eq_of_eq_zero (eq_zero_of_notMem_sliceSupport hx_clos hx_supp) t

/-- For every fixed `t`, the deformation flow `x ↦ Φ[f](x, t)` is globally injective. -/
theorem injective_deformationFlow (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) :
    Function.Injective (fun x ↦ deformationFlow ω f x t) := fun _ _ h ↦
  (foliationCurve_eq_iff.1 h).1

/-- For every fixed `t` and set `s`, `x ↦ Φ[f](x, t)` is injective on `s`. -/
theorem deformationFlow_injOn (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin (d + 1)))) :
    InjOn (fun x ↦ deformationFlow ω f x t) s :=
  (injective_deformationFlow ω f t).injOn

/-- The deformation flow maps `axialSlice ω` into `epigraph ω`. -/
theorem deformationFlow_mapsTo_epigraph (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) :
    MapsTo (fun x ↦ deformationFlow ω f x t) (axialSlice ω) (epigraph ω) := fun _ hx ↦
  foliationCurve_mem_epigraph hx _

/-- Free-boundary preservation: the deformation flow maps `frontier (axialSlice ω)` into
`frontier (epigraph ω)`. -/
theorem deformationFlow_mapsTo_frontier {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) :
    MapsTo (fun x ↦ deformationFlow ω f x t) (frontier (axialSlice ω)) (frontier (epigraph ω)) :=
  fun x hx ↦ (foliationCurve_mem_frontier_epigraph_iff hω x (t * f x)).2 hx

/-- If `ω` is `K`-Lipschitz and `f` is `L`-Lipschitz on `s`, then `x ↦ Φ[f](x, t)` is
`((1 + 2 * K) * (1 + ‖t‖₊ * L))`-Lipschitz on `s`. -/
theorem lipschitzOnWith_deformationFlow {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {s : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd))
    (hf : LipschitzOnWith L f s) (t : ℝ) :
    LipschitzOnWith ((1 + 2 * K) * (1 + ‖t‖₊ * L))
      (fun x ↦ deformationFlow ω f x t) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h1 : dist (deformationFlow ω f x t) (deformationFlow ω f y t) ≤
      ((1 + 2 * K : ℝ≥0) : ℝ) *
        dist (WithLp.toLp 2 (x, t * f x)) (WithLp.toLp 2 (y, t * f y)) := by
    simpa only [deformationFlow_def, WithLp.toLp_fst, WithLp.toLp_snd] using
      (lipschitzWith_foliationCurve hω).dist_le_mul
        (WithLp.toLp 2 (x, t * f x)) (WithLp.toLp 2 (y, t * f y))
  let dxy : WithLp 2 (EuclideanSpace ℝ (Fin (d + 1)) × ℝ) :=
    WithLp.toLp 2 (x - y, t * (f x - f y))
  have hdxy : WithLp.toLp 2 (x, t * f x) - WithLp.toLp 2 (y, t * f y) = dxy := by
    apply (WithLp.ext_iff 2).2
    ext <;> simp [dxy, mul_sub]
  have hle : dist (WithLp.toLp 2 (x, t * f x)) (WithLp.toLp 2 (y, t * f y)) ≤
      ‖x - y‖ + ‖t * (f x - f y)‖ := by
    rw [dist_eq_norm, hdxy, ← sq_le_sq₀ (norm_nonneg _) (by positivity),
      WithLp.prod_norm_sq_eq_of_L2 dxy]
    change ‖x - y‖ ^ 2 + ‖t * (f x - f y)‖ ^ 2 ≤ (‖x - y‖ + ‖t * (f x - f y)‖) ^ 2
    nlinarith [norm_nonneg (x - y), norm_nonneg (t * (f x - f y))]
  have hfxy : ‖t * (f x - f y)‖ ≤ (‖t‖₊ * L : ℝ) * ‖x - y‖ := by
    simp only [norm_mul, Real.norm_eq_abs, ← Real.dist_eq, coe_nnNorm]
    calc |t| * dist (f x) (f y)
        ≤ |t| * ((L : ℝ) * dist x y) := by
          gcongr; exact hf.dist_le_mul x hx y hy
      _ = (|t| * (L : ℝ)) * ‖x - y‖ := by rw [dist_eq_norm, mul_assoc]
  have h2 : dist (WithLp.toLp 2 (x, t * f x)) (WithLp.toLp 2 (y, t * f y)) ≤
      ((1 + ‖t‖₊ * L : ℝ≥0) : ℝ) * dist x y := by
    calc dist (WithLp.toLp 2 (x, t * f x)) (WithLp.toLp 2 (y, t * f y))
        ≤ ‖x - y‖ + ‖t * (f x - f y)‖ := hle
      _ ≤ ‖x - y‖ + (‖t‖₊ * L : ℝ) * ‖x - y‖ := by gcongr
      _ = ((1 + ‖t‖₊ * L : ℝ≥0) : ℝ) * dist x y := by rw [dist_eq_norm]; push_cast; ring
  calc dist (deformationFlow ω f x t) (deformationFlow ω f y t)
      ≤ ((1 + 2 * K : ℝ≥0) : ℝ) *
          dist (WithLp.toLp 2 (x, t * f x)) (WithLp.toLp 2 (y, t * f y)) := h1
    _ ≤ ((1 + 2 * K : ℝ≥0) : ℝ) * (((1 + ‖t‖₊ * L : ℝ≥0) : ℝ) * dist x y) := by
        gcongr
    _ = (((1 + 2 * K) * (1 + ‖t‖₊ * L) : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

/-- If `ω` is `K`-Lipschitz and `f` is globally `L`-Lipschitz, then `x ↦ Φ[f](x, t)` is
globally `((1 + 2 * K) * (1 + ‖t‖₊ * L))`-Lipschitz. -/
theorem lipschitzWith_deformationFlow {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd))
    (hf : LipschitzWith L f) (t : ℝ) :
    LipschitzWith ((1 + 2 * K) * (1 + ‖t‖₊ * L))
      (fun x ↦ deformationFlow ω f x t) :=
  lipschitzOnWith_univ.1 (lipschitzOnWith_deformationFlow hω hf.lipschitzOnWith t)

/-- The `n`-dimensional geometric Jacobian `J[f](x, t)` of `x ↦ Φ[f](x, t)` at `x`. -/
noncomputable def flowJacobian (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) : ℝ :=
  (fderiv ℝ (fun y ↦ deformationFlow ω f y t) x).normDet

/-- Definitional equation for `flowJacobian`. -/
theorem flowJacobian_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    flowJacobian ω f x t = (fderiv ℝ (fun y ↦ deformationFlow ω f y t) x).normDet := by
  rfl

theorem flowJacobian_nonneg (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    0 ≤ flowJacobian ω f x t :=
  LinearMap.normDet_nonneg _

/-- Gram-matrix determinant formula `J[f](x, t) = √(det (DΦᵀ DΦ))`. -/
theorem flowJacobian_eq_sqrt_det_gram (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (t : ℝ) :
    flowJacobian ω f x t = Real.sqrt (Matrix.gram ℝ (fun j : Fin (d + 1) ↦
      fderiv ℝ (fun y ↦ deformationFlow ω f y t) x (EuclideanSpace.single j 1))).det := by
  have hsq := (fderiv ℝ (fun y ↦ deformationFlow ω f y t) x).toLinearMap.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ)
  simp only [RCLike.ofReal_real_eq_id, id_eq, EuclideanSpace.basisFun_apply] at hsq
  rw [← Real.sqrt_sq (flowJacobian_nonneg ω f x t), flowJacobian_def]
  exact congrArg Real.sqrt hsq

/-- Identity (2.4) (`ArXiv_resub_14_09_25.tex:285–286`):
at `t = 0`, `J[f](x, 0) = 1` for all `x`. -/
@[simp]
theorem flowJacobian_zero_time (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    flowJacobian ω f x 0 = 1 := by
  have hfn : (fun y ↦ deformationFlow ω f y 0) = embedSliceL d := by
    ext y
    simp
  have hlin : (embedSliceL d).toLinearMap = (embedSliceₗᵢ d).toLinearMap := by ext x; simp
  rw [flowJacobian_def, hfn, (embedSliceL d).hasFDerivAt.fderiv, hlin]
  exact (embedSliceₗᵢ d).normDet_eq_one

/-- Outside `sliceSupport ω f` inside the open slice `axialSlice ω`, `J[f](x, t) = 1`. -/
theorem flowJacobian_eq_one_of_notMem_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ axialSlice ω \ sliceSupport ω f) (t : ℝ) :
    flowJacobian ω f x t = 1 := by
  have hev : (fun y ↦ deformationFlow ω f y t) =ᶠ[𝓝 x] embedSliceL d := by
    filter_upwards [eventuallyEq_zero_of_notMem_sliceSupport hω hx] with y hy
    rw [deformationFlow_eq_of_eq_zero hy t, embedSliceL_apply]
  have hlin : (embedSliceL d).toLinearMap = (embedSliceₗᵢ d).toLinearMap := by ext x; simp
  rw [flowJacobian_def, Filter.EventuallyEq.fderiv_eq hev, (embedSliceL d).hasFDerivAt.fderiv, hlin]
  exact (embedSliceₗᵢ d).normDet_eq_one

/-- The deformed slice `Σ_t[f] = Φ[f](Σ, t)`. -/
def deformedSlice (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 2))) :=
  (fun x ↦ deformationFlow ω f x t) '' axialSlice ω

/-- Definitional equation for `deformedSlice`. -/
theorem deformedSlice_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) :
    deformedSlice ω f t = (fun x ↦ deformationFlow ω f x t) '' axialSlice ω := by
  rfl

/-- Deformed area `A[f](t) = ℋ^n(Φ[f](Σ ∩ spt(f), t))`. -/
noncomputable def deformedArea (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) : ℝ :=
  (μHE[d + 1] ((fun x ↦ deformationFlow ω f x t) ''
    (axialSlice ω ∩ sliceSupport ω f))).toReal

/-- Definitional equation for `deformedArea`. -/
theorem deformedArea_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (t : ℝ) :
    deformedArea ω f t = (μHE[d + 1] ((fun x ↦ deformationFlow ω f x t) ''
      (axialSlice ω ∩ sliceSupport ω f))).toReal := by
  rfl

private theorem continuous_uncurry_of_lipschitzWith {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {K : ℝ≥0}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd)) :
    Continuous (Function.uncurry ω) := by
  have h : Function.uncurry ω =
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd) ∘
        WithLp.toLp 2 := rfl
  rw [h]
  exact hω.continuous.comp (WithLp.prod_continuous_toLp 2 _ _)

private theorem areaFormula_aux {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K L : ℝ≥0}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (axialSlice ω)))
    (hf_supp : HasCompactSupport (fun x : closure (axialSlice ω) ↦ f x)) (t : ℝ) :
    IntegrableOn (fun x ↦ flowJacobian ω f x t) (axialSlice ω ∩ sliceSupport ω f) volume ∧
      μHE[d + 1] ((fun x ↦ deformationFlow ω f x t) '' (axialSlice ω ∩ sliceSupport ω f)) =
        ∫⁻ x in axialSlice ω ∩ sliceSupport ω f, ENNReal.ofReal (flowJacobian ω f x t) := by
  have hωc : Continuous (Function.uncurry ω) := continuous_uncurry_of_lipschitzWith hω
  let s : Set (EuclideanSpace ℝ (Fin (d + 1))) := axialSlice ω ∩ sliceSupport ω f
  have hs_meas : MeasurableSet s :=
    (isOpen_axialSlice hωc).measurableSet.inter (measurableSet_sliceSupport ω f)
  obtain ⟨f_ext, hf_ext_lip, hf_ext_eq⟩ := hf_lip.extend_real
  let M : ℝ≥0 := (1 + 2 * K) * (1 + ‖t‖₊ * L)
  have hΦ_lip : LipschitzWith M (fun x ↦ deformationFlow ω f_ext x t) :=
    lipschitzWith_deformationFlow hω hf_ext_lip t
  have hΦ_inj : InjOn (fun x ↦ deformationFlow ω f_ext x t) s :=
    deformationFlow_injOn ω f_ext t s
  have himg_eq : (fun x ↦ deformationFlow ω f_ext x t) '' s =
      (fun x ↦ deformationFlow ω f x t) '' s := by
    refine image_congr fun x hx ↦ ?_
    rw [deformationFlow_def, deformationFlow_def, hf_ext_eq (subset_closure hx.1)]
  have hfderiv_eq : ∀ x ∈ s,
      (fderiv ℝ (fun y ↦ deformationFlow ω f_ext y t) x).normDet = flowJacobian ω f x t := by
    intro x hx
    have hev : (fun y ↦ deformationFlow ω f_ext y t) =ᶠ[𝓝 x]
        (fun y ↦ deformationFlow ω f y t) := by
      filter_upwards [(isOpen_axialSlice hωc).mem_nhds hx.1] with y hy
      rw [deformationFlow_def, deformationFlow_def, hf_ext_eq (subset_closure hy)]
    rw [flowJacobian_def, Filter.EventuallyEq.fderiv_eq hev]
  have hlint : μHE[d + 1] ((fun x ↦ deformationFlow ω f x t) '' s) =
      ∫⁻ x in s, ENNReal.ofReal (flowJacobian ω f x t) := by
    have harea := hΦ_lip.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hs_meas hΦ_inj
    rw [finrank_euclideanSpace_fin, himg_eq] at harea
    rw [← harea]
    exact (setLIntegral_congr_fun hs_meas fun x hx ↦ by rw [hfderiv_eq x hx]).symm
  have hs_fin : volume s < ⊤ :=
    (measure_mono inter_subset_right).trans_lt (isCompact_sliceSupport hf_supp).measure_lt_top
  have himg_fin : μHE[d + 1] ((fun x ↦ deformationFlow ω f x t) '' s) < ⊤ := by
    rw [← himg_eq]
    have hle := hΦ_lip.lipschitzOnWith.euclideanHausdorffMeasure_image_le (d + 1) (s := s)
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume] at hle
    exact hle.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hs_fin)
  have hmeas_jac : Measurable (fun x ↦ flowJacobian ω f x t) :=
    ContinuousLinearMap.continuous_normDet.measurable.comp
      (measurable_fderiv ℝ (fun y ↦ deformationFlow ω f y t))
  have hfin_int : ∫⁻ x in s, ‖flowJacobian ω f x t‖ₑ < ⊤ := by
    have hcongr : ∫⁻ x in s, ‖flowJacobian ω f x t‖ₑ =
        ∫⁻ x in s, ENNReal.ofReal (flowJacobian ω f x t) := by
      refine setLIntegral_congr_fun hs_meas fun x _ ↦ ?_
      exact Real.eNorm_of_nonneg (flowJacobian_nonneg ω f x t)
    rw [hcongr, ← hlint]
    exact himg_fin
  exact ⟨⟨hmeas_jac.aestronglyMeasurable, hfin_int⟩, hlint⟩

/-- Integrability of `flowJacobian ω f · t` on `axialSlice ω ∩ sliceSupport ω f`. -/
theorem integrableOn_flowJacobian {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K L : ℝ≥0}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (axialSlice ω)))
    (hf_supp : HasCompactSupport (fun x : closure (axialSlice ω) ↦ f x)) (t : ℝ) :
    IntegrableOn (fun x ↦ flowJacobian ω f x t) (axialSlice ω ∩ sliceSupport ω f) volume :=
  (areaFormula_aux hω hf_lip hf_supp t).1

/-- Extended area formula: `μHE[d + 1]` of the deformed support slice equals the `lintegral` of
`flowJacobian`. -/
theorem euclideanHausdorffMeasure_deformedSlice_inter_support_eq_lintegral
    {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K L : ℝ≥0}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (axialSlice ω)))
    (hf_supp : HasCompactSupport (fun x : closure (axialSlice ω) ↦ f x)) (t : ℝ) :
    μHE[d + 1] ((fun x ↦ deformationFlow ω f x t) '' (axialSlice ω ∩ sliceSupport ω f)) =
      ∫⁻ x in axialSlice ω ∩ sliceSupport ω f, ENNReal.ofReal (flowJacobian ω f x t) :=
  (areaFormula_aux hω hf_lip hf_supp t).2

/-- Area formula (2.5) (`ArXiv_resub_14_09_25.tex:293–295`) on
`axialSlice ω ∩ sliceSupport ω f`:
`A[f](t) = ∫ x in axialSlice ω ∩ sliceSupport ω f, J[f](x, t)`. -/
theorem deformedArea_eq_integral {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K L : ℝ≥0}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (axialSlice ω)))
    (hf_supp : HasCompactSupport (fun x : closure (axialSlice ω) ↦ f x)) (t : ℝ) :
    deformedArea ω f t =
      ∫ x in axialSlice ω ∩ sliceSupport ω f, flowJacobian ω f x t := by
  have hint := integrableOn_flowJacobian hω hf_lip hf_supp t
  have hlint :=
    euclideanHausdorffMeasure_deformedSlice_inter_support_eq_lintegral hω hf_lip hf_supp t
  rw [deformedArea_def, hlint]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x ↦ flowJacobian_nonneg ω f x t)
    hint.aestronglyMeasurable).symm

/-- At `t = 0`, `A[f](0) = volume.real (axialSlice ω ∩ sliceSupport ω f)`. -/
theorem deformedArea_zero (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    deformedArea ω f 0 = volume.real (axialSlice ω ∩ sliceSupport ω f) := by
  have himg : (fun x ↦ deformationFlow ω f x 0) '' (axialSlice ω ∩ sliceSupport ω f) =
      embedSlice '' (axialSlice ω ∩ sliceSupport ω f) := by
    refine image_congr fun x _ ↦ deformationFlow_zero_time ω f x
  rw [deformedArea_def, himg, isometry_embedSlice.euclideanHausdorffMeasure_image,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, measureReal_def]

/-- Area formula (2.5) (`ArXiv_resub_14_09_25.tex:293–295`) on `sliceSupport ω f`:
`A[f](t) = ∫ x in sliceSupport ω f, J[f](x, t)`. -/
theorem deformedArea_eq_integral_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {K L : ℝ≥0}
    (hω : LipschitzWith K
      (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ↦ ω p.fst p.snd))
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hf_lip : LipschitzOnWith L f (closure (axialSlice ω)))
    (hf_supp : HasCompactSupport (fun x : closure (axialSlice ω) ↦ f x)) (t : ℝ) :
    deformedArea ω f t = ∫ x in sliceSupport ω f, flowJacobian ω f x t := by
  have hωc : Continuous (Function.uncurry ω) := continuous_uncurry_of_lipschitzWith hω
  have hae : (axialSlice ω ∩ sliceSupport ω f : Set (EuclideanSpace ℝ (Fin (d + 1)))) =ᵐ[volume]
      sliceSupport ω f := by
    rw [ae_eq_set]
    have hempty : (axialSlice ω ∩ sliceSupport ω f) \ sliceSupport ω f = ∅ := by
      ext x; simp
    refine ⟨by rw [hempty, measure_empty], ?_⟩
    have hsub : sliceSupport ω f \ (axialSlice ω ∩ sliceSupport ω f) ⊆ frontier (axialSlice ω) := by
      intro x ⟨hx_supp, hx_not⟩
      have hx_clos : x ∈ closure (axialSlice ω) := sliceSupport_subset_closure ω f hx_supp
      have hx_not_slice : x ∉ axialSlice ω := fun h ↦ hx_not ⟨h, hx_supp⟩
      rw [closure_eq_self_union_frontier] at hx_clos
      exact hx_clos.resolve_left hx_not_slice
    exact measure_mono_null hsub (volume_frontier_axialSlice hωc)
  rw [deformedArea_eq_integral hω hf_lip hf_supp t, Measure.restrict_congr_set hae]

end DeformationFlow

section Variations

variable {d : ℕ}

/-! ### Lower-right first and second variations -/

/-- Lower-right first derivative `liminf_{t → 0⁺} (g(t) - g(0)) / t` in `EReal`. -/
noncomputable def lowerRightDeriv (g : ℝ → ℝ) : EReal :=
  Filter.liminf (fun t ↦ (((g t - g 0) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ))

/-- Lower-right second derivative `2 liminf_{t → 0⁺} (g(t) - g(0)) / t²` in `EReal`. -/
noncomputable def lowerRightSecondDeriv (g : ℝ → ℝ) : EReal :=
  (2 : EReal) * Filter.liminf (fun t ↦ (((g t - g 0) / t ^ 2 : ℝ) : EReal)) (𝓝[>] (0 : ℝ))

/-- Area functional parametrized by `s = t²`: `𝒜[f](s) = A[f](√s)`. -/
noncomputable def squaredArea (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (s : ℝ) : ℝ :=
  deformedArea ω f (Real.sqrt s)

/-- Definitional equation for `lowerRightDeriv`. -/
theorem lowerRightDeriv_def (g : ℝ → ℝ) :
    lowerRightDeriv g =
      Filter.liminf (fun t ↦ (((g t - g 0) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  rfl

/-- Definitional equation for `lowerRightSecondDeriv`. -/
theorem lowerRightSecondDeriv_def (g : ℝ → ℝ) :
    lowerRightSecondDeriv g =
      (2 : EReal) * Filter.liminf (fun t ↦ (((g t - g 0) / t ^ 2 : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) := by
  rfl

/-- Definitional equation for `squaredArea`. -/
theorem squaredArea_def (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) (s : ℝ) :
    squaredArea ω f s = deformedArea ω f (Real.sqrt s) := by
  rfl

@[simp]
theorem squaredArea_zero (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    squaredArea ω f 0 = deformedArea ω f 0 := by
  simp [squaredArea]

private theorem tendsto_sqrt_nhdsWithin_zero :
    Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using Real.continuous_sqrt.tendsto 0
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact Real.sqrt_pos.2 hs

private theorem tendsto_sq_nhdsWithin_zero :
    Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).tendsto 0
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact sq_pos_of_pos ht

private theorem liminf_sq_eq_liminf_sqrt (g : ℝ → ℝ) :
    Filter.liminf (fun t ↦ (((g t - g 0) / t ^ 2 : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) =
      lowerRightDeriv (fun s ↦ g (Real.sqrt s)) := by
  let F : ℝ → EReal := fun t ↦ (((g t - g 0) / t ^ 2 : ℝ) : EReal)
  have hcongr : (fun s ↦ (((g (Real.sqrt s) - g (Real.sqrt 0)) / s : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
      F ∘ Real.sqrt := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp [F, Real.sq_sqrt hs.le]
  have h1 : Filter.liminf F (𝓝[>] 0) ≤ Filter.liminf (F ∘ Real.sqrt) (𝓝[>] 0) :=
    tendsto_sqrt_nhdsWithin_zero.liminf_le_liminf_comp
  have h2 : Filter.liminf (F ∘ Real.sqrt) (𝓝[>] 0) ≤ Filter.liminf F (𝓝[>] 0) := by
    have hcomp : ((F ∘ Real.sqrt) ∘ fun t : ℝ ↦ t ^ 2) =ᶠ[𝓝[>] (0 : ℝ)] F := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [F, Real.sqrt_sq ht.le]
    calc Filter.liminf (F ∘ Real.sqrt) (𝓝[>] 0)
        ≤ Filter.liminf ((F ∘ Real.sqrt) ∘ fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) :=
          tendsto_sq_nhdsWithin_zero.liminf_le_liminf_comp
      _ = Filter.liminf F (𝓝[>] 0) := Filter.liminf_congr hcomp
  rw [lowerRightDeriv_def, Filter.liminf_congr hcongr]
  exact le_antisymm h1 h2

/-- General identity `∂_t^2 g(0⁺) = 2 ∂_s (g ∘ √)(0⁺)` in `EReal` for every `g : ℝ → ℝ`. -/
theorem lowerRightSecondDeriv_eq_two_mul_lowerRightDeriv_sqrt (g : ℝ → ℝ) :
    lowerRightSecondDeriv g = (2 : EReal) * lowerRightDeriv (fun s ↦ g (Real.sqrt s)) := by
  rw [lowerRightSecondDeriv_def, liminf_sq_eq_liminf_sqrt]

/-- Identity `∂_t^{2,+} A[f](0⁺) = 2 ∂_s⁺ 𝒜[f](0⁺)`. -/
theorem lowerRightSecondDeriv_deformedArea_eq_two_mul_lowerRightDeriv_squaredArea
    (ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    lowerRightSecondDeriv (deformedArea ω f) = (2 : EReal) * lowerRightDeriv (squaredArea ω f) :=
  lowerRightSecondDeriv_eq_two_mul_lowerRightDeriv_sqrt (deformedArea ω f)

/-- If `lowerRightDeriv (fun s ↦ g (Real.sqrt s))` is finite (`≠ ⊤` and `≠ ⊥`), then
`lowerRightDeriv g = 0`. -/
theorem lowerRightDeriv_eq_zero_of_lowerRightDeriv_squared_ne_top_ne_bot {g : ℝ → ℝ}
    (hne_top : lowerRightDeriv (fun s ↦ g (Real.sqrt s)) ≠ ⊤)
    (hne_bot : lowerRightDeriv (fun s ↦ g (Real.sqrt s)) ≠ ⊥) :
    lowerRightDeriv g = 0 := by
  let L := Filter.liminf (fun t ↦ (((g t - g 0) / t ^ 2 : ℝ) : EReal)) (𝓝[>] (0 : ℝ))
  have hL : L = lowerRightDeriv (fun s ↦ g (Real.sqrt s)) := liminf_sq_eq_liminf_sqrt g
  have hL_ne_top : L ≠ ⊤ := hL ▸ hne_top
  have hL_ne_bot : L ≠ ⊥ := hL ▸ hne_bot
  have hlow : (0 : EReal) ≤ lowerRightDeriv g := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, (a : EReal) < L := by
      rcases lt_or_eq_of_le (bot_le : ⊥ ≤ L) with hbot | hbot
      · rcases lt_or_eq_of_le (le_top : L ≤ ⊤) with htop | htop
        · obtain ⟨r, hr⟩ := EReal.exists_between_coe_real hbot
          exact ⟨r, hr.2⟩
        · exact ⟨0, by rw [htop]; exact EReal.coe_lt_top 0⟩
      · exact absurd hbot.symm hL_ne_bot
    have hev_a : ∀ᶠ t in 𝓝[>] (0 : ℝ), a < (g t - g 0) / t ^ 2 := by
      filter_upwards [Filter.eventually_lt_of_lt_liminf ha] with t ht
      exact EReal.coe_lt_coe_iff.1 ht
    have hge : ∀ ε : ℝ, 0 < ε → (-ε : EReal) ≤ lowerRightDeriv g := by
      intro ε hε
      have hat : ∀ᶠ t in 𝓝[>] (0 : ℝ), -ε < a * t := by
        have ht : Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Tendsto (fun t : ℝ ↦ a * t) (𝓝 0) (𝓝 0) := by
            simpa using (by fun_prop : Continuous fun t : ℝ ↦ a * t).tendsto 0
          exact hc.mono_left nhdsWithin_le_nhds
        exact ht.eventually (Ioi_mem_nhds (neg_lt_zero.2 hε))
      refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hev_a, hat, self_mem_nhdsWithin] with t ht_u ht_at (ht_pos : 0 < t)
      have hle_real : -ε ≤ (g t - g 0) / t := by
        have hmul : a * t < ((g t - g 0) / t ^ 2) * t := mul_lt_mul_of_pos_right ht_u ht_pos
        have hdiv : ((g t - g 0) / t ^ 2) * t = (g t - g 0) / t := by
          field_simp [ht_pos.ne']
        linarith
      exact EReal.coe_le_coe_iff.2 hle_real
    rcases le_or_gt (0 : EReal) (lowerRightDeriv g) with h | hlt
    · exact h
    · exfalso
      rcases eq_or_lt_of_le (bot_le : ⊥ ≤ lowerRightDeriv g) with hbot | hbot
      · have h1 := hge 1 one_pos
        rw [← hbot] at h1
        exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe (-1)))
      · have hcoe : ∃ r : ℝ, lowerRightDeriv g = r ∧ r < 0 := by
          induction hres : lowerRightDeriv g using EReal.rec with
          | bot => exact absurd hres hbot.ne'
          | coe r =>
            refine ⟨r, rfl, ?_⟩
            rw [hres] at hlt
            exact EReal.coe_lt_coe_iff.1 (by simpa using hlt)
          | top =>
            rw [hres] at hlt
            exact absurd hlt (not_lt_of_ge le_top)
        obtain ⟨r, hr_eq, hr_neg⟩ := hcoe
        have h1 := hge (-r / 2) (by linarith)
        rw [hr_eq, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
        linarith
  have hhigh : lowerRightDeriv g ≤ 0 := by
    obtain ⟨b, hb⟩ : ∃ b : ℝ, L < (b : EReal) := by
      rcases lt_or_eq_of_le (le_top : L ≤ ⊤) with htop | htop
      · rcases lt_or_eq_of_le (bot_le : ⊥ ≤ L) with hbot | hbot
        · obtain ⟨r, hr⟩ := EReal.exists_between_coe_real htop
          exact ⟨r, hr.1⟩
        · exact ⟨0, by rw [← hbot]; exact EReal.bot_lt_coe 0⟩
      · exact absurd htop hL_ne_top
    have hfreq_b : ∃ᶠ t in 𝓝[>] (0 : ℝ), (g t - g 0) / t ^ 2 < b := by
      refine (Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hb).mono fun t ht ↦ ?_
      exact EReal.coe_lt_coe_iff.1 ht
    have hle : ∀ ε : ℝ, 0 < ε → lowerRightDeriv g ≤ (ε : EReal) := by
      intro ε hε
      have hbt : ∀ᶠ t in 𝓝[>] (0 : ℝ), b * t < ε := by
        have ht : Tendsto (fun t : ℝ ↦ b * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Tendsto (fun t : ℝ ↦ b * t) (𝓝 0) (𝓝 0) := by
            simpa using (by fun_prop : Continuous fun t : ℝ ↦ b * t).tendsto 0
          exact hc.mono_left nhdsWithin_le_nhds
        exact ht.eventually (Iio_mem_nhds hε)
      refine Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault)
      refine (hfreq_b.and_eventually (hbt.and self_mem_nhdsWithin)).mono ?_
      rintro t ⟨ht_u, ht_bt, ht_pos : 0 < t⟩
      have hle_real : (g t - g 0) / t ≤ ε := by
        have hmul : ((g t - g 0) / t ^ 2) * t < b * t := mul_lt_mul_of_pos_right ht_u ht_pos
        have hdiv : ((g t - g 0) / t ^ 2) * t = (g t - g 0) / t := by
          field_simp [ht_pos.ne']
        linarith
      exact EReal.coe_le_coe_iff.2 hle_real
    rcases le_or_gt (lowerRightDeriv g) (0 : EReal) with h | hgt
    · exact h
    · exfalso
      rcases eq_or_lt_of_le (le_top : lowerRightDeriv g ≤ ⊤) with htop | htop
      · have h1 := hle 1 one_pos
        rw [htop] at h1
        exact absurd h1 (not_le_of_gt (EReal.coe_lt_top 1))
      · have hcoe : ∃ r : ℝ, lowerRightDeriv g = r ∧ 0 < r := by
          induction hres : lowerRightDeriv g using EReal.rec with
          | bot =>
            rw [hres] at hgt
            exact absurd hgt (not_lt_of_ge bot_le)
          | coe r =>
            refine ⟨r, rfl, ?_⟩
            rw [hres] at hgt
            exact EReal.coe_lt_coe_iff.1 (by simpa using hgt)
          | top => exact absurd hres htop.ne
        obtain ⟨r, hr_eq, hr_pos⟩ := hcoe
        have h1 := hle (r / 2) (by linarith)
        rw [hr_eq, EReal.coe_le_coe_iff] at h1
        linarith
  exact le_antisymm hhigh hlow

/-- If `(g (√s) - g 0) / s → c` as `s → 0⁺`, then `lowerRightDeriv g = 0`. -/
theorem lowerRightDeriv_eq_zero_of_tendsto_squared {g : ℝ → ℝ} {c : ℝ}
    (hc : Tendsto (fun s ↦ (g (Real.sqrt s) - g 0) / s) (𝓝[>] 0) (𝓝 c)) :
    lowerRightDeriv g = 0 := by
  have hlim : lowerRightDeriv (fun s ↦ g (Real.sqrt s)) = (c : EReal) := by
    rw [lowerRightDeriv_def]
    have hc' : Tendsto (fun s ↦ (((g (Real.sqrt s) - g (Real.sqrt 0)) / s : ℝ) : EReal))
        (𝓝[>] 0) (𝓝 (c : EReal)) := by
      simpa only [Real.sqrt_zero] using EReal.tendsto_coe.2 hc
    exact hc'.liminf_eq
  exact lowerRightDeriv_eq_zero_of_lowerRightDeriv_squared_ne_top_ne_bot
    (hlim ▸ EReal.coe_ne_top c) (hlim ▸ EReal.coe_ne_bot c)

/-- If `(g (√s) - g 0) / s → c` as `s → 0⁺`, then `lowerRightSecondDeriv g = 2 c`. -/
theorem lowerRightSecondDeriv_eq_of_tendsto_squared {g : ℝ → ℝ} {c : ℝ}
    (hc : Tendsto (fun s ↦ (g (Real.sqrt s) - g 0) / s) (𝓝[>] 0) (𝓝 c)) :
    lowerRightSecondDeriv g = (2 : EReal) * (c : EReal) := by
  rw [lowerRightSecondDeriv_eq_two_mul_lowerRightDeriv_sqrt, lowerRightDeriv_def]
  have hc' : Tendsto (fun s ↦ (((g (Real.sqrt s) - g (Real.sqrt 0)) / s : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 (c : EReal)) := by
    simpa only [Real.sqrt_zero] using EReal.tendsto_coe.2 hc
  rw [hc'.liminf_eq]

/-- Vanishing of the first lower-right variation of `deformedArea ω f` whenever
`lowerRightDeriv (squaredArea ω f)` is finite. -/
theorem lowerRightDeriv_deformedArea_eq_zero_of_ne_top_ne_bot
    {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hne_top : lowerRightDeriv (squaredArea ω f) ≠ ⊤)
    (hne_bot : lowerRightDeriv (squaredArea ω f) ≠ ⊥) :
    lowerRightDeriv (deformedArea ω f) = 0 :=
  lowerRightDeriv_eq_zero_of_lowerRightDeriv_squared_ne_top_ne_bot hne_top hne_bot

/-- Vanishing of the first lower-right variation of `deformedArea ω f` when
`(squaredArea ω f s - squaredArea ω f 0) / s` converges as `s → 0⁺`. -/
theorem lowerRightDeriv_deformedArea_eq_zero_of_tendsto
    {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {c : ℝ}
    (hc : Tendsto (fun s ↦ (squaredArea ω f s - squaredArea ω f 0) / s) (𝓝[>] 0) (𝓝 c)) :
    lowerRightDeriv (deformedArea ω f) = 0 := by
  have hc' : Tendsto (fun s ↦ (deformedArea ω f (Real.sqrt s) - deformedArea ω f 0) / s)
      (𝓝[>] 0) (𝓝 c) := by
    simpa only [squaredArea_def, Real.sqrt_zero] using hc
  exact lowerRightDeriv_eq_zero_of_tendsto_squared hc'

/-- At `t = 0`, `A[f](0) = volume.real (sliceSupport ω f)` when `ω` is continuous. -/
theorem deformedArea_zero_eq_volume_sliceSupport {ω : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hω : Continuous (Function.uncurry ω)) (f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    deformedArea ω f 0 = volume.real (sliceSupport ω f) := by
  have hae : (axialSlice ω ∩ sliceSupport ω f : Set (EuclideanSpace ℝ (Fin (d + 1)))) =ᵐ[volume]
      sliceSupport ω f := by
    rw [ae_eq_set]
    have hempty : (axialSlice ω ∩ sliceSupport ω f) \ sliceSupport ω f = ∅ := by
      ext x; simp
    refine ⟨by rw [hempty, measure_empty], ?_⟩
    have hsub : sliceSupport ω f \ (axialSlice ω ∩ sliceSupport ω f) ⊆ frontier (axialSlice ω) := by
      intro x ⟨hx_supp, hx_not⟩
      have hx_clos : x ∈ closure (axialSlice ω) := sliceSupport_subset_closure ω f hx_supp
      have hx_not_slice : x ∉ axialSlice ω := fun h ↦ hx_not ⟨h, hx_supp⟩
      rw [closure_eq_self_union_frontier] at hx_clos
      exact hx_clos.resolve_left hx_not_slice
    exact measure_mono_null hsub (volume_frontier_axialSlice hω)
  rw [deformedArea_zero, measureReal_congr hae]

end Variations

end Papers.arxiv_2502_21205

end
