module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.Geometry.Sphere.Covering
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rogers–Prosanov Sphere Colouring, Covering Arrays, and PVM Compactness
This module establishes the geometric, combinatorial, and operator-theoretic lemmas used in the
classical simulation of quantum CSP strategies (`arXiv:2503.23206v1`):
1. **Rogers–Prosanov Unit-Distance Sphere Colouring**:
   Using the exact Fubini slice formulas and dimension-uniform cap-volume asymptotics from
   `PaperLib.Geometry.Sphere.CapVolume` together with constructive spherical nets from
   `PaperLib.Geometry.Sphere.Covering`, we prove the two-stage greedy sphere cap covering theorem
   and deduce that the sphere `S(ρ, d)` of radius `ρ > 0` in `ℝ^d` admits a valid unit-distance
   colouring with `(2ρ + o(1))^(d - 1)` colours (and at most `2` colours whenever `0 < ρ ≤ 1 / 2`).
2. **Godbole–Skipper–Sunley Covering Matrices**:
   We formalize covering matrices over a finite alphabet `X` and prove their existence with
   `m = O_{r, |X|}(log₂ n)` columns via the first-moment / greedy counting method.
3. **Commuting Projection-Valued Measurements and Unitary/Orthonormal Basis Compactness**:
   We prove that every PVM on `ℂ^d` admits an orthonormal eigenbasis, that two commuting PVMs on
   `ℂ^d` coincide if and only if they share a common almost-eigenbasis at threshold
   `α = √((1 + √(1 - 1 / d²)) / 2)` (and also whenever their pairwise differences have operator
   norm strictly less than `1`), and that compactness of the space of orthonormal bases of `ℂ^d`
   yields a finite indicator family of orthonormal bases almost-diagonalizing every PVM on `ℂ^d`.
## Main declarations
* `Papers.arxiv_2503_23206.IsSphereUnitDistColoring`,
  `Papers.arxiv_2503_23206.IsSphereCapCover`, `Papers.arxiv_2503_23206.dist_lt_of_inner_ge`,
  `Papers.arxiv_2503_23206.disjoint_unitBallCap_of_lt_norm_sub`,
  `Papers.arxiv_2503_23206.exists_sphereCapCover_card_le`,
  `Papers.arxiv_2503_23206.thm_rogers_spheres_le_half`,
  `Papers.arxiv_2503_23206.rogersColorCount`,
  `Papers.arxiv_2503_23206.exists_sphereUnitDistColoring_rogersColorCount`,
  `Papers.arxiv_2503_23206.eventually_rogersColorCount_le`,
  `Papers.arxiv_2503_23206.thm_rogers_spheres`.
* `Papers.arxiv_2503_23206.IsCoveringMatrix`,
  `Papers.arxiv_2503_23206.IsInjectiveRowCoveringMatrix`,
  `Papers.arxiv_2503_23206.coveringMatrixCols`, `Papers.arxiv_2503_23206.thm_covering_matrix`.
* `Papers.arxiv_2503_23206.IsOrthogonalProj`, `Papers.arxiv_2503_23206.IsPVMFamily`,
  `Papers.arxiv_2503_23206.pvmThreshold`,
  `Papers.arxiv_2503_23206.eq_of_commute_of_norm_sub_lt_one`,
  `Papers.arxiv_2503_23206.lem_close_PVMs_means_equal`,
  `Papers.arxiv_2503_23206.lem_compactness_Ud`.
## Source correspondence
* Section 4.1: `IsSphereUnitDistColoring`, `IsSphereCapCover`,
  `dist_lt_of_inner_ge`, `exists_sphereCapCover_card_le`, `thm_rogers_spheres_le_half`,
  `rogersColorCount`, `eventually_rogersColorCount_le`, `thm_rogers_spheres`.
* Section 4.2:
  `IsOrthogonalProj`, `IsPVMFamily`, `pvmThreshold`, `eq_of_commute_of_norm_sub_lt_one`,
  `lem_close_PVMs_means_equal`, `lem_compactness_Ud`.
* Appendix B: `IsCoveringMatrix`, `IsInjectiveRowCoveringMatrix`,
  `coveringMatrixCols`, `thm_covering_matrix`.
## Formalization Notes
None.
-/
public section
noncomputable section
namespace Papers.arxiv_2503_23206
open Finset Filter MeasureTheory Metric Real Set
open scoped RealInnerProductSpace
/-! ### 1. Rogers–Prosanov Unit-Distance Sphere Colouring -/
/-- A map `c : EuclideanSpace ℝ (Fin d) → Fin m` is a valid unit-distance `m`-colouring of the
sphere `S(ρ, d) = Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ` if every pair of points on `S(ρ,
d)` at Euclidean distance `1` receives distinct colours. -/
def IsSphereUnitDistColoring (ρ : ℝ) (d m : ℕ) (c : EuclideanSpace ℝ (Fin d) → Fin m) : Prop :=
  ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ,
    ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ, ‖x - y‖ = 1 → c x ≠ c y
/-- Definitional unfolding of `IsSphereUnitDistColoring`. -/
theorem isSphereUnitDistColoring_def (ρ : ℝ) (d m : ℕ) (c : EuclideanSpace ℝ (Fin d) → Fin m) :
    IsSphereUnitDistColoring ρ d m c ↔ ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ, ‖x - y‖ = 1 → c x ≠ c y := Iff.rfl
/-- Characterization of `IsSphereUnitDistColoring` by distinct colours on unit-distance pairs. -/
@[simp, grind =] theorem isSphereUnitDistColoring_iff (ρ : ℝ) (d m : ℕ)
    (c : EuclideanSpace ℝ (Fin d) → Fin m) : IsSphereUnitDistColoring ρ d m c ↔
      ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ, ‖x - y‖ = 1 → c x ≠ c y := Iff.rfl
/-- On `S(1 / √2, d)`, any two orthogonal vectors lie at Euclidean distance `1`, so any valid
unit-distance colouring assigns them distinct colours. -/
theorem IsSphereUnitDistColoring.ne_of_orthogonal_inv_sqrt_two {d m : ℕ}
    {c : EuclideanSpace ℝ (Fin d) → Fin m} (hc : IsSphereUnitDistColoring (1 / Real.sqrt 2) d m c)
    {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt 2))
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (1 / Real.sqrt 2))
    (hxy : inner ℝ x y = 0) : c x ≠ c y := by
  refine hc x hx y hy ?_; have hx_norm : ‖x‖ = 1 / Real.sqrt 2 := by simpa using hx
  have hy_norm : ‖y‖ = 1 / Real.sqrt 2 := by simpa using hy
  have hsq : ‖x - y‖ ^ 2 = (1 : ℝ) ^ 2 := by
    rw [norm_sub_sq_real, hx_norm, hy_norm, hxy, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
/-- A finite set `centers` of vectors in `EuclideanSpace ℝ (Fin d)` is a spherical cap cover at
inner-product threshold `t` if every `v ∈ centers` is a unit vector and every unit vector `u ∈ S(1,
d)` has inner product at least `t` with some `v ∈ centers`. -/ def IsSphereCapCover (d : ℕ) (t : ℝ)
    (centers : Finset (EuclideanSpace ℝ (Fin d))) : Prop := (∀ v ∈ centers, ‖v‖ = 1) ∧
    ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ v ∈ centers, t ≤ inner ℝ u v
/-- Definitional unfolding of `IsSphereCapCover`. -/
theorem isSphereCapCover_def (d : ℕ) (t : ℝ) (centers : Finset (EuclideanSpace ℝ (Fin d))) :
    IsSphereCapCover d t centers ↔ (∀ v ∈ centers, ‖v‖ = 1) ∧
        ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ v ∈ centers, t ≤ inner ℝ u v :=
  Iff.rfl
/-- Characterization of `IsSphereCapCover`. -/
@[simp, grind =] theorem isSphereCapCover_iff (d : ℕ) (t : ℝ)
    (centers : Finset (EuclideanSpace ℝ (Fin d))) : IsSphereCapCover d t centers ↔
      (∀ v ∈ centers, ‖v‖ = 1) ∧ ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          ∃ v ∈ centers, t ≤ inner ℝ u v := Iff.rfl
/-- In dimension `d ≥ 1`, any spherical cap cover is nonempty. -/
theorem IsSphereCapCover.nonempty {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    {centers : Finset (EuclideanSpace ℝ (Fin d))} (hcov : IsSphereCapCover d t centers) :
    centers.Nonempty := by
  have hu : EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp
  obtain ⟨v, hv, _⟩ := hcov.2 _ hu; exact ⟨v, hv⟩
/-- If `‖u‖ = ρ`, `‖v‖ = 1`, `0 ≤ ρ`, `0 ≤ t`, and `ρ * t ≤ ⟪u, v⟫`, then `‖u - (ρ * t) • v‖ ^ 2 ≤
ρ ^ 2 * (1 - t ^ 2)`. -/ theorem norm_sub_smul_sq_le_of_inner_ge {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} {ρ t : ℝ}
    (hu : ‖u‖ = ρ) (hv : ‖v‖ = 1) (hρ : 0 ≤ ρ) (ht : 0 ≤ t)
    (huv : ρ * t ≤ inner ℝ u v) : ‖u - (ρ * t) • v‖ ^ 2 ≤ ρ ^ 2 * (1 - t ^ 2) := by
  rw [norm_sub_sq_real, hu, real_inner_smul_right, norm_smul, hv, mul_one,
    Real.norm_of_nonneg (mul_nonneg hρ ht)]
  nlinarith [mul_nonneg hρ ht]
/-- If `u, w ∈ S(ρ, d)` both have inner product at least `ρ * t` with a unit vector `v` (where `0 ≤
ρ` and `t ∈ [0, 1]`), then `‖u - w‖ ≤ 2 * ρ * √(1 - t ^ 2)`. -/
theorem norm_sub_le_two_mul_rho_mul_sqrt_of_inner_ge {d : ℕ}
    {u w v : EuclideanSpace ℝ (Fin d)} {ρ t : ℝ} (hu : ‖u‖ = ρ) (hw : ‖w‖ = ρ) (hv : ‖v‖ = 1)
    (hρ : 0 ≤ ρ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (huv : ρ * t ≤ inner ℝ u v) (hwv : ρ * t ≤ inner ℝ w v) :
    ‖u - w‖ ≤ 2 * ρ * Real.sqrt (1 - t ^ 2) := by
  have h1mt : 0 ≤ 1 - t ^ 2 := by nlinarith
  have hr_sq : ρ ^ 2 * (1 - t ^ 2) = (ρ * Real.sqrt (1 - t ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1mt]
  have hu_le : ‖u - (ρ * t) • v‖ ≤ ρ * Real.sqrt (1 - t ^ 2) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      ((norm_sub_smul_sq_le_of_inner_ge hu hv hρ ht0 huv).trans_eq hr_sq)
  have hw_le : ‖w - (ρ * t) • v‖ ≤ ρ * Real.sqrt (1 - t ^ 2) :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      ((norm_sub_smul_sq_le_of_inner_ge hw hv hρ ht0 hwv).trans_eq hr_sq)
  have htri : ‖u - w‖ ≤ ‖u - (ρ * t) • v‖ + ‖w - (ρ * t) • v‖ := by
    simpa [sub_sub_sub_cancel_right, norm_sub_rev (w - (ρ * t) • v)] using
      norm_sub_le (u - (ρ * t) • v) (w - (ρ * t) • v)
  linarith
/-- Geometric cap-diameter lemma: for `ρ > 1 / 2` and `√(1 - 1 / (4 * ρ ^ 2)) < t ≤ 1`, any two
points `u, w ∈ S(ρ, d)` satisfying `ρ * t ≤ ⟪u, v⟫` and `ρ * t ≤ ⟪w, v⟫` for a common unit vector
`v` have Euclidean distance strictly less than `1`. -/ theorem dist_lt_of_inner_ge {d : ℕ}
    {u w v : EuclideanSpace ℝ (Fin d)} {ρ t : ℝ}
    (hu : ‖u‖ = ρ) (hw : ‖w‖ = ρ) (hv : ‖v‖ = 1)
    (hρ : 1 / 2 < ρ) (ht : Real.sqrt (1 - 1 / (4 * ρ ^ 2)) < t) (ht1 : t ≤ 1)
    (huv : ρ * t ≤ inner ℝ u v) (hwv : ρ * t ≤ inner ℝ w v) : ‖u - w‖ < 1 := by
  have hρ_pos : 0 < ρ := (by linarith); have ht0 : 0 ≤ t := le_trans (Real.sqrt_nonneg _) ht.le
  have hle := norm_sub_le_two_mul_rho_mul_sqrt_of_inner_ge hu hw hv hρ_pos.le ht0 ht1 huv hwv
  have h4ρ : 1 < 4 * ρ ^ 2 := by nlinarith
  have hsub_nn : 0 ≤ 1 - 1 / (4 * ρ ^ 2) := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact h4ρ.le
  have htsq : 1 - 1 / (4 * ρ ^ 2) < t ^ 2 := by
    have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) ht0).mpr ht; rwa [Real.sq_sqrt hsub_nn] at hsq
  have h1mt : 1 - t ^ 2 < 1 / (4 * ρ ^ 2) := by linarith
  have hmul_sq : (2 * ρ * Real.sqrt (1 - t ^ 2)) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith)]
    have : 4 * ρ ^ 2 * (1 - t ^ 2) < 4 * ρ ^ 2 * (1 / (4 * ρ ^ 2)) :=
      mul_lt_mul_of_pos_left h1mt (by positivity)
    rw [mul_one_div_cancel (by positivity)] at this; linarith
  exact lt_of_le_of_lt hle ((sq_lt_sq₀ (by positivity) zero_le_one).mp hmul_sq)
/-- Any spherical cap cover `centers` at threshold `t ∈ (√(1 - 1 / (4 * ρ ^ 2)), 1]` in dimension
`d ≥ 1` induces a valid unit-distance sphere colouring of `S(ρ, d)` using `centers.card` colours.
-/ theorem exists_sphereUnitDistColoring_of_isSphereCapCover {d : ℕ} (hd : 1 ≤ d)
    {ρ t : ℝ} (hρ : 1 / 2 < ρ) (ht : Real.sqrt (1 - 1 / (4 * ρ ^ 2)) < t) (ht1 : t ≤ 1)
    {centers : Finset (EuclideanSpace ℝ (Fin d))}
    (hcov : IsSphereCapCover d t centers) : ∃ c : EuclideanSpace ℝ (Fin d) → Fin centers.card,
      IsSphereUnitDistColoring ρ d centers.card c := by
  classical
  have hcard_pos : 0 < centers.card := Finset.card_pos.mpr (hcov.nonempty hd)
  let e : centers ≃ Fin centers.card := centers.equivFin; have hρ_pos : 0 < ρ := by linarith
  have hunit_mem {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = ρ) :
      ρ⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le), hx, inv_mul_cancel₀ hρ_pos.ne']
  let c : EuclideanSpace ℝ (Fin d) → Fin centers.card := fun x ↦
    if hx : ‖x‖ = ρ then e ⟨(hcov.2 (ρ⁻¹ • x) (hunit_mem hx)).choose,
        (hcov.2 (ρ⁻¹ • x) (hunit_mem hx)).choose_spec.1⟩
    else ⟨0, hcard_pos⟩
  refine ⟨c, fun x hx y hy hdist hceq ↦ ?_⟩; have hx_norm : ‖x‖ = ρ := by simpa using hx
  have hy_norm : ‖y‖ = ρ := (by simpa using hy); dsimp [c] at hceq
  rw [dite_eq_left_of_eq_true (eq_true hx_norm), dite_eq_left_of_eq_true (eq_true hy_norm)] at hceq
  have hveq : (hcov.2 (ρ⁻¹ • x) (hunit_mem hx_norm)).choose =
      (hcov.2 (ρ⁻¹ • y) (hunit_mem hy_norm)).choose :=
    congrArg Subtype.val (e.injective hceq)
  set v := (hcov.2 (ρ⁻¹ • x) (hunit_mem hx_norm)).choose
  have hv_norm : ‖v‖ = 1 := hcov.1 v (hcov.2 (ρ⁻¹ • x) (hunit_mem hx_norm)).choose_spec.1
  have hxv : ρ * t ≤ inner ℝ x v := by
    have h := (hcov.2 (ρ⁻¹ • x) (hunit_mem hx_norm)).choose_spec.2; rw [real_inner_smul_left] at h
    have := mul_le_mul_of_nonneg_left h hρ_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at this
  have hyv : ρ * t ≤ inner ℝ y v := by
    have h := (hcov.2 (ρ⁻¹ • y) (hunit_mem hy_norm)).choose_spec.2
    rw [← hveq, real_inner_smul_left] at h; have := mul_le_mul_of_nonneg_left h hρ_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hρ_pos.ne', one_mul] at this
  have hlt := dist_lt_of_inner_ge hx_norm hy_norm hv_norm hρ ht ht1 hxv hyv; linarith
/-- For `0 < ρ ≤ 1 / 2`, `2` colours always suffice to colour `S(ρ, d)` without monochromatic pairs
at distance `1` (since distance `1` can only occur for antipodal points when `ρ = 1 / 2`). -/
theorem thm_rogers_spheres_le_half {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : ρ ≤ 1 / 2) (d : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin d) → Fin 2, IsSphereUnitDistColoring ρ d 2 c := by
  classical
  let nz (x : EuclideanSpace ℝ (Fin d)) : Finset (Fin d) := Finset.univ.filter (fun i ↦ x i ≠ 0)
  let c : EuclideanSpace ℝ (Fin d) → Fin 2 := fun x ↦
    if h : (nz x).Nonempty then if 0 < x ((nz x).min' h) then 0 else 1
    else 0
  refine ⟨c, fun x hx y hy hdist hceq ↦ ?_⟩; have hx_norm : ‖x‖ = ρ := by simpa using hx
  have hy_norm : ‖y‖ = ρ := by simpa using hy
  have hpara : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hadd_zero : x + y = 0 := by
    have hle : ‖x + y‖ ^ 2 ≤ 0 := by nlinarith [hpara, hx_norm, hy_norm, hdist, hρ, hρ_pos]
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (x + y)]) (norm_nonneg _))
  have hy_eq : y = -x := eq_neg_of_add_eq_zero_right hadd_zero
  have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx_norm; linarith
  have hnz_x : (nz x).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply hx_ne; ext i
    have hnot : i ∉ nz x := (by simp [hemp]); exact by simpa [nz] using hnot
  have hnz_eq : nz (-x) = nz x := by ext i; simp [nz]
  have hnz_neg : (nz (-x)).Nonempty := hnz_eq ▸ hnz_x; let i₀ := (nz x).min' hnz_x
  have hmin_eq : (nz (-x)).min' hnz_neg = i₀ := by congr 1
  have hi₀_ne : x i₀ ≠ 0 := (Finset.mem_filter.mp ((nz x).min'_mem hnz_x)).2
  rw [hy_eq] at hceq; dsimp [c] at hceq; rw [dite_eq_left_of_eq_true (eq_true hnz_x),
    dite_eq_left_of_eq_true (eq_true hnz_neg), hmin_eq] at hceq
  change (if 0 < x i₀ then (0 : Fin 2) else 1) = (if 0 < -x i₀ then 0 else 1) at hceq
  split_ifs at hceq
  · linarith
  · exact Fin.zero_ne_one hceq
  · exact Fin.zero_ne_one hceq.symm
  · exact hi₀_ne (by linarith)
/-! #### Two-Stage Greedy Sphere Cap Covering and Rogers–Prosanov Bound -/
/-- If `u₁, u₂` are unit vectors in `EuclideanSpace ℝ (Fin d)` separated by `‖u₁ - u₂‖ > η > 0`,
then the unit-ball caps `Metric.unitBallCap d u₁ (1 - η ^ 2 / 8)` and `Metric.unitBallCap d u₂ (1 -
η ^ 2 / 8)` are disjoint. -/ theorem disjoint_unitBallCap_of_lt_norm_sub {d : ℕ}
    {u₁ u₂ : EuclideanSpace ℝ (Fin d)} {η : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hη : 0 < η) (hsep : η < ‖u₁ - u₂‖) :
    Disjoint (Metric.unitBallCap d u₁ (1 - η ^ 2 / 8))
      (Metric.unitBallCap d u₂ (1 - η ^ 2 / 8)) := by
  rw [Set.disjoint_left]; intro y hy₁ hy₂
  rw [Metric.mem_unitBallCap, Metric.mem_ball, dist_zero_right] at hy₁ hy₂
  have hd₁_sq : ‖u₁ - y‖ ^ 2 < (η / 2) ^ 2 := by
    rw [norm_sub_sq_real, hu₁, real_inner_comm]; nlinarith [hy₁.1, hy₁.2, norm_nonneg y]
  have hd₂_sq : ‖y - u₂‖ ^ 2 < (η / 2) ^ 2 := by
    rw [norm_sub_sq_real, hu₂]; nlinarith [hy₂.1, hy₂.2, norm_nonneg y]
  have hd₁ : ‖u₁ - y‖ < η / 2 := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hd₁_sq
  have hd₂ : ‖y - u₂‖ < η / 2 := (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp hd₂_sq
  have htri : ‖u₁ - u₂‖ ≤ ‖u₁ - y‖ + ‖y - u₂‖ := by simpa using norm_add_le (u₁ - y) (y - u₂)
  linarith
private lemma measurableSet_unitBallCap (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    MeasurableSet (Metric.unitBallCap d u s) := by
  rw [Metric.unitBallCap_def]; exact measurableSet_ball.inter
    (isClosed_le (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ s)
      (continuous_id.inner
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin d) ↦ u))).measurableSet
private lemma integrable_sum_indicator_unitBallCap {d : ℕ} {t' : ℝ}
    (S : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ u ∈ S, (Metric.unitBallCap d u.1 t').indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y)
      volume ∧ (∫ y : EuclideanSpace ℝ (Fin d),
      ∑ u ∈ S, (Metric.unitBallCap d u.1 t').indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =
    ∑ u ∈ S, volume.real (Metric.unitBallCap d u.1 t') := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert u₀ S hu₀ ih =>
    have hmeas₀ : MeasurableSet (Metric.unitBallCap d u₀.1 t') :=
      measurableSet_unitBallCap d u₀.1 t'
    have hint₀ : Integrable
        ((Metric.unitBallCap d u₀.1 t').indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ)) volume := by
      rw [integrable_indicator_iff hmeas₀]
      exact integrableOn_const (ne_top_of_le_ne_top measure_ball_lt_top.ne
        (measure_mono fun _ hy ↦ (Metric.mem_unitBallCap.mp hy).1))
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
        ∑ u ∈ insert u₀ S,
          (Metric.unitBallCap d u.1 t').indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =
      (fun y ↦ (Metric.unitBallCap d u₀.1 t').indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y +
        ∑ u ∈ S, (Metric.unitBallCap d u.1 t').indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y) := by
      ext y; exact Finset.sum_insert hu₀
    rw [hfun]; refine ⟨hint₀.add ih.1, ?_⟩
    rw [MeasureTheory.integral_add hint₀ ih.1, MeasureTheory.integral_indicator_one hmeas₀,
      ih.2, Finset.sum_insert hu₀]
/-- Greedy single-step cap selection: for any nonempty finite subset `U` of the unit sphere `S(1,
d)` (`d ≥ 1`) and any threshold `t' ∈ (0, 1)`, there exists a unit vector `v` covering at least a
fraction `Metric.capVolume d t'` of `U`, leaving at most `(1 - Metric.capVolume d t') * U.card`
points uncovered. -/ theorem exists_unit_vector_card_uncovered_le {d : ℕ} (hd : 1 ≤ d)
    {t' : ℝ} (ht'0 : 0 < t') (ht'1 : t' < 1)
    {U : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : U.Nonempty) : ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧
      ((U.filter (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ¬ (t' ≤ inner ℝ u.1 v))).card : ℝ) ≤ (1 - Metric.capVolume d t') * (U.card : ℝ) := by
  classical
  have ht'_icc : t' ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, ht'1.le⟩
  have hcap_pos : 0 < Metric.capVolume d t' := Metric.capVolume_pos hd ⟨by linarith, ht'1⟩
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  let K (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
      Set (EuclideanSpace ℝ (Fin d)) := Metric.unitBallCap d u.1 t'
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  let k : ℕ := ⌈(U.card : ℝ) * Metric.capVolume d t'⌉₊
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (mul_pos hU_pos hcap_pos)
  have hk_sub_lt : ((k - 1 : ℕ) : ℝ) < (U.card : ℝ) * Metric.capVolume d t' :=
    Nat.lt_ceil.mp (Nat.sub_lt hk_pos zero_lt_one)
  have hex_y : ∃ y ∈ B, k ≤ (U.filter (fun u ↦ y ∈ K u)).card := by
    by_contra hno; push Not at hno; have hpt_le : ∀ y : EuclideanSpace ℝ (Fin d),
        (∑ u ∈ U, (K u).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y) ≤
          B.indicator (fun _ ↦ ((k - 1 : ℕ) : ℝ)) y := by
      intro y
      by_cases hyB : y ∈ B
      · rw [Set.indicator_of_mem hyB]
        have hsum_eq : (∑ u ∈ U, (K u).indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) y) =
            ((U.filter (fun u ↦ y ∈ K u)).card : ℝ) := by
          rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hyK : y ∈ K u <;> simp [hyK]
        rw [hsum_eq]; exact_mod_cast Nat.le_sub_one_of_lt (hno y hyB)
      · rw [Set.indicator_of_notMem hyB, Finset.sum_eq_zero fun u _ ↦
          Set.indicator_of_notMem (fun hyK ↦ hyB (Metric.mem_unitBallCap.mp hyK).1)
            (1 : EuclideanSpace ℝ (Fin d) → ℝ)]
    have hB_int : Integrable (B.indicator (fun _ ↦ ((k - 1 : ℕ) : ℝ))) volume := by
      rw [integrable_indicator_iff measurableSet_ball]
      exact integrableOn_const measure_ball_lt_top.ne
    have hsum_info := integrable_sum_indicator_unitBallCap (t' := t') U
    have hint_le := MeasureTheory.integral_mono hsum_info.1 hB_int hpt_le
    rw [hsum_info.2] at hint_le; have hsum_int : (∑ u ∈ U, volume.real (K u)) =
        (U.card : ℝ) * (Metric.unitBallVolume d * Metric.capVolume d t') := by
      calc (∑ u ∈ U, volume.real (K u))
          = ∑ u ∈ U, (Metric.unitBallVolume d * Metric.capVolume d t') :=
            Finset.sum_congr rfl fun u _ ↦
              Metric.volume_real_unitBallCap_eq hd (norm_eq_of_mem_sphere u) ht'_icc
        _ = (U.card : ℝ) * (Metric.unitBallVolume d * Metric.capVolume d t') := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hB_val : (∫ y, B.indicator (fun _ ↦ ((k - 1 : ℕ) : ℝ)) y) =
        ((k - 1 : ℕ) : ℝ) * Metric.unitBallVolume d := by
      rw [MeasureTheory.integral_indicator measurableSet_ball, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm, Metric.volume_real_unitBall_euclideanSpace]
    rw [hsum_int, hB_val] at hint_le; have hvol_pos := Metric.unitBallVolume_pos d; nlinarith
  rcases hex_y with ⟨y, hyB, hky⟩
  rcases Finset.card_pos.mp (lt_of_lt_of_le hk_pos hky) with ⟨u₀, hu₀⟩
  have hy_ne : y ≠ 0 := fun h0 ↦ by
    have hyK := Metric.mem_unitBallCap.mp (Finset.mem_filter.mp hu₀).2
    rw [h0, inner_zero_left] at hyK; linarith
  have hy_norm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hy_norm_lt : ‖y‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hyB
  let v : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_norm_pos.le),
      inv_mul_cancel₀ hy_norm_pos.ne']
  refine ⟨v, hv_norm, ?_⟩
  let P (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Prop := t' ≤ inner ℝ u.1 v
  have hsub_cov : U.filter (fun u ↦ y ∈ K u) ⊆ U.filter P := by
    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huU, hyK⟩
    refine Finset.mem_filter.mpr ⟨huU, ?_⟩
    have hy_in : t' ≤ inner ℝ y u.1 := (Metric.mem_unitBallCap.mp hyK).2; dsimp [P, v]
    rw [real_inner_comm, real_inner_smul_left]
    calc t' = 1 * t' := (one_mul t').symm
      _ ≤ ‖y‖⁻¹ * inner ℝ y u.1 := mul_le_mul ((one_le_inv₀ hy_norm_pos).mpr hy_norm_lt.le) hy_in
            ht'0.le (inv_nonneg.mpr hy_norm_pos.le)
  have hcov_card : (U.card : ℝ) * Metric.capVolume d t' ≤ ((U.filter P).card : ℝ) := by
    calc (U.card : ℝ) * Metric.capVolume d t' ≤ (k : ℝ) := Nat.le_ceil _
      _ ≤ ((U.filter (fun u ↦ y ∈ K u)).card : ℝ) := by exact_mod_cast hky
      _ ≤ ((U.filter P).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_cov
  have hpart_real : ((U.filter P).card : ℝ) + ((U.filter (fun u ↦ ¬ P u)).card : ℝ) =
      (U.card : ℝ) := by exact_mod_cast Finset.card_filter_add_card_filter_not P
  dsimp [P] at hpart_real hcov_card; linarith
private lemma exists_greedy_partial_cover {d : ℕ} (hd : 1 ≤ d)
    {t' : ℝ} (ht'0 : 0 < t') (ht'1 : t' < 1)
    (U : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : ∀ k : ℕ,
      ∃ (C : Finset (EuclideanSpace ℝ (Fin d)))
        (Uk : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)),
        Uk ⊆ U ∧ (∀ v ∈ C, ‖v‖ = 1) ∧ C.card ≤ k ∧
        (∀ u ∈ U, u ∉ Uk → ∃ v ∈ C, t' ≤ inner ℝ u.1 v) ∧
        (Uk.card : ℝ) ≤ (1 - Metric.capVolume d t') ^ k * (U.card : ℝ) := by
  classical
  have hp_le1 : Metric.capVolume d t' ≤ 1 := Metric.capVolume_le_one hd ⟨by linarith, ht'1.le⟩
  have h1mp_nn : 0 ≤ 1 - Metric.capVolume d t' := sub_nonneg.mpr hp_le1; intro k
  induction k with
  | zero =>
    refine ⟨∅, U, Finset.Subset.rfl, by simp, le_rfl, ?_, by simp⟩
    intro u huU huUk; exact False.elim (huUk huU)
  | succ k ih =>
    rcases ih with ⟨Ck, Uk, hUk_sub, hCk_unit, hCk_card, hCk_cov, hUk_card⟩
    by_cases hUk_ne : Uk.Nonempty
    · obtain ⟨v, hv_norm, hnext_card⟩ := exists_unit_vector_card_uncovered_le hd ht'0 ht'1 hUk_ne
      let Uk1 : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
        Uk.filter (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ¬ (t' ≤ inner ℝ u.1 v))
      refine ⟨insert v Ck, Uk1, (Finset.filter_subset _ _).trans hUk_sub, ?_, ?_, ?_, ?_⟩
      · intro w hw; rcases Finset.mem_insert.mp hw with rfl | hwCk
        · exact hv_norm
        · exact hCk_unit w hwCk
      · exact (Finset.card_insert_le v Ck).trans (Nat.add_le_add_right hCk_card 1)
      · intro u huU huUk1
        by_cases huUk : u ∈ Uk
        · have hcov_v : t' ≤ inner ℝ u.1 v := by
            by_contra hnot; exact huUk1 (Finset.mem_filter.mpr ⟨huUk, hnot⟩)
          exact ⟨v, Finset.mem_insert_self v Ck, hcov_v⟩
        · obtain ⟨w, hwCk, hcov_w⟩ := hCk_cov u huU huUk
          exact ⟨w, Finset.mem_insert_of_mem hwCk, hcov_w⟩
      · calc (Uk1.card : ℝ) ≤ (1 - Metric.capVolume d t') * (Uk.card : ℝ) := hnext_card
          _ ≤ (1 - Metric.capVolume d t') * ((1 - Metric.capVolume d t') ^ k * (U.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hUk_card h1mp_nn
          _ = (1 - Metric.capVolume d t') ^ (k + 1) * (U.card : ℝ) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hUk_ne; subst hUk_ne
      refine ⟨Ck, ∅, Finset.empty_subset _, hCk_unit, hCk_card.trans (Nat.le_succ k), hCk_cov, ?_⟩
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (pow_nonneg h1mp_nn _) (Nat.cast_nonneg _)
/-- Greedy cap covering of any finite subset `U` of the unit sphere `S(1, d)` (`d ≥ 1`) at
threshold `t' ∈ (0, 1)` using at most `⌊log (U.card + 1) / capVolume d t'⌋₊ + 1` unit vectors. -/
theorem exists_finset_cap_cover_on_finset {d : ℕ} (hd : 1 ≤ d)
    {t' : ℝ} (ht'0 : 0 < t') (ht'1 : t' < 1)
    (U : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), (∀ v ∈ C, ‖v‖ = 1) ∧
      (∀ u ∈ U, ∃ v ∈ C, t' ≤ inner ℝ u.1 v) ∧
      C.card ≤ ⌊Real.log ((U.card : ℝ) + 1) / Metric.capVolume d t'⌋₊ + 1 := by
  let p := Metric.capVolume d t'
  have hp_pos : 0 < p := Metric.capVolume_pos hd ⟨by linarith, ht'1⟩
  have hp_le1 : p ≤ 1 := Metric.capVolume_le_one hd ⟨by linarith, ht'1.le⟩
  let k : ℕ := ⌊Real.log ((U.card : ℝ) + 1) / p⌋₊ + 1
  obtain ⟨C, Uk, _, hC_unit, hC_card, hC_cov, hUk_card⟩ :=
    exists_greedy_partial_cover hd ht'0 ht'1 U k
  have hUk_empty : Uk = ∅ := by
    have h1mp_le_exp : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have hpow_le : (1 - p) ^ k ≤ Real.exp (-(k : ℝ) * p) := by
      calc (1 - p) ^ k ≤ (Real.exp (-p)) ^ k :=
            pow_le_pow_left₀ (sub_nonneg.mpr hp_le1) h1mp_le_exp k
        _ = Real.exp (-(k : ℝ) * p) := by rw [← Real.exp_nat_mul]; ring_nf
    have hk_div : Real.log ((U.card : ℝ) + 1) / p < (k : ℝ) := by
      dsimp [k]; push_cast; exact Nat.lt_floor_add_one (Real.log ((U.card : ℝ) + 1) / p)
    have hk_gt : Real.log ((U.card : ℝ) + 1) < (k : ℝ) * p := (div_lt_iff₀ hp_pos).mp hk_div
    have hexp_le : Real.exp (-(k : ℝ) * p) ≤ ((U.card : ℝ) + 1)⁻¹ := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (U.card : ℝ) + 1), ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    have hcard_lt1 : (Uk.card : ℝ) < 1 := by
      calc (Uk.card : ℝ) ≤ (1 - p) ^ k * (U.card : ℝ) := hUk_card
        _ ≤ Real.exp (-(k : ℝ) * p) * (U.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
        _ ≤ ((U.card : ℝ) + 1)⁻¹ * (U.card : ℝ) :=
            mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
        _ < 1 := by rw [inv_mul_lt_iff₀ (by positivity)]; linarith
    have h0 : Uk.card < 1 := by exact_mod_cast hcard_lt1
    exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
  refine ⟨C, hC_unit, fun u huU ↦ hC_cov u huU (by simp [hUk_empty]), hC_card⟩
/-- **Two-Stage Greedy Sphere Cap Covering Theorem**: for every `d ≥ 1`, `t ∈ [0, 1)`, and `η ∈ (0,
1 - t)`, there exists a finite spherical cap cover `C` of `S(1, d)` at threshold `t` of cardinality
at most `⌊log (((⌊2 * √d / η⌋₊ + 1) ^ d : ℝ) + 1) / Metric.capVolume d (t + η)⌋₊ + 1`. -/
theorem exists_sphereCapCover_card_le {d : ℕ} (hd : 1 ≤ d)
    {t η : ℝ} (ht0 : 0 ≤ t) (hη0 : 0 < η) (htη : t + η < 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)), IsSphereCapCover d t C ∧ C.card ≤
        ⌊Real.log ((((⌊2 * Real.sqrt d / η⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
          Metric.capVolume d (t + η)⌋₊ + 1 := by
  obtain ⟨M, _, hM_cov, hM_card⟩ := Metric.exists_finset_closedBall_sphere_cover
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) hη0
  have ht'_pos : 0 < t + η := by linarith
  obtain ⟨C, hC_unit, hC_cov, hC_card⟩ := exists_finset_cap_cover_on_finset hd ht'_pos htη M
  refine ⟨C, ⟨hC_unit, ?_⟩, ?_⟩
  · intro x hx; have hx_sub : (⟨x, hx⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∈
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) := Set.mem_univ _
    rcases Set.mem_iUnion₂.mp (hM_cov hx_sub) with ⟨u, huM, hxu_ball⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at hxu_ball
    obtain ⟨v, hvC, huv⟩ := hC_cov u huM; refine ⟨v, hvC, ?_⟩
    have hv_norm : ‖v‖ = 1 := hC_unit v hvC
    have hcs : |inner ℝ (x - u.1) v| ≤ η := by
      calc |inner ℝ (x - u.1) v| ≤ ‖x - u.1‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ η * 1 := by rw [hv_norm]; nlinarith
        _ = η := mul_one η
    have hsplit : inner ℝ x v = inner ℝ u.1 v + inner ℝ (x - u.1) v := by
      rw [← inner_add_left, add_sub_cancel]
    linarith [(abs_le.mp hcs).1]
  · have hcap_pos : 0 < Metric.capVolume d (t + η) := Metric.capVolume_pos hd ⟨by linarith, htη⟩
    have hlog_le : Real.log ((M.card : ℝ) + 1) ≤
        Real.log ((((⌊2 * Real.sqrt d / η⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hM_card 1)
    have hdiv_le : Real.log ((M.card : ℝ) + 1) / Metric.capVolume d (t + η) ≤
        Real.log ((((⌊2 * Real.sqrt d / η⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) / Metric.capVolume d (t + η) :=
      div_le_div_of_nonneg_right hlog_le hcap_pos.le
    exact hC_card.trans (Nat.add_le_add_right (Nat.floor_le_floor hdiv_le) 1)
/-- The critical cap-height threshold `t₀(ρ) = √(1 - 1 / (4 * ρ ^ 2))` for `S(ρ, d)`. -/
def rogersThreshold (ρ : ℝ) : ℝ := Real.sqrt (1 - 1 / (4 * ρ ^ 2))
/-- The dimension-dependent separation step `η(ρ, d) = (1 - t₀(ρ)) / (d + 1) / 2` used in the
constructive Rogers–Prosanov unit-distance sphere colouring. -/
def rogersStep (ρ : ℝ) (d : ℕ) : ℝ := (1 - rogersThreshold ρ) / ((d : ℝ) + 1) / 2
/-- Explicit upper bound `rogersColorCount ρ d` on the number of colours needed for a valid
unit-distance colouring of `S(ρ, d)`: equal to `2` when `ρ ≤ 1 / 2` or `d = 0`, and given by the
two-stage greedy cap-covering bound at threshold `t₀(ρ) + 2 * η(ρ, d)` when `ρ > 1 / 2` and `d ≥
1`. -/ def rogersColorCount (ρ : ℝ) (d : ℕ) : ℕ := if ρ ≤ 1 / 2 ∨ d = 0 then 2 else
    ⌊Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
      Metric.capVolume d (rogersThreshold ρ + 2 * rogersStep ρ d)⌋₊ + 1
/-- For every `ρ` and `d`, `1 ≤ rogersColorCount ρ d`. -/
theorem rogersColorCount_pos (ρ : ℝ) (d : ℕ) : 1 ≤ rogersColorCount ρ d := by
  unfold rogersColorCount; split_ifs <;> omega
private lemma rogersThreshold_lt_one {ρ : ℝ} (hρ : 1 / 2 < ρ) : rogersThreshold ρ < 1 := by
  unfold rogersThreshold; have hρ_pos : 0 < ρ := by linarith
  have h1 : 1 - 1 / (4 * ρ ^ 2) < 1 := sub_lt_self 1 (by positivity)
  exact (Real.sqrt_lt_sqrt_iff (by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith)).mpr h1 |>.trans_eq Real.sqrt_one
private lemma rogersThreshold_nonneg (ρ : ℝ) : 0 ≤ rogersThreshold ρ := Real.sqrt_nonneg _
/-- For every `ρ > 0` and every `d : ℕ`, `S(ρ, d)` admits a valid unit-distance sphere colouring
with `rogersColorCount ρ d` colours. -/
theorem exists_sphereUnitDistColoring_rogersColorCount {ρ : ℝ} (hρ : 0 < ρ) (d : ℕ) :
    ∃ c : EuclideanSpace ℝ (Fin d) → Fin (rogersColorCount ρ d),
      IsSphereUnitDistColoring ρ d (rogersColorCount ρ d) c := by
  by_cases hcase : ρ ≤ 1 / 2 ∨ d = 0
  · have heq : rogersColorCount ρ d = 2 := by
      unfold rogersColorCount; exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcase))
    rcases hcase with hle | rfl
    · obtain ⟨c, hc⟩ := thm_rogers_spheres_le_half hρ hle d
      exact ⟨fun x ↦ Fin.cast heq.symm (c x), fun x hx y hy hdist hceq ↦
          hc x hx y hy hdist (Fin.ext (by simpa using congrArg Fin.val hceq))⟩
    · refine ⟨fun _ ↦ ⟨0, rogersColorCount_pos ρ 0⟩, fun x hx _ _ _ _ ↦ ?_⟩
      have hx_norm : ‖x‖ = ρ := by simpa using hx
      rw [Subsingleton.elim x 0, norm_zero] at hx_norm; linarith
  · have hcase' : ¬ (ρ ≤ 1 / 2 ∨ d = 0) := hcase; push Not at hcase
    rcases hcase with ⟨hρ_gt, hd_ne⟩
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd_ne
    have ht0_lt : rogersThreshold ρ < 1 := rogersThreshold_lt_one hρ_gt
    have hη_pos : 0 < rogersStep ρ d := by
      unfold rogersStep; exact div_pos (div_pos (by linarith) (by positivity)) zero_lt_two
    let t := rogersThreshold ρ + rogersStep ρ d; let η := rogersStep ρ d
    have ht0_nn : 0 ≤ t := add_nonneg (rogersThreshold_nonneg ρ) hη_pos.le
    have htη_eq : t + η = rogersThreshold ρ + 2 * rogersStep ρ d := by ring
    have htη_lt : t + η < 1 := by
      have h2step : 2 * rogersStep ρ d = (1 - rogersThreshold ρ) / ((d : ℝ) + 1) := by
        unfold rogersStep; ring
      rw [htη_eq, h2step]; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hdiv_lt : (1 - rogersThreshold ρ) / ((d : ℝ) + 1) < 1 - rogersThreshold ρ :=
        div_lt_self (by linarith) (by linarith)
      linarith
    obtain ⟨C, hcov, hcard⟩ := exists_sphereCapCover_card_le hd ht0_nn hη_pos htη_lt
    have hcount_eq : rogersColorCount ρ d =
        ⌊Real.log ((((⌊2 * Real.sqrt d / η⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
          Metric.capVolume d (t + η)⌋₊ + 1 := by
      unfold rogersColorCount; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcase' h)), htη_eq]
    have hcard_le : C.card ≤ rogersColorCount ρ d := hcount_eq ▸ hcard
    have ht_gt : Real.sqrt (1 - 1 / (4 * ρ ^ 2)) < t := by
      change rogersThreshold ρ < rogersThreshold ρ + rogersStep ρ d; linarith
    obtain ⟨c₀, hc₀⟩ :=
      exists_sphereUnitDistColoring_of_isSphereCapCover hd hρ_gt ht_gt (by linarith) hcov
    refine ⟨fun x ↦ Fin.castLE hcard_le (c₀ x), fun x hx y hy hdist hceq ↦ ?_⟩
    exact hc₀ x hx y hy hdist (Fin.ext (by simpa using congrArg Fin.val hceq))
private lemma pow_five_div_le_exp {x : ℝ} (hx : 0 ≤ x) : (x / 5) ^ 5 ≤ Real.exp x := by
  have h1 : x / 5 ≤ Real.exp (x / 5) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (x / 5))
  calc (x / 5) ^ 5 ≤ (Real.exp (x / 5)) ^ 5 := pow_le_pow_left₀ (by positivity) h1 5
    _ = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
private lemma log_pow_add_one_le {K d : ℕ} (hK : 1 ≤ K) (hd : 1 ≤ d) :
    Real.log (((K ^ d : ℕ) : ℝ) + 1) ≤ 2 * (d : ℝ) * (K : ℝ) := by
  have hK_pos : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h1 : ((K ^ d : ℕ) : ℝ) + 1 ≤ (2 * (K : ℝ)) ^ d := by
    push_cast; have hKd : (1 : ℝ) ≤ (K : ℝ) ^ d := one_le_pow₀ hK_pos
    have h2 : (K : ℝ) ^ d + (K : ℝ) ^ d ≤ (2 * (K : ℝ)) ^ d := by
      calc (K : ℝ) ^ d + (K : ℝ) ^ d = 2 * (K : ℝ) ^ d := (two_mul _).symm
        _ ≤ 2 ^ d * (K : ℝ) ^ d :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (by positivity)
        _ = (2 * (K : ℝ)) ^ d := (mul_pow 2 (K : ℝ) d).symm
    linarith
  calc Real.log (((K ^ d : ℕ) : ℝ) + 1)
      ≤ Real.log ((2 * (K : ℝ)) ^ d) := Real.log_le_log (by positivity) h1
    _ = (d : ℝ) * Real.log (2 * (K : ℝ)) := Real.log_pow _ d
    _ ≤ (d : ℝ) * (2 * (K : ℝ)) := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (K : ℝ))])
          (Nat.cast_nonneg d)
    _ = 2 * (d : ℝ) * (K : ℝ) := by ring
private lemma rogers_log_net_ub {ρ : ℝ} (hρ : 1 / 2 < ρ) {d : ℕ} (hd : 1 ≤ d) :
    Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) ≤
      (8 / (1 - rogersThreshold ρ) + 2) * ((d : ℝ) + 1) ^ 3 := by
  have ht0_lt1 : rogersThreshold ρ < 1 := rogersThreshold_lt_one hρ
  have hstep_pos : 0 < rogersStep ρ d := by
    unfold rogersStep; exact div_pos (div_pos (by linarith) (by positivity)) zero_lt_two
  let K : ℕ := ⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1
  have hlog := log_pow_add_one_le (K := K) (d := d) (by dsimp [K]; omega) hd
  have hK_le : (K : ℝ) ≤ (4 / (1 - rogersThreshold ρ) + 1) * ((d : ℝ) + 1) ^ 2 := by
    dsimp [K]; push_cast
    have hfl : (⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ : ℝ) ≤ 2 * Real.sqrt d / rogersStep ρ d :=
      Nat.floor_le (by positivity)
    have hquo : 2 * Real.sqrt d / rogersStep ρ d =
        (4 / (1 - rogersThreshold ρ)) * (Real.sqrt d * ((d : ℝ) + 1)) := by
      unfold rogersStep; field_simp [(by linarith : 1 - rogersThreshold ρ ≠ 0)]; ring
    have hsd_le : Real.sqrt d ≤ (d : ℝ) + 1 := by
      have : Real.sqrt d ≤ (d : ℝ) := by
        rw [Real.sqrt_le_left (Nat.cast_nonneg d), sq]; exact_mod_cast Nat.le_mul_self d
      linarith
    have hprod_le : Real.sqrt d * ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have h1_le : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have hcoeff_pos : 0 < 4 / (1 - rogersThreshold ρ) := div_pos (by norm_num) (by linarith)
    nlinarith
  calc Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1)
      ≤ 2 * (d : ℝ) * (K : ℝ) := hlog
    _ ≤ 2 * ((d : ℝ) + 1) * ((4 / (1 - rogersThreshold ρ) + 1) * ((d : ℝ) + 1) ^ 2) := by
        have : 2 * (d : ℝ) ≤ 2 * ((d : ℝ) + 1) := by linarith
        exact mul_le_mul this hK_le (by positivity) (by positivity)
    _ = (8 / (1 - rogersThreshold ρ) + 2) * ((d : ℝ) + 1) ^ 3 := by ring
/-- For every `ρ > 1 / 2` and every `ε > 0`, for all sufficiently large dimensions `d`,
`(rogersColorCount ρ d : ℝ) ≤ (2 * ρ + ε) ^ (d - 1)`. -/
theorem eventually_rogersColorCount_le {ρ : ℝ} (hρ : 1 / 2 < ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop, (rogersColorCount ρ d : ℝ) ≤ (2 * ρ + ε) ^ (d - 1) := by
  have h2ρ : 1 < 2 * ρ := (by linarith); let r₁ : ℝ := 2 * ρ + ε / 2
  have hr₁_gt : 2 * ρ < r₁ := by dsimp [r₁]; linarith
  have hr₁_lt : r₁ < 2 * ρ + ε := by dsimp [r₁]; linarith
  have hr₁_gt1 : 1 < r₁ := lt_trans h2ρ hr₁_gt
  have hr₁_pos : 0 < r₁ := lt_trans zero_lt_one hr₁_gt1; let t₁ : ℝ := Real.sqrt (1 - 1 / r₁ ^ 2)
  have ht₁_sub_pos : 0 < 1 - 1 / r₁ ^ 2 := by rw [sub_pos, div_lt_one (by positivity)]; nlinarith
  have ht₁_pos : 0 < t₁ := Real.sqrt_pos.mpr ht₁_sub_pos; have ht₁_lt1 : t₁ < 1 :=
    (Real.sqrt_lt_sqrt_iff ht₁_sub_pos.le).mpr (sub_lt_self 1 (by positivity))
      |>.trans_eq Real.sqrt_one
  have ht0_lt_t₁ : rogersThreshold ρ < t₁ := by
    unfold rogersThreshold; dsimp [t₁]
    rw [Real.sqrt_lt_sqrt_iff (by rw [sub_nonneg, div_le_one (by positivity)]; nlinarith)]
    have hdiv_lt : 1 / r₁ ^ 2 < 1 / (4 * ρ ^ 2) :=
      one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
    linarith
  have ht0_sub_pos : 0 < 1 - rogersThreshold ρ := sub_pos.mpr (lt_trans ht0_lt_t₁ ht₁_lt1)
  have h1mt₁_sq : 1 - t₁ ^ 2 = (r₁ ^ 2)⁻¹ := by
    dsimp [t₁]; rw [Real.sq_sqrt ht₁_sub_pos.le, one_div]; ring
  let c₀ : ℝ := Real.exp (-1) / (2 * Real.sqrt (2 * Real.pi))
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
  let A : ℝ := 8 / (1 - rogersThreshold ρ) + 2; have hA_pos : 0 < A := by dsimp [A]; positivity
  let B : ℝ := (A * r₁ ^ 2 / c₀) + 1; have hB_pos : 0 < B := by dsimp [B]; positivity
  let q : ℝ := (2 * ρ + ε) / r₁; have hq_gt1 : 1 < q := (one_lt_div hr₁_pos).mpr hr₁_lt
  have hlog_q_pos : 0 < Real.log q := Real.log_pos hq_gt1
  let D₁ : ℕ := ⌈(1 - rogersThreshold ρ) / (t₁ - rogersThreshold ρ)⌉₊ + 2
  let D₂ : ℕ := ⌈81 * B * (5 / Real.log q) ^ 5⌉₊ + 2; rw [Filter.eventually_atTop]
  refine ⟨max D₁ D₂, fun d hd_max ↦ ?_⟩; have hd_D₁ : D₁ ≤ d := le_trans (le_max_left D₁ D₂) hd_max
  have hd_D₂ : D₂ ≤ d := le_trans (le_max_right D₁ D₂) hd_max
  have hd2 : 2 ≤ d := le_trans (by dsimp [D₁]; omega) hd_D₁; have hd1 : 1 ≤ d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hnot_case : ¬ (ρ ≤ 1 / 2 ∨ d = 0) := by push Not; exact ⟨hρ, hd_ne⟩
  have hcount_eq : rogersColorCount ρ d =
      ⌊Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
        Metric.capVolume d (rogersThreshold ρ + 2 * rogersStep ρ d)⌋₊ + 1 := by
    unfold rogersColorCount; exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot_case h))
  set t' : ℝ := rogersThreshold ρ + 2 * rogersStep ρ d
  have ht'_eq : t' = rogersThreshold ρ + (1 - rogersThreshold ρ) / ((d : ℝ) + 1) := by
    dsimp [t', rogersStep]; ring
  have ht'_le_t₁ : t' ≤ t₁ := by
    rw [ht'_eq]
    have h1 : (1 - rogersThreshold ρ) / (t₁ - rogersThreshold ρ) ≤ (d : ℝ) + 1 := by
      calc (1 - rogersThreshold ρ) / (t₁ - rogersThreshold ρ)
          ≤ (⌈(1 - rogersThreshold ρ) / (t₁ - rogersThreshold ρ)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (D₁ : ℝ) := by dsimp [D₁]; push_cast; linarith
        _ ≤ (d : ℝ) + 1 := by have : (D₁ : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd_D₁); linarith
    have h2 := (div_le_iff₀ (sub_pos.mpr ht0_lt_t₁)).mp h1
    have h3 : (1 - rogersThreshold ρ) / ((d : ℝ) + 1) ≤ t₁ - rogersThreshold ρ :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have ht'_nonneg : 0 ≤ t' := by
    rw [ht'_eq]; exact add_nonneg (rogersThreshold_nonneg ρ) (by positivity)
  have ht'_lt1 : t' < 1 := lt_of_le_of_lt ht'_le_t₁ ht₁_lt1
  have hcap_ge_t₁ : Metric.capVolume d t₁ ≤ Metric.capVolume d t' :=
    Metric.capVolume_antitoneOn hd1 ⟨by linarith, ht'_lt1.le⟩ ⟨by linarith, ht₁_lt1.le⟩ ht'_le_t₁
  have hasymp := (Metric.capVolume_asymp hd1 ⟨ht₁_pos.le, ht₁_lt1.le⟩).1
  have hrpow_eq : (1 - t₁ ^ 2) ^ (((d : ℝ) + 1) / 2) = (r₁ ^ 2 * r₁ ^ (d - 1))⁻¹ := by
    have h1 : 1 - t₁ ^ 2 = (r₁⁻¹) ^ (2 : ℝ) := by rw [h1mt₁_sq, ← inv_pow, Real.rpow_two]
    have h2 : (d : ℝ) + 1 = ((d - 1 + 2 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hd1]; push_cast; ring
    rw [h1, ← Real.rpow_mul (inv_nonneg.mpr hr₁_pos.le), mul_div_cancel₀ _ two_ne_zero, h2,
      Real.rpow_natCast, pow_add, mul_comm (r₁⁻¹ ^ (d - 1)), inv_pow, inv_pow, ← mul_inv]
  have hden_le : t₁ * Real.sqrt d + 1 ≤ (d : ℝ) + 1 := by
    have hsd_le : Real.sqrt d ≤ (d : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg d), sq]; exact_mod_cast Nat.le_mul_self d
    nlinarith [ht₁_lt1, Real.sqrt_nonneg d]
  have hcap_lb : c₀ / (r₁ ^ 2 * r₁ ^ (d - 1) * ((d : ℝ) + 1)) ≤ Metric.capVolume d t' := by
    refine le_trans ?_ (hasymp.trans hcap_ge_t₁)
    change c₀ / (r₁ ^ 2 * r₁ ^ (d - 1) * ((d : ℝ) + 1)) ≤
      c₀ * ((1 - t₁ ^ 2) ^ (((d : ℝ) + 1) / 2) / (t₁ * Real.sqrt d + 1))
    rw [hrpow_eq, div_eq_mul_inv (r₁ ^ 2 * r₁ ^ (d - 1))⁻¹, ← mul_inv, div_eq_mul_inv c₀]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left hden_le (by positivity)))
      hc₀_pos.le
  have hcap_pos : 0 < Metric.capVolume d t' := lt_of_lt_of_le (by positivity) hcap_lb
  have hlog_ub : Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) ≤
        A * ((d : ℝ) + 1) ^ 3 := rogers_log_net_ub hρ hd1
  have hcount_real_le : (rogersColorCount ρ d : ℝ) ≤ B * ((d : ℝ) + 1) ^ 4 * r₁ ^ (d - 1) := by
    rw [hcount_eq, Nat.cast_add, Nat.cast_one]
    have hfl_le : (⌊Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
          Metric.capVolume d t'⌋₊ : ℝ) ≤ (A * r₁ ^ 2 / c₀) * ((d : ℝ) + 1) ^ 4 * r₁ ^ (d - 1) := by
      have h1 : (⌊Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
            Metric.capVolume d t'⌋₊ : ℝ) ≤
          Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
            Metric.capVolume d t' := Nat.floor_le (div_nonneg (Real.log_nonneg (by
          have : (0 : ℝ) ≤ (((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) :=
            Nat.cast_nonneg _
          linarith)) hcap_pos.le)
      refine h1.trans ?_
      calc Real.log ((((⌊2 * Real.sqrt d / rogersStep ρ d⌋₊ + 1) ^ d : ℕ) : ℝ) + 1) /
              Metric.capVolume d t'
          ≤ (A * ((d : ℝ) + 1) ^ 3) / (c₀ / (r₁ ^ 2 * r₁ ^ (d - 1) * ((d : ℝ) + 1))) :=
            div_le_div₀ (by positivity) hlog_ub (by positivity) hcap_lb
        _ = (A * r₁ ^ 2 / c₀) * ((d : ℝ) + 1) ^ 4 * r₁ ^ (d - 1) := by field_simp [hc₀_pos.ne']
    have h1_le : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 4 * r₁ ^ (d - 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hr₁_gt1.le)
    dsimp [B]; linarith
  have hpoly_le_exp : B * ((d : ℝ) + 1) ^ 4 ≤ q ^ (d - 1) := by
    let m : ℕ := d - 1; have hm_pos : 1 ≤ m := by dsimp [m]; omega
    have hm_cast : (m : ℝ) = (d : ℝ) - 1 := by dsimp [m]; rw [Nat.cast_sub hd1, Nat.cast_one]
    have hm_ge : 81 * B * (5 / Real.log q) ^ 5 ≤ (m : ℝ) := by
      have h1 : (D₂ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_D₂
      have h2 : 81 * B * (5 / Real.log q) ^ 5 + 2 ≤ (D₂ : ℝ) := by
        dsimp [D₂]; push_cast; linarith [Nat.le_ceil (81 * B * (5 / Real.log q) ^ 5)]
      linarith
    have hd_add_le : (d : ℝ) + 1 ≤ 3 * (m : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm_pos); linarith
    have hpow4 : ((d : ℝ) + 1) ^ 4 ≤ 81 * (m : ℝ) ^ 4 := by
      calc ((d : ℝ) + 1) ^ 4 ≤ (3 * (m : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hd_add_le 4
        _ = 81 * (m : ℝ) ^ 4 := by ring
    have hexp_q : ((m : ℝ) * Real.log q / 5) ^ 5 ≤ q ^ m := by
      have h := pow_five_div_le_exp (mul_nonneg (Nat.cast_nonneg m) hlog_q_pos.le)
      rwa [Real.exp_nat_mul, Real.exp_log (lt_trans zero_lt_one hq_gt1)] at h
    calc B * ((d : ℝ) + 1) ^ 4 ≤ 81 * B * (m : ℝ) ^ 4 := by nlinarith
      _ = (81 * B * (5 / Real.log q) ^ 5) * ((Real.log q / 5) ^ 5 * (m : ℝ) ^ 4) := by
          field_simp [hlog_q_pos.ne']
      _ ≤ (m : ℝ) * ((Real.log q / 5) ^ 5 * (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hm_ge (by positivity)
      _ = ((m : ℝ) * Real.log q / 5) ^ 5 := by ring
      _ ≤ q ^ m := hexp_q
  calc (rogersColorCount ρ d : ℝ) ≤ (B * ((d : ℝ) + 1) ^ 4) * r₁ ^ (d - 1) := hcount_real_le
    _ ≤ q ^ (d - 1) * r₁ ^ (d - 1) := mul_le_mul_of_nonneg_right hpoly_le_exp (by positivity)
    _ = (q * r₁) ^ (d - 1) := (mul_pow q r₁ (d - 1)).symm
    _ = (2 * ρ + ε) ^ (d - 1) := by dsimp [q]; rw [div_mul_cancel₀ _ hr₁_pos.ne']
/-- **Rogers–Prosanov Unit-Distance Sphere Colouring Theorem** (`thm_rogers_spheres`): for every
radius `ρ ≥ 1 / 2`, there exists a sequence `m : ℕ → ℕ` satisfying
`m d ≤ (2 * ρ + ε) ^ (d - 1)` eventually for every `ε > 0` such that for every dimension `d`,
the sphere `S(ρ, d)` can be coloured with `m d` colours (`1 ≤ m d`) with no monochromatic pairs
at Euclidean distance `1`. -/
theorem thm_rogers_spheres {ρ : ℝ} (hρ : 1 / 2 ≤ ρ) :
    ∃ m : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop, (m d : ℝ) ≤ (2 * ρ + ε) ^ (d - 1)) ∧
      ∀ d : ℕ, 1 ≤ m d ∧
        ∃ c : EuclideanSpace ℝ (Fin d) → Fin (m d), IsSphereUnitDistColoring ρ d (m d) c := by
  have hρ_pos : 0 < ρ := by linarith
  refine ⟨rogersColorCount ρ, fun ε hε ↦ ?_, fun d ↦
    ⟨rogersColorCount_pos ρ d, exists_sphereUnitDistColoring_rogersColorCount hρ_pos d⟩⟩
  rcases lt_or_eq_of_le hρ with hgt | rfl
  · exact eventually_rogersColorCount_le hgt hε
  · rw [Filter.eventually_atTop]
    refine ⟨⌈1 / ε⌉₊ + 1, fun d hd ↦ ?_⟩
    have hrc : rogersColorCount (1 / 2 : ℝ) d = 2 := by
      unfold rogersColorCount; simp
    rw [hrc]; norm_num
    have hber : 1 + ((d - 1 : ℕ) : ℝ) * ε ≤ (1 + ε) ^ (d - 1) :=
      one_add_mul_le_pow (by linarith) (d - 1)
    have hdm1 : 1 / ε ≤ ((d - 1 : ℕ) : ℝ) :=
      (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ d - 1))
    have hmul : 1 ≤ ((d - 1 : ℕ) : ℝ) * ε := by
      have := mul_le_mul_of_nonneg_right hdm1 hε.le
      rwa [div_mul_cancel₀ _ hε.ne'] at this
    linarith
/-! ### 2. Godbole–Skipper–Sunley Covering Matrices -/
/-- An `n × m` matrix `M : Fin n → Fin m → X` over `X` is an `r`-ary covering matrix if for every
`r`-tuple of row indices `a : Fin r → Fin n` and every pattern-compatible tuple `x : Fin r → X`
(satisfying `a i₁ = a i₂ → x i₁ = x i₂`), there exists a column `j : Fin m` such that `M (a i) j =
x i` for all `i : Fin r`. -/
def IsCoveringMatrix {n m : ℕ} {X : Type*} (r : ℕ) (M : Fin n → Fin m → X) : Prop :=
  ∀ (a : Fin r → Fin n) (x : Fin r → X), (∀ i₁ i₂ : Fin r, a i₁ = a i₂ → x i₁ = x i₂) →
    ∃ j : Fin m, ∀ i : Fin r, M (a i) j = x i
/-- Definitional unfolding of `IsCoveringMatrix`. -/
theorem isCoveringMatrix_def {n m : ℕ} {X : Type*} (r : ℕ) (M : Fin n → Fin m → X) :
    IsCoveringMatrix r M ↔ ∀ (a : Fin r → Fin n) (x : Fin r → X),
        (∀ i₁ i₂ : Fin r, a i₁ = a i₂ → x i₁ = x i₂) → ∃ j : Fin m, ∀ i : Fin r, M (a i) j = x i :=
  Iff.rfl
/-- Characterization of `IsCoveringMatrix`. -/
@[simp, grind =]
theorem isCoveringMatrix_iff {n m : ℕ} {X : Type*} (r : ℕ) (M : Fin n → Fin m → X) :
    IsCoveringMatrix r M ↔ ∀ (a : Fin r → Fin n) (x : Fin r → X),
        (∀ i₁ i₂ : Fin r, a i₁ = a i₂ → x i₁ = x i₂) → ∃ j : Fin m, ∀ i : Fin r, M (a i) j = x i :=
  Iff.rfl
/-- An `n × m` matrix `M : Fin n → Fin m → X` is an injective-row `r`-ary covering matrix if every
`r`-tuple of distinct rows `a : Fin r → Fin n` (`Function.Injective a`) contains among its columns
every tuple `x : Fin r → X`. -/ def IsInjectiveRowCoveringMatrix {n m : ℕ} {X : Type*} (r : ℕ)
    (M : Fin n → Fin m → X) : Prop := ∀ (a : Fin r → Fin n) (x : Fin r → X), Function.Injective a →
    ∃ j : Fin m, ∀ i : Fin r, M (a i) j = x i
/-- Definitional unfolding of `IsInjectiveRowCoveringMatrix`. -/
theorem isInjectiveRowCoveringMatrix_def {n m : ℕ} {X : Type*} (r : ℕ) (M : Fin n → Fin m → X) :
    IsInjectiveRowCoveringMatrix r M ↔ ∀ (a : Fin r → Fin n) (x : Fin r → X),
        Function.Injective a → ∃ j : Fin m, ∀ i : Fin r, M (a i) j = x i := Iff.rfl
/-- Every `IsCoveringMatrix` is an `IsInjectiveRowCoveringMatrix`. -/
theorem IsCoveringMatrix.isInjectiveRowCoveringMatrix {n m r : ℕ} {X : Type*}
    {M : Fin n → Fin m → X} (hM : IsCoveringMatrix r M) : IsInjectiveRowCoveringMatrix r M :=
  fun a x ha ↦ hM a x (fun _ _ h ↦ congrArg x (ha h))
/-- Explicit logarithmic column bound `⌊q ^ r * r * log (n * q + 1)⌋₊ + 1` for an `n × m` covering
matrix of strength `r` over an alphabet of size `q`. -/ def coveringMatrixCols (q r n : ℕ) : ℕ :=
  ⌊(q : ℝ) ^ r * (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1)⌋₊ + 1
/-- For every `q, r, n`, `1 ≤ coveringMatrixCols q r n`. -/
theorem coveringMatrixCols_pos (q r n : ℕ) : 1 ≤ coveringMatrixCols q r n := by
  unfold coveringMatrixCols; omega
/-- For fixed `q ≥ 1` and `r`, `coveringMatrixCols q r n = O_{r, q}(log₂ n)` for all `n ≥ 2`. -/
theorem coveringMatrixCols_le_const_mul_logb_two (q r : ℕ) (hq : 1 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → (coveringMatrixCols q r n : ℝ) ≤ C * Real.logb 2 n := by
  let C : ℝ := (q : ℝ) ^ r * (r : ℝ) * (Real.log 2 + Real.log (2 * (q : ℝ))) + 1
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2q_ge1 : (1 : ℝ) ≤ 2 * (q : ℝ) := by linarith
  have hC_pos : 0 < C := by dsimp [C]; positivity [Real.log_nonneg h2q_ge1]
  refine ⟨C, hC_pos, fun n hn ↦ ?_⟩; have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogb_ge1 : 1 ≤ Real.logb 2 n := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]; exact Real.log_le_log zero_lt_two hn_ge2
  have hlog_n_eq : Real.log n = Real.log 2 * Real.logb 2 n := by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  have hlog_nq_le : Real.log ((n : ℝ) * (q : ℝ) + 1) ≤
        (Real.log 2 + Real.log (2 * (q : ℝ))) * Real.logb 2 n := by
    have h1 : (n : ℝ) * (q : ℝ) + 1 ≤ (n : ℝ) * (2 * (q : ℝ)) := by nlinarith
    have h2 : Real.log ((n : ℝ) * (q : ℝ) + 1) ≤ Real.log ((n : ℝ) * (2 * (q : ℝ))) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by positivity) (by positivity), hlog_n_eq] at h2
    have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg h2q_ge1; nlinarith
  unfold coveringMatrixCols; push_cast
  have hfl : (⌊(q : ℝ) ^ r * (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1)⌋₊ : ℝ) ≤
      (q : ℝ) ^ r * (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1) := Nat.floor_le (by
      have : (0 : ℝ) ≤ (n : ℝ) * (q : ℝ) := by positivity
      positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ (n : ℝ) * (q : ℝ) + 1)])
  calc (⌊(q : ℝ) ^ r * (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1)⌋₊ : ℝ) + 1
      ≤ (q : ℝ) ^ r * (r : ℝ) * ((Real.log 2 + Real.log (2 * (q : ℝ))) * Real.logb 2 n) + 1 := by
        linarith [mul_le_mul_of_nonneg_left hlog_nq_le
          (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ r * (r : ℝ))]
    _ ≤ C * Real.logb 2 n := by dsimp [C]; nlinarith [hlogb_ge1]
private lemma card_good_columns_mul_pow_ge {n r : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (a : Fin r → Fin n) (x : Fin r → X)
    (hcompat : ∀ i₁ i₂ : Fin r, a i₁ = a i₂ → x i₁ = x i₂) : Fintype.card (Fin n → X) ≤
      (Finset.univ.filter (fun c : Fin n → X ↦ ∀ i : Fin r, c (a i) = x i)).card *
        (Fintype.card X) ^ r := by
  classical
  let S : Finset (Fin n) := Finset.image a Finset.univ
  have hS_le_r : S.card ≤ r := Finset.card_image_le.trans (by simp)
  have hS_le_n : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
  let Good : Finset (Fin n → X) :=
    Finset.univ.filter (fun c : Fin n → X ↦ ∀ i : Fin r, c (a i) = x i)
  let ComplType := {k : Fin n // k ∉ S}
  have hmem_S (i : Fin r) : a i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  let targetOnS (k : {k : Fin n // k ∈ S}) : X := x (Finset.mem_image.mp k.2).choose
  have htarget_eq (i : Fin r) : targetOnS ⟨a i, hmem_S i⟩ = x i :=
    hcompat _ i (Finset.mem_image.mp (hmem_S i)).choose_spec.2
  let toFun (c : {c : Fin n → X // c ∈ Good}) : ComplType → X := fun k ↦ c.1 k.1
  let invFun (g : ComplType → X) : {c : Fin n → X // c ∈ Good} :=
    ⟨fun k ↦ if hk : k ∈ S then targetOnS ⟨k, hk⟩ else g ⟨k, hk⟩, by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩; dsimp
      rw [dite_eq_left_of_eq_true (eq_true (hmem_S i)), htarget_eq i]⟩
  have hbij : {c : Fin n → X // c ∈ Good} ≃ (ComplType → X) :=
    ⟨toFun, invFun, fun ⟨c, hc⟩ ↦ by
      ext k; dsimp [toFun, invFun]; split_ifs with hk
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
        rw [htarget_eq i]; exact ((Finset.mem_filter.mp hc).2 i).symm
      · rfl,
    fun g ↦ by
      ext ⟨k, hk⟩; dsimp [toFun, invFun]; exact dite_eq_right_of_eq_false (eq_false hk)⟩
  have hcard_good : Good.card = (Fintype.card X) ^ (n - S.card) := by
    have h1 : Fintype.card {c : Fin n → X // c ∈ Good} = Fintype.card (ComplType → X) :=
      Fintype.card_congr hbij
    rw [Fintype.card_coe] at h1; rw [h1, Fintype.card_fun]
    have hcompl : Fintype.card ComplType = n - S.card := (by simp [ComplType]); rw [hcompl]
  rw [Fintype.card_fun, Fintype.card_fin, hcard_good, ← pow_add]
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
private lemma exists_column_card_uncovered_le {n r : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    [DecidableEq X] (U : Finset ((Fin r → Fin n) × (Fin r → X)))
    (hU_compat : ∀ p ∈ U, ∀ i₁ i₂ : Fin r, p.1 i₁ = p.1 i₂ → p.2 i₁ = p.2 i₂) : ∃ c : Fin n → X,
      ((U.filter (fun p : (Fin r → Fin n) × (Fin r → X) ↦
        ¬ ∀ i : Fin r, c (p.1 i) = p.2 i)).card : ℝ) ≤
        (1 - ((Fintype.card X : ℝ) ^ r)⁻¹) * (U.card : ℝ) := by
  let q := Fintype.card X; have hsum_ge : ∑ p ∈ U, Fintype.card (Fin n → X) ≤ ∑ p ∈ U,
          (Finset.univ.filter (fun c : Fin n → X ↦ ∀ i : Fin r, c (p.1 i) = p.2 i)).card * q ^ r :=
    Finset.sum_le_sum fun p hp ↦ card_good_columns_mul_pow_ge p.1 p.2 (hU_compat p hp)
  have hsum_swap : (∑ p ∈ U,
        (Finset.univ.filter (fun c : Fin n → X ↦ ∀ i : Fin r, c (p.1 i) = p.2 i)).card) =
      ∑ c : Fin n → X, (U.filter (fun p : (Fin r → Fin n) × (Fin r → X) ↦
          ∀ i : Fin r, c (p.1 i) = p.2 i)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  rw [← Finset.sum_mul, hsum_swap, Finset.sum_mul, Finset.sum_const, smul_eq_mul,
    show U.card * Fintype.card (Fin n → X) = ∑ _c : Fin n → X, U.card by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]] at hsum_ge
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum_ge; refine ⟨c, ?_⟩
  let P (p : (Fin r → Fin n) × (Fin r → X)) : Prop := ∀ i : Fin r, c (p.1 i) = p.2 i
  have hc_real : (U.card : ℝ) ≤ ((U.filter P).card : ℝ) * (q : ℝ) ^ r := by exact_mod_cast hc
  have hq_pos : 1 ≤ q := Fintype.card_pos; have hqr_pos : (0 : ℝ) < (q : ℝ) ^ r := by positivity
  have hcov_ge : ((q : ℝ) ^ r)⁻¹ * (U.card : ℝ) ≤ ((U.filter P).card : ℝ) := by
    rw [inv_mul_le_iff₀ hqr_pos, mul_comm]; exact hc_real
  have hpart_real : ((U.filter P).card : ℝ) + ((U.filter (fun p ↦ ¬ P p)).card : ℝ) =
      (U.card : ℝ) := by exact_mod_cast Finset.card_filter_add_card_filter_not P
  dsimp [P, q] at hpart_real hcov_ge; linarith
private lemma exists_partial_covering_columns {n r : ℕ} {X : Type*} [Fintype X] [Nonempty X]
    (U : Finset ((Fin r → Fin n) × (Fin r → X)))
    (hU_compat : ∀ p ∈ U, ∀ i₁ i₂ : Fin r, p.1 i₁ = p.1 i₂ → p.2 i₁ = p.2 i₂) : ∀ k : ℕ,
      ∃ (cols : Fin k → Fin n → X) (Uk : Finset ((Fin r → Fin n) × (Fin r → X))), Uk ⊆ U ∧
        (∀ p ∈ U, p ∉ Uk → ∃ j : Fin k, ∀ i : Fin r, cols j (p.1 i) = p.2 i) ∧
        (Uk.card : ℝ) ≤ (1 - ((Fintype.card X : ℝ) ^ r)⁻¹) ^ k * (U.card : ℝ) := by
  classical
  let q := Fintype.card X; have hq_pos : 1 ≤ q := Fintype.card_pos
  have hqr_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hq_pos)
  have h1mp_nn : 0 ≤ 1 - ((q : ℝ) ^ r)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hqr_ge1); intro k
  induction k with
  | zero =>
    refine ⟨Fin.elim0, U, Finset.Subset.rfl, ?_, by simp⟩
    intro p hpU hpUk; exact False.elim (hpUk hpU)
  | succ k ih =>
    rcases ih with ⟨cols, Uk, hUk_sub, hcols_cov, hUk_card⟩
    obtain ⟨c, hnext_card⟩ :=
      exists_column_card_uncovered_le Uk (fun p hp ↦ hU_compat p (hUk_sub hp))
    let Uk1 := Uk.filter (fun p : (Fin r → Fin n) × (Fin r → X) ↦
      ¬ ∀ i : Fin r, c (p.1 i) = p.2 i)
    refine ⟨Fin.cons c cols, Uk1, (Finset.filter_subset _ _).trans hUk_sub, ?_, ?_⟩
    · intro p hpU hpUk1
      by_cases hpUk : p ∈ Uk
      · have hcov_c : ∀ i : Fin r, c (p.1 i) = p.2 i := by
          by_contra hnot; exact hpUk1 (Finset.mem_filter.mpr ⟨hpUk, hnot⟩)
        exact ⟨0, hcov_c⟩
      · obtain ⟨j, hj⟩ := hcols_cov p hpU hpUk; exact ⟨j.succ, hj⟩
    · calc (Uk1.card : ℝ) ≤ (1 - ((q : ℝ) ^ r)⁻¹) * (Uk.card : ℝ) := hnext_card
        _ ≤ (1 - ((q : ℝ) ^ r)⁻¹) * ((1 - ((q : ℝ) ^ r)⁻¹) ^ k * (U.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hUk_card h1mp_nn
        _ = (1 - ((q : ℝ) ^ r)⁻¹) ^ (k + 1) * (U.card : ℝ) := by ring
/-- **Godbole–Skipper–Sunley Covering Matrix Theorem**: for every `n, r ∈ ℕ` and every finite
nonempty set `X`, there exists an `n × m` matrix `M : Fin n → Fin m → X` with
`m = coveringMatrixCols (Fintype.card X) r n = O_{r, |X|}(log₂ n)` satisfying
`IsCoveringMatrix r M` (and in particular `IsInjectiveRowCoveringMatrix r M`). -/
theorem thm_covering_matrix (n r : ℕ) (X : Type*) [Fintype X] [Nonempty X] :
    ∃ M : Fin n → Fin (coveringMatrixCols (Fintype.card X) r n) → X, IsCoveringMatrix r M := by
  classical
  let q := Fintype.card X; have hq_pos : 1 ≤ q := Fintype.card_pos
  let m := coveringMatrixCols q r n; let U : Finset ((Fin r → Fin n) × (Fin r → X)) :=
    Finset.univ.filter (fun p : (Fin r → Fin n) × (Fin r → X) ↦
      ∀ i₁ i₂ : Fin r, p.1 i₁ = p.1 i₂ → p.2 i₁ = p.2 i₂)
  have hU_compat : ∀ p ∈ U, ∀ i₁ i₂ : Fin r, p.1 i₁ = p.1 i₂ → p.2 i₁ = p.2 i₂ :=
    fun p hp ↦ (Finset.mem_filter.mp hp).2
  obtain ⟨cols, Um, _, hcols_cov, hUm_card⟩ := exists_partial_covering_columns U hU_compat m
  have hUm_empty : Um = ∅ := by
    let p_prob : ℝ := ((q : ℝ) ^ r)⁻¹
    have hqr_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast hq_pos)
    have hp_pos : 0 < p_prob := by dsimp [p_prob]; positivity
    have hp_le1 : p_prob ≤ 1 := inv_le_one_of_one_le₀ hqr_ge1
    have h1mp_le_exp : 1 - p_prob ≤ Real.exp (-p_prob) := by
      linarith [Real.add_one_le_exp (-p_prob)]
    have hpow_le : (1 - p_prob) ^ m ≤ Real.exp (-(m : ℝ) * p_prob) := by
      calc (1 - p_prob) ^ m ≤ (Real.exp (-p_prob)) ^ m :=
            pow_le_pow_left₀ (sub_nonneg.mpr hp_le1) h1mp_le_exp m
        _ = Real.exp (-(m : ℝ) * p_prob) := by rw [← Real.exp_nat_mul]; ring_nf
    have hm_gt : (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1) < (m : ℝ) * p_prob := by
      have hfl : (q : ℝ) ^ r * (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1) < (m : ℝ) := by
        dsimp [m, coveringMatrixCols]; push_cast
        exact Nat.lt_floor_add_one ((q : ℝ) ^ r * (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1))
      have hmul := mul_lt_mul_of_pos_right hfl hp_pos
      have hlhs : (q : ℝ) ^ r * (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1) * p_prob =
          (r : ℝ) * Real.log ((n : ℝ) * (q : ℝ) + 1) := by
        dsimp [p_prob]; field_simp [(by positivity : (q : ℝ) ^ r ≠ 0)]
      rwa [hlhs] at hmul
    by_cases hr0 : r = 0
    · subst hr0; have hp1 : p_prob = 1 := by dsimp [p_prob]; simp
      have hm_pos : 1 ≤ m := coveringMatrixCols_pos q 0 n
      have hzero : (1 - p_prob) ^ m = 0 := by rw [hp1, sub_self, zero_pow (by omega)]
      rw [hzero, zero_mul] at hUm_card
      have h0 : Um.card = 0 := by exact_mod_cast le_antisymm hUm_card (Nat.cast_nonneg _)
      exact Finset.card_eq_zero.mp h0
    · have hU_lt_pow : (U.card : ℝ) < ((n : ℝ) * (q : ℝ) + 1) ^ r := by
        have h1 : U.card ≤ (n * q) ^ r := by
          calc U.card ≤ Fintype.card ((Fin r → Fin n) × (Fin r → X)) := Finset.card_filter_le _ _
            _ = (n * q) ^ r := by
                rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
                  Fintype.card_fin, ← mul_pow]
        have h2 : (U.card : ℝ) ≤ ((n : ℝ) * (q : ℝ)) ^ r := by exact_mod_cast h1
        have h3 : ((n : ℝ) * (q : ℝ)) ^ r < ((n : ℝ) * (q : ℝ) + 1) ^ r :=
          pow_lt_pow_left₀ (by linarith) (by positivity) hr0
        exact lt_of_le_of_lt h2 h3
      have hexp_le : Real.exp (-(m : ℝ) * p_prob) ≤ (((n : ℝ) * (q : ℝ) + 1) ^ r)⁻¹ := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((n : ℝ) * (q : ℝ) + 1) ^ r),
          ← Real.exp_neg, Real.log_pow]
        exact Real.exp_le_exp.mpr (by linarith)
      have hcard_lt1 : (Um.card : ℝ) < 1 := by
        calc (Um.card : ℝ) ≤ (1 - p_prob) ^ m * (U.card : ℝ) := hUm_card
          _ ≤ Real.exp (-(m : ℝ) * p_prob) * (U.card : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
          _ ≤ (((n : ℝ) * (q : ℝ) + 1) ^ r)⁻¹ * (U.card : ℝ) :=
              mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg _)
          _ < 1 := by rw [inv_mul_lt_iff₀ (by positivity)]; linarith
      have h0 : Um.card < 1 := by exact_mod_cast hcard_lt1
      exact Finset.card_eq_zero.mp (Nat.lt_one_iff.mp h0)
  refine ⟨fun k j ↦ cols j k, fun a x hcompat ↦ ?_⟩
  have hpU : (a, x) ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcompat⟩
  exact hcols_cov (a, x) hpU (by simp [hUm_empty])
/-- Matching logarithmic lower bound for Theorem 36 ($\Omega_{r, |X|}(\log_2 n)$): for any
$r \ge 2$, $n \ge r$, finite alphabet $X$ with $|X| \ge 2$, and any injective-row $r$-ary covering
matrix $M : \mathrm{Fin}\,n \to \mathrm{Fin}\,m \to X$, all $n$ rows of $M$ are distinct, so
$\log_2 n / \log_2 |X| \le m$. -/
theorem coveringMatrix_cols_ge_logb_two {n m r : ℕ} {X : Type*} [Fintype X]
    (hr : 2 ≤ r) (hrn : r ≤ n) (hX : 2 ≤ Fintype.card X)
    {M : Fin n → Fin m → X} (hM : IsInjectiveRowCoveringMatrix r M) :
    Real.logb 2 n / Real.logb 2 (Fintype.card X) ≤ (m : ℝ) := by
  classical
  have hrow_inj : Function.Injective M := by
    intro u v huv
    by_contra hne
    obtain ⟨x₀, x₁, hxne⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card X)
    have hcard_rest : r - 2 ≤ ((Finset.univ.erase u).erase v).card := by
      have hv_mem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨fun h ↦ hne h.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard_rest
    let eS : Fin (r - 2) ≃ S := (Fintype.equivFinOfCardEq (by simp [hS_card])).symm
    let a : Fin r → Fin n := fun i ↦
      if h0 : i.1 = 0 then u
      else if h1 : i.1 = 1 then v
      else (eS ⟨i.1 - 2, by omega⟩).1
    have ha_inj : Function.Injective a := by
      intro i j hij
      have hS_ne : ∀ s ∈ S, s ≠ u ∧ s ≠ v := fun s hs ↦ by
        have h' := hS_sub hs
        exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h').2).1, (Finset.mem_erase.mp h').1⟩
      dsimp [a] at hij
      split_ifs at hij with hi0 hj0 hi1 hj1 hj1' hj0' hi1'
      · exact Fin.ext (by omega)
      · exact absurd hij hne
      · exact absurd hij.symm (hS_ne _ (eS _).2).1
      · exact absurd hij.symm hne
      · exact Fin.ext (by omega)
      · exact absurd hij.symm (hS_ne _ (eS _).2).2
      · exact absurd hij (hS_ne _ (eS _).2).1
      · exact absurd hij (hS_ne _ (eS _).2).2
      · have hidx : i.1 - 2 = j.1 - 2 := congrArg Fin.val (eS.injective (Subtype.ext hij))
        exact Fin.ext (by omega)
    let x : Fin r → X := fun i ↦ if i.1 = 0 then x₀ else x₁
    obtain ⟨j, hj⟩ := hM a x ha_inj
    have h0 : M u j = x₀ := by
      have := hj ⟨0, by omega⟩
      simpa [a, x] using this
    have h1 : M v j = x₁ := by
      have := hj ⟨1, by omega⟩
      simpa [a, x] using this
    exact hxne (h0.symm.trans ((congrFun huv j).trans h1))
  have hcard_le : n ≤ (Fintype.card X) ^ m := by
    have h1 := Fintype.card_le_of_injective M hrow_inj
    simpa [Fintype.card_fun, Fintype.card_fin] using h1
  have hcard_real : (n : ℝ) ≤ (Fintype.card X : ℝ) ^ m := by exact_mod_cast hcard_le
  have hq_gt1 : (1 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card X)
  have hlogX_pos : 0 < Real.logb 2 (Fintype.card X) := Real.logb_pos one_lt_two hq_gt1
  rw [div_le_iff₀ hlogX_pos]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc Real.logb 2 n ≤ Real.logb 2 ((Fintype.card X : ℝ) ^ m) :=
        Real.logb_le_logb_of_le one_lt_two hn_pos hcard_real
    _ = (m : ℝ) * Real.logb 2 (Fintype.card X) := Real.logb_pow _ _ _
/-! ### 3. Commuting PVMs and Compactness of Orthonormal Bases -/
/-- A continuous linear operator `P : H →L[ℂ] H` on a complex inner product space is an orthogonal
projection if it is idempotent (`P.comp P = P`) and symmetric (`⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ`). -/
def IsOrthogonalProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) : Prop := P.comp P = P ∧ ∀ x y : H, inner ℂ (P x) y = inner ℂ x (P y)
/-- Definitional unfolding of `IsOrthogonalProj`. -/
theorem isOrthogonalProj_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) :
    IsOrthogonalProj P ↔ P.comp P = P ∧ ∀ x y : H, inner ℂ (P x) y = inner ℂ x (P y) := Iff.rfl
/-- Characterization of `IsOrthogonalProj`. -/
@[simp, grind =]
theorem isOrthogonalProj_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (P : H →L[ℂ] H) :
    IsOrthogonalProj P ↔ P.comp P = P ∧ ∀ x y : H, inner ℂ (P x) y = inner ℂ x (P y) := Iff.rfl
/-- An idempotent self-adjoint continuous linear operator on a complete complex inner product space
satisfies `IsOrthogonalProj`. -/
theorem IsOrthogonalProj.of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {P : H →L[ℂ] H}
    (hidem : P.comp P = P) (hsa : IsSelfAdjoint P) : IsOrthogonalProj P :=
  ⟨hidem, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa⟩
/-- For an orthogonal projection `P`, `P (P x) = P x`. -/
theorem IsOrthogonalProj.apply_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →L[ℂ] H} (hP : IsOrthogonalProj P) (x : H) : P (P x) = P x := DFunLike.congr_fun hP.1 x
/-- For an orthogonal projection `P`, `I - P` is also an orthogonal projection. -/
theorem IsOrthogonalProj.id_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →L[ℂ] H} (hP : IsOrthogonalProj P) :
    IsOrthogonalProj (ContinuousLinearMap.id ℂ H - P) := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · ext x; simp [hP.apply_apply]
  · simp [inner_sub_left, inner_sub_right, hP.2 x y]
/-- The product of two commuting orthogonal projections is an orthogonal projection. -/
theorem IsOrthogonalProj.comp_of_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P Q : H →L[ℂ] H} (hP : IsOrthogonalProj P) (hQ : IsOrthogonalProj Q) (hcomm : Commute P Q) :
    IsOrthogonalProj (P.comp Q) := by
  have hPQ : ∀ z : H, P (Q z) = Q (P z) := DFunLike.congr_fun hcomm.eq; refine ⟨?_, fun x y ↦ ?_⟩
  · ext x; change P (Q (P (Q x))) = P (Q x); rw [← hPQ (Q x), hP.apply_apply, hQ.apply_apply]
  · calc inner ℂ ((P.comp Q) x) y = inner ℂ (Q x) (P y) := hP.2 (Q x) y
      _ = inner ℂ x (Q (P y)) := hQ.2 x (P y)
      _ = inner ℂ x ((P.comp Q) y) := by rw [← hPQ y]; rfl
/-- For an orthogonal projection `P`, `‖P x‖ ^ 2 = RCLike.re ⟪x, P x⟫_ℂ`. -/
theorem IsOrthogonalProj.norm_sq_eq_re_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : H →L[ℂ] H} (hP : IsOrthogonalProj P) (x : H) :
    ‖P x‖ ^ 2 = RCLike.re (inner ℂ x (P x)) := by
  have h1 : ‖P x‖ ^ 2 = RCLike.re (inner ℂ (P x) (P x)) :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (P x)).symm
  rw [h1, hP.2 x (P x), hP.apply_apply]
/-- Pythagorean decomposition for an orthogonal projection `P`: `‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^
2`. -/ theorem IsOrthogonalProj.norm_sq_eq_add_norm_sub_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {P : H →L[ℂ] H} (hP : IsOrthogonalProj P) (x : H) :
    ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  have hsub := hP.id_sub
  rw [hP.norm_sq_eq_re_inner, show x - P x = (ContinuousLinearMap.id ℂ H - P) x by rfl,
    hsub.norm_sq_eq_re_inner]
  have hadd : inner ℂ x (P x) + inner ℂ x ((ContinuousLinearMap.id ℂ H - P) x) = inner ℂ x x := by
    rw [← inner_add_right]; simp
  have hre := congrArg RCLike.re hadd; rw [map_add] at hre
  have hself : ‖x‖ ^ 2 = RCLike.re (inner ℂ x x) := (inner_self_eq_norm_sq (𝕜 := ℂ) x).symm
  linarith
/-- Every orthogonal projection is contractive: `‖P x‖ ≤ ‖x‖`. -/
theorem IsOrthogonalProj.norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →L[ℂ] H} (hP : IsOrthogonalProj P) (x : H) : ‖P x‖ ≤ ‖x‖ := by
  have hsq : ‖P x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [hP.norm_sq_eq_add_norm_sub_sq x, sq_nonneg ‖x - P x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
/-- Two commuting idempotent continuous linear operators `P, Q : H →L[ℂ] H` satisfying `‖P - Q‖ <
1` are equal. -/
theorem eq_of_commute_of_norm_sub_lt_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {P Q : H →L[ℂ] H} (hP : P.comp P = P) (hQ : Q.comp Q = Q)
    (hcomm : Commute P Q) (hnorm : ‖P - Q‖ < 1) : P = Q := by
  have hPP : ∀ z : H, P (P z) = P z := DFunLike.congr_fun hP
  have hQQ : ∀ z : H, Q (Q z) = Q z := DFunLike.congr_fun hQ
  have hPQ : ∀ z : H, P (Q z) = Q (P z) := DFunLike.congr_fun hcomm.eq; ext x
  have h1 : P x - P (Q x) = 0 := by
    set u := P x - P (Q x); have hPu : P u = u := by dsimp [u]; rw [map_sub, hPP x, hPP (Q x)]
    have hQu : Q u = 0 := by dsimp [u]; rw [map_sub, ← hPQ x, ← hPQ (Q x), hQQ x, sub_self]
    have hPQu : (P - Q) u = u := by rw [sub_apply, hPu, hQu, sub_zero]
    have hle : ‖u‖ ≤ ‖P - Q‖ * ‖u‖ := by simpa [hPQu] using ContinuousLinearMap.le_opNorm (P - Q) u
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg u]) (norm_nonneg u))
  have h2 : Q x - Q (P x) = 0 := by
    set w := Q x - Q (P x); have hQw : Q w = w := by dsimp [w]; rw [map_sub, hQQ x, hQQ (P x)]
    have hPw : P w = 0 := by dsimp [w]; rw [map_sub, hPQ x, hPQ (P x), hPP x, sub_self]
    have hPQw : (P - Q) w = -w := by rw [sub_apply, hPw, hQw, zero_sub]
    have hle : ‖w‖ ≤ ‖P - Q‖ * ‖w‖ := by
      have := ContinuousLinearMap.le_opNorm (P - Q) w; rwa [hPQw, norm_neg] at this
    exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg w))
  rw [sub_eq_zero.mp h1, hPQ x, ← sub_eq_zero.mp h2]
/-- A finite family `E : S → (H →L[ℂ] H)` of continuous linear operators on a complex inner product
space is a projection-valued measurement (`IsPVMFamily`) if each `E s` is an orthogonal projection
and `∑ s, E s = id`. -/
def IsPVMFamily {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S]
    (E : S → (H →L[ℂ] H)) : Prop :=
  (∀ s : S, IsOrthogonalProj (E s)) ∧ ∑ s : S, E s = ContinuousLinearMap.id ℂ H
/-- Definitional unfolding of `IsPVMFamily`. -/
theorem isPVMFamily_def {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S]
    (E : S → (H →L[ℂ] H)) : IsPVMFamily E ↔
      (∀ s : S, IsOrthogonalProj (E s)) ∧ ∑ s : S, E s = ContinuousLinearMap.id ℂ H := Iff.rfl
/-- Characterization of `IsPVMFamily`. -/
@[simp, grind =]
theorem isPVMFamily_iff {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype S]
    (E : S → (H →L[ℂ] H)) : IsPVMFamily E ↔
      (∀ s : S, IsOrthogonalProj (E s)) ∧ ∑ s : S, E s = ContinuousLinearMap.id ℂ H := Iff.rfl
/-- For a PVM `E`, `∑ s, E s x = x` for every vector `x`. -/
theorem IsPVMFamily.sum_apply {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype S] {E : S → (H →L[ℂ] H)} (hE : IsPVMFamily E) (x : H) : ∑ s : S, E s x = x := by
  rw [← _root_.sum_apply, hE.2, ContinuousLinearMap.id_apply]
/-- For a PVM `E`, `∑ s, ‖E s x‖ ^ 2 = ‖x‖ ^ 2` for every vector `x`. -/
theorem IsPVMFamily.sum_norm_sq_eq {H S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype S] {E : S → (H →L[ℂ] H)} (hE : IsPVMFamily E) (x : H) :
    ∑ s : S, ‖E s x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hterm (s : S) : ‖E s x‖ ^ 2 = RCLike.re (inner ℂ x (E s x)) :=
    (hE.1 s).norm_sq_eq_re_inner x
  simp_rw [hterm]; rw [← map_sum, ← inner_sum, hE.sum_apply]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x
/-- Distinct projectors in a PVM are mutually orthogonal: `s₁ ≠ s₂ → (E s₁).comp (E s₂) = 0`. -/
theorem IsPVMFamily.comp_eq_zero_of_ne {H S : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype S] {E : S → (H →L[ℂ] H)} (hE : IsPVMFamily E)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂) : (E s₁).comp (E s₂) = 0 := by
  classical
  ext y; have hsum := hE.sum_norm_sq_eq (E s₂ y)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₂), (hE.1 s₂).apply_apply] at hsum
  have hrest_zero : ∑ s ∈ Finset.univ.erase s₂, ‖E s (E s₂ y)‖ ^ 2 = 0 := by linarith
  have hmem : s₁ ∈ Finset.univ.erase s₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s₁⟩
  have hle : ‖E s₁ (E s₂ y)‖ ^ 2 ≤ ∑ s ∈ Finset.univ.erase s₂, ‖E s (E s₂ y)‖ ^ 2 :=
    Finset.single_le_sum (f := fun s ↦ ‖E s (E s₂ y)‖ ^ 2) (fun s _ ↦ sq_nonneg _) hmem
  have h0 : ‖E s₁ (E s₂ y)‖ = 0 :=
    le_antisymm (by nlinarith [hle, hrest_zero, norm_nonneg (E s₁ (E s₂ y))]) (norm_nonneg _)
  exact norm_eq_zero.mp h0
/-- Applied form of `IsPVMFamily.comp_eq_zero_of_ne`: `s₁ ≠ s₂ → E s₁ (E s₂ y) = 0`. -/
theorem IsPVMFamily.apply_apply_eq_zero_of_ne {H S : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [Fintype S] {E : S → (H →L[ℂ] H)} (hE : IsPVMFamily E)
    {s₁ s₂ : S} (hne : s₁ ≠ s₂) (y : H) : E s₁ (E s₂ y) = 0 :=
  DFunLike.congr_fun (hE.comp_eq_zero_of_ne hne) y
private def orthonormalBasisOfOrthonormal {d : ℕ}
    {u : Fin d → EuclideanSpace ℂ (Fin d)} (hu : Orthonormal ℂ u) :
    OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
  OrthonormalBasis.mkOfOrthogonalEqBot hu (by
    have h1 : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = d := by
      rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
    have h2 := (Submodule.span ℂ (Set.range u)).finrank_add_finrank_orthogonal
    rw [h1, finrank_euclideanSpace_fin] at h2; exact Submodule.finrank_eq_zero.mp (by omega))
private lemma coe_orthonormalBasisOfOrthonormal {d : ℕ}
    {u : Fin d → EuclideanSpace ℂ (Fin d)} (hu : Orthonormal ℂ u) :
    (orthonormalBasisOfOrthonormal hu : Fin d → EuclideanSpace ℂ (Fin d)) = u :=
  OrthonormalBasis.coe_of_orthogonal_eq_bot_mk hu _
private lemma exists_pvm_orthonormal_family {d : ℕ} {S : Type*} [Fintype S]
    {E : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))} (hE : IsPVMFamily E) :
    ∀ k ≤ d, ∃ (u : Fin k → EuclideanSpace ℂ (Fin d)) (τ : Fin k → S),
        Orthonormal ℂ u ∧ ∀ j : Fin k, E (τ j) (u j) = u j := by
  classical
  intro k
  induction k with
  | zero =>
    intro _; exact ⟨Fin.elim0, Fin.elim0, ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩, fun j ↦ j.elim0⟩
  | succ k ih =>
    intro hk_le; obtain ⟨u, τ, hu_orth, hu_eig⟩ := ih (Nat.le_of_succ_le hk_le)
    let U : Submodule ℂ (EuclideanSpace ℂ (Fin d)) := Submodule.span ℂ (Set.range u)
    have hrank_U : Module.finrank ℂ U ≤ k := (finrank_span_le_card (Set.range u)).trans
        ((Set.toFinset_range u ▸ Finset.card_image_le).trans (by simp))
    have hrank_orth : 0 < Module.finrank ℂ (Uᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin d))) := by
      have hadd := U.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace_fin] at hadd; omega
    have hU_orth_ne : (Uᗮ : Submodule ℂ (EuclideanSpace ℂ (Fin d))) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hrank_orth; omega
    obtain ⟨x, hx_orth, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_orth_ne
    have hex_s : ∃ s₀ : S, E s₀ x ≠ 0 := by
      by_contra hno; push Not at hno; have hsum := hE.sum_apply x
      rw [Finset.sum_eq_zero (fun s _ ↦ hno s)] at hsum; exact hx_ne hsum.symm
    rcases hex_s with ⟨s₀, hs₀_ne⟩
    have hnorm_pos : 0 < ‖E s₀ x‖ := norm_pos_iff.mpr hs₀_ne
    let y : EuclideanSpace ℂ (Fin d) := ((‖E s₀ x‖ : ℂ)⁻¹) • (E s₀ x)
    have hy_norm : ‖y‖ = 1 := by
      dsimp [y]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
        inv_mul_cancel₀ hnorm_pos.ne']
    have hy_eig : E s₀ y = y := by dsimp [y]; rw [map_smul, (hE.1 s₀).apply_apply]
    have hy_orth_u (j : Fin k) : inner ℂ y (u j) = 0 := by
      have huj_mem : u j ∈ U := Submodule.subset_span (Set.mem_range_self j)
      have hx_uj : inner ℂ (u j) x = 0 := (Submodule.mem_orthogonal U x).mp hx_orth (u j) huj_mem
      have hEs₀_uj : inner ℂ (E s₀ (u j)) x = 0 := by
        by_cases hst : s₀ = τ j
        · rw [hst, hu_eig j, hx_uj]
        · rw [← hu_eig j, hE.apply_apply_eq_zero_of_ne hst, inner_zero_left]
      have hinner_Es₀ : inner ℂ (E s₀ x) (u j) = 0 := by
        rw [(hE.1 s₀).2 x (u j), ← inner_conj_symm, hEs₀_uj, map_zero]
      dsimp [y]; rw [inner_smul_left, hinner_Es₀, mul_zero]
    refine ⟨Fin.cons y u, Fin.cons s₀ τ, ?_, ?_⟩
    · rw [orthonormal_iff_ite]; intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [inner_self_eq_norm_sq_to_K, hy_norm]
      · rw [Fin.cons_zero, Fin.cons_succ, hy_orth_u j']; split_ifs with h
        · exact False.elim (Fin.succ_ne_zero j' h.symm)
        · rfl
      · have h0 : inner ℂ (u i') y = 0 := by rw [← inner_conj_symm, hy_orth_u i', map_zero]
        rw [Fin.cons_succ, Fin.cons_zero, h0]; split_ifs with h
        · exact False.elim (Fin.succ_ne_zero i' h)
        · rfl
      · simpa [Fin.cons_succ, Fin.succ_inj] using (orthonormal_iff_ite.mp hu_orth) i' j'
    · intro j; refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact hy_eig
      · simpa using hu_eig j'
/-- Every PVM `E : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))` admits an
orthonormal eigenbasis `u : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))` and an outcome
assignment `τ : Fin d → S` such that `E (τ j) (u j) = u j` for every `j : Fin d`. -/
theorem IsPVMFamily.exists_orthonormalBasis_eigen {d : ℕ} {S : Type*} [Fintype S]
    {E : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))} (hE : IsPVMFamily E) :
    ∃ (u : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (τ : Fin d → S),
      ∀ j : Fin d, E (τ j) (u j) = u j := by
  obtain ⟨u, τ, hu_orth, hu_eig⟩ := exists_pvm_orthonormal_family hE d le_rfl
  refine ⟨orthonormalBasisOfOrthonormal hu_orth, τ, fun j ↦ ?_⟩
  rw [congr_fun (coe_orthonormalBasisOfOrthonormal hu_orth) j]; exact hu_eig j
/-- The critical threshold `α(d) = √((1 + √(1 - 1 / d²)) / 2)` for common almost-eigenbases
of commuting projection-valued measurements. -/
def pvmThreshold (d : ℕ) : ℝ := Real.sqrt ((1 + Real.sqrt (1 - 1 / (d : ℝ) ^ 2)) / 2)
/-- For every `d ≥ 1`, `pvmThreshold d < 1`. -/
theorem pvmThreshold_lt_one {d : ℕ} (hd : 1 ≤ d) : pvmThreshold d < 1 := by
  unfold pvmThreshold; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub_nn : 0 ≤ 1 - 1 / (d : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hsq_lt1 : Real.sqrt (1 - 1 / (d : ℝ) ^ 2) < 1 :=
    (Real.sqrt_lt_sqrt_iff hsub_nn).mpr (sub_lt_self 1 (by positivity)) |>.trans_eq Real.sqrt_one
  have hmid_lt1 : (1 + Real.sqrt (1 - 1 / (d : ℝ) ^ 2)) / 2 < 1 := by linarith
  exact (Real.sqrt_lt_sqrt_iff (by positivity)).mpr hmid_lt1 |>.trans_eq Real.sqrt_one
/-- For every `d ≥ 1`, `(pvmThreshold d - √(1 - pvmThreshold d ^ 2)) ^ 2 = ((d : ℝ) - 1) / (d :
ℝ)`. -/ theorem pvmThreshold_sub_sqrt_sq {d : ℕ} (hd : 1 ≤ d) :
    (pvmThreshold d - Real.sqrt (1 - pvmThreshold d ^ 2)) ^ 2 = ((d : ℝ) - 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsub_nn : 0 ≤ 1 - 1 / (d : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  have hα_nn : 0 ≤ pvmThreshold d := Real.sqrt_nonneg _
  have hα_sq : pvmThreshold d ^ 2 = (1 + Real.sqrt (1 - 1 / (d : ℝ) ^ 2)) / 2 := by
    unfold pvmThreshold; exact Real.sq_sqrt (by positivity)
  have h1mα_sq : 1 - pvmThreshold d ^ 2 = (1 - Real.sqrt (1 - 1 / (d : ℝ) ^ 2)) / 2 := by
    rw [hα_sq]; ring
  have h1mα_nn : 0 ≤ 1 - pvmThreshold d ^ 2 := by have hlt := pvmThreshold_lt_one hd; nlinarith
  have hprod_sq : (pvmThreshold d * Real.sqrt (1 - pvmThreshold d ^ 2)) ^ 2 =
      (1 / (2 * (d : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h1mα_nn, h1mα_sq, hα_sq]
    have hdiff : ((1 + Real.sqrt (1 - 1 / (d : ℝ) ^ 2)) / 2) *
        ((1 - Real.sqrt (1 - 1 / (d : ℝ) ^ 2)) / 2) =
        (1 - Real.sqrt (1 - 1 / (d : ℝ) ^ 2) ^ 2) / 4 := by ring
    rw [hdiff, Real.sq_sqrt hsub_nn]; field_simp [hd_pos.ne']; ring
  have hprod : pvmThreshold d * Real.sqrt (1 - pvmThreshold d ^ 2) = 1 / (2 * (d : ℝ)) :=
    (sq_eq_sq₀ (mul_nonneg hα_nn (Real.sqrt_nonneg _)) (by positivity)).mp hprod_sq
  calc (pvmThreshold d - Real.sqrt (1 - pvmThreshold d ^ 2)) ^ 2
      = pvmThreshold d ^ 2 + Real.sqrt (1 - pvmThreshold d ^ 2) ^ 2 -
          2 * (pvmThreshold d * Real.sqrt (1 - pvmThreshold d ^ 2)) := by ring
    _ = 1 - 2 * (1 / (2 * (d : ℝ))) := by rw [Real.sq_sqrt h1mα_nn, hprod]; ring
    _ = ((d : ℝ) - 1) / (d : ℝ) := by field_simp [hd_pos.ne']
private lemma eq_zero_of_isOrthogonalProj_of_sum_norm_sq_lt_one {d : ℕ}
    {P : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)} (hP : IsOrthogonalProj P)
    (v : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)))
    (hsum : ∑ j : Fin d, ‖P (v j)‖ ^ 2 < 1) : P = 0 := by
  by_contra hne
  have hex : ∃ x : EuclideanSpace ℂ (Fin d), P x ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (ContinuousLinearMap.ext hall)
  rcases hex with ⟨x, hx⟩
  have hnorm_pos : 0 < ‖P x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℂ (Fin d) := ((‖P x‖ : ℂ)⁻¹) • (P x)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
      inv_mul_cancel₀ hnorm_pos.ne']
  have hPu : P u = u := by dsimp [u]; rw [map_smul, hP.apply_apply]
  have hparseval : ∑ j : Fin d, ‖inner ℂ (v j) u‖ ^ 2 = 1 := by
    have h1 := v.repr.norm_map u; rw [hu_norm] at h1
    have h2 : ‖v.repr u‖ ^ 2 = ∑ j : Fin d, ‖(v.repr u) j‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (v.repr u)
    rw [h1, one_pow] at h2; have h3 : ∀ j : Fin d, (v.repr u) j = inner ℂ (v j) u :=
      fun j ↦ OrthonormalBasis.repr_apply_apply v u j
    simp_rw [h3] at h2; exact h2.symm
  have hterm_le (j : Fin d) : ‖inner ℂ (v j) u‖ ^ 2 ≤ ‖P (v j)‖ ^ 2 := by
    have h1 : inner ℂ (v j) u = inner ℂ (P (v j)) u := by conv_lhs => rw [← hPu, ← hP.2 (v j) u]
    rw [h1]
    have hcs : ‖inner ℂ (P (v j)) u‖ ≤ ‖P (v j)‖ := by
      calc ‖inner ℂ (P (v j)) u‖ ≤ ‖P (v j)‖ * ‖u‖ := norm_inner_le_norm (P (v j)) u
        _ = ‖P (v j)‖ := by rw [hu_norm, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
  have hle : (1 : ℝ) ≤ ∑ j : Fin d, ‖P (v j)‖ ^ 2 := by
    rw [← hparseval]; exact Finset.sum_le_sum fun j _ ↦ hterm_le j
  linarith
/-- For a finite outcome set `S`, dimension `d ≥ 1`, and two commuting PVMs
`E, F : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))`, `E = F` if and only if
there exist an orthonormal basis `v` of `ℂ^d` and a partition `τ : Fin d → S` of `[d]` such that
`pvmThreshold d < ‖E (τ j) (v j)‖` and `pvmThreshold d < ‖F (τ j) (v j)‖` for every `j : Fin d`. -/
theorem lem_close_PVMs_means_equal {d : ℕ} (hd : 1 ≤ d) {S : Type*} [Fintype S]
    {E F : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))}
    (hE : IsPVMFamily E) (hF : IsPVMFamily F) (hcomm : ∀ s₁ s₂ : S, Commute (E s₁) (F s₂)) :
    E = F ↔ ∃ (v : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (τ : Fin d → S),
        ∀ j : Fin d, pvmThreshold d < ‖E (τ j) (v j)‖ ∧ pvmThreshold d < ‖F (τ j) (v j)‖ := by
  classical
  constructor
  · rintro rfl; obtain ⟨v, τ, hv_eig⟩ := hE.exists_orthonormalBasis_eigen
    refine ⟨v, τ, fun j ↦ ?_⟩; rw [hv_eig j, v.orthonormal.1 j]
    exact ⟨pvmThreshold_lt_one hd, pvmThreshold_lt_one hd⟩
  · rintro ⟨v, τ, hgt⟩; let G : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
      fun s ↦ (E s).comp (F s)
    have hG_proj (s : S) : IsOrthogonalProj (G s) := (hE.1 s).comp_of_commute (hF.1 s) (hcomm s s)
    have hG_disj_apply {s₁ s₂ : S} (hne : s₁ ≠ s₂) (z : EuclideanSpace ℂ (Fin d)) :
        G s₁ (G s₂ z) = 0 := by
      dsimp [G]; have hcomm_apply : F s₁ (E s₂ (F s₂ z)) = E s₂ (F s₁ (F s₂ z)) :=
        DFunLike.congr_fun (hcomm s₂ s₁).symm.eq (F s₂ z)
      rw [hcomm_apply, hE.apply_apply_eq_zero_of_ne hne]
    let Gsum : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) := ∑ s : S, G s
    have hGsum_apply (z : EuclideanSpace ℂ (Fin d)) : Gsum z = ∑ s : S, G s z := by
      dsimp [Gsum]; rw [← _root_.sum_apply]
    have hGsum_proj : IsOrthogonalProj Gsum := by
      refine ⟨ContinuousLinearMap.ext fun x ↦ ?_, fun x y ↦ ?_⟩
      · change Gsum (Gsum x) = Gsum x; rw [hGsum_apply, hGsum_apply]
        refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [map_sum, Finset.sum_eq_single s₁]
        · exact (hG_proj s₁).apply_apply x
        · intro s₂ _ hne; exact hG_disj_apply hne.symm x
        · intro hnot; exact False.elim (hnot (Finset.mem_univ s₁))
      · rw [hGsum_apply, hGsum_apply, sum_inner, inner_sum]
        refine Finset.sum_congr rfl fun s _ ↦ (hG_proj s).2 x y
    have hGsum_norm_sq (x : EuclideanSpace ℂ (Fin d)) : ‖Gsum x‖ ^ 2 = ∑ s : S, ‖G s x‖ ^ 2 := by
      rw [hGsum_proj.norm_sq_eq_re_inner, hGsum_apply, inner_sum, map_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ((hG_proj s).norm_sq_eq_re_inner x).symm
    let α := pvmThreshold d; have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
    have hG_lb (j : Fin d) : ((d : ℝ) - 1) / (d : ℝ) < ‖G (τ j) (v j)‖ ^ 2 := by
      let s := τ j; let w := v j - F s (v j)
      have hpyth := (hF.1 s).norm_sq_eq_add_norm_sub_sq (v j)
      rw [v.orthonormal.1 j, one_pow] at hpyth
      have hFs_gt : α ^ 2 < ‖F s (v j)‖ ^ 2 := (sq_lt_sq₀ hα_nn (norm_nonneg _)).mpr (hgt j).2
      have hw_sq_lt : ‖w‖ ^ 2 < 1 - α ^ 2 := by dsimp [w]; linarith
      have hw_lt : ‖w‖ < Real.sqrt (1 - α ^ 2) := (Real.lt_sqrt (norm_nonneg w)).mpr hw_sq_lt
      have hEw_le : ‖E s w‖ ≤ ‖w‖ := (hE.1 s).norm_le w
      have htri : ‖E s (v j)‖ ≤ ‖G s (v j)‖ + ‖E s w‖ := by
        have hsplit : E s (v j) = G s (v j) + E s w := by
          change E s (v j) = E s (F s (v j)) + E s (v j - F s (v j)); rw [map_sub, add_sub_cancel]
        rw [hsplit]; exact norm_add_le _ _
      have hEs_gt : α < ‖E s (v j)‖ := (hgt j).1
      have hGs_gt : α - Real.sqrt (1 - α ^ 2) < ‖G s (v j)‖ := by linarith
      have hdiff_nn : 0 ≤ α - Real.sqrt (1 - α ^ 2) := by
        have h1 : 1 - α ^ 2 ≤ α ^ 2 := by
          unfold α pvmThreshold; rw [Real.sq_sqrt (by positivity)]
          have : 0 ≤ Real.sqrt (1 - 1 / (d : ℝ) ^ 2) := Real.sqrt_nonneg _; linarith
        have h2 : Real.sqrt (1 - α ^ 2) ≤ α := (Real.sqrt_le_left hα_nn).mpr h1; linarith
      have hsq_lt := (sq_lt_sq₀ hdiff_nn (norm_nonneg _)).mpr hGs_gt
      rwa [pvmThreshold_sub_sqrt_sq hd] at hsq_lt
    let P := ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) - Gsum
    have hP_proj : IsOrthogonalProj P := hGsum_proj.id_sub
    have hP_term_lt (j : Fin d) : ‖P (v j)‖ ^ 2 < 1 / (d : ℝ) := by
      have hpyth := hGsum_proj.norm_sq_eq_add_norm_sub_sq (v j)
      rw [v.orthonormal.1 j, one_pow] at hpyth
      have hle_sum : ‖G (τ j) (v j)‖ ^ 2 ≤ ‖Gsum (v j)‖ ^ 2 := by
        rw [hGsum_norm_sq]; exact Finset.single_le_sum (f := fun s ↦ ‖G s (v j)‖ ^ 2)
          (fun s _ ↦ sq_nonneg _) (Finset.mem_univ (τ j))
      have h1 : 1 - ((d : ℝ) - 1) / (d : ℝ) = 1 / (d : ℝ) := by
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd; field_simp [hd_pos.ne']; ring
      have hPv : P (v j) = v j - Gsum (v j) := rfl; rw [hPv]; linarith [hG_lb j]
    have hP_sum_lt : ∑ j : Fin d, ‖P (v j)‖ ^ 2 < 1 := by
      have hlt : ∑ j : Fin d, ‖P (v j)‖ ^ 2 < ∑ _j : Fin d, (1 / (d : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
          (fun j _ ↦ hP_term_lt j)
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      rwa [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne'] at hlt
    have hP_zero : P = 0 := eq_zero_of_isOrthogonalProj_of_sum_norm_sq_lt_one hP_proj v hP_sum_lt
    have hGsum_id : Gsum = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d)) :=
      (sub_eq_zero.mp hP_zero).symm
    funext s₀; refine ContinuousLinearMap.ext fun z ↦ ?_
    have hFs₀ : F s₀ z = G s₀ z := by
      calc F s₀ z = Gsum (F s₀ z) := by rw [hGsum_id]; rfl
        _ = ∑ s : S, G s (F s₀ z) := hGsum_apply (F s₀ z)
        _ = G s₀ z := by
            rw [Finset.sum_eq_single s₀]
            · change E s₀ (F s₀ (F s₀ z)) = E s₀ (F s₀ z); rw [(hF.1 s₀).apply_apply]
            · intro s _ hne; change E s (F s (F s₀ z)) = 0
              rw [hF.apply_apply_eq_zero_of_ne hne, map_zero]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ s₀))
    have hEs₀ : E s₀ z = G s₀ z := by
      calc E s₀ z = E s₀ (Gsum z) := by rw [hGsum_id]; rfl
        _ = ∑ s : S, E s₀ (G s z) := by rw [hGsum_apply, map_sum]
        _ = G s₀ z := by
            rw [Finset.sum_eq_single s₀]
            · change E s₀ (E s₀ (F s₀ z)) = E s₀ (F s₀ z); rw [(hE.1 s₀).apply_apply]
            · intro s _ hne; change E s₀ (E s (F s z)) = 0
              rw [hE.apply_apply_eq_zero_of_ne hne.symm]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ s₀))
    exact hEs₀.trans hFs₀.symm
/-- For every dimension `d : ℕ` and every threshold `α < 1`, there exists a finite set `B` of
orthonormal bases of `EuclideanSpace ℂ (Fin d)` such that for any finite outcome set `S` and any
PVM `E : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))`, there exist a basis
`v ∈ B` and a partition `τ : Fin d → S` of `[d]` satisfying `α < ‖E (τ j) (v j)‖` for every
`j : Fin d`. -/
theorem lem_compactness_Ud (d : ℕ) {α : ℝ} (hα : α < 1) :
    ∃ B : Finset (OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))), ∀ (S : Type*) [Fintype S]
        (E : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))), IsPVMFamily E →
        ∃ v ∈ B, ∃ τ : Fin d → S, ∀ j : Fin d, α < ‖E (τ j) (v j)‖ := by
  classical
  let ε : ℝ := 1 - α; have hε_pos : 0 < ε := sub_pos.mpr hα
  let K : Set (Fin d → EuclideanSpace ℂ (Fin d)) :=
    {u : Fin d → EuclideanSpace ℂ (Fin d) | Orthonormal ℂ u}
  have hK_sub : K ⊆ Set.univ.pi (fun _ : Fin d ↦
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1) := by
    intro u hu i _; rw [Metric.mem_sphere, dist_zero_right]; exact hu.1 i
  have hcomp_prod : IsCompact (Set.univ.pi (fun _ : Fin d ↦
      Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : EuclideanSpace ℂ (Fin d)) 1
  have htb : TotallyBounded K := hcomp_prod.totallyBounded.subset hK_sub
  obtain ⟨T, hTK, hT_fin, hT_cov⟩ := Metric.finite_approx_of_totallyBounded htb ε hε_pos
  let toBasis (u : {u : Fin d → EuclideanSpace ℂ (Fin d) // u ∈ T}) :
      OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) :=
    orthonormalBasisOfOrthonormal (hTK u.2)
  let _ : Fintype T := hT_fin.fintype
  let B : Finset (OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :=
    Finset.univ.image toBasis
  refine ⟨B, fun S _ E hE ↦ ?_⟩; obtain ⟨u_eig, τ, hu_eig⟩ := hE.exists_orthonormalBasis_eigen
  have hu_mem_K : (u_eig : Fin d → EuclideanSpace ℂ (Fin d)) ∈ K := u_eig.orthonormal
  rcases Set.mem_iUnion₂.mp (hT_cov hu_mem_K) with ⟨v_vec, hv_T, hdist_lt⟩
  let v_basis : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) := toBasis ⟨v_vec, hv_T⟩
  have hv_mem_B : v_basis ∈ B := Finset.mem_image.mpr ⟨⟨v_vec, hv_T⟩, Finset.mem_univ _, rfl⟩
  have hv_coe : (v_basis : Fin d → EuclideanSpace ℂ (Fin d)) = v_vec :=
    coe_orthonormalBasisOfOrthonormal (hTK hv_T)
  refine ⟨v_basis, hv_mem_B, τ, fun j ↦ ?_⟩
  have hdist_j : ‖u_eig j - v_basis j‖ < ε := by
    rw [congr_fun hv_coe j, ← dist_eq_norm]
    exact lt_of_le_of_lt (dist_le_pi_dist (u_eig : Fin d → EuclideanSpace ℂ (Fin d)) v_vec j)
      (Metric.mem_ball.mp hdist_lt)
  have hE_diff_le : ‖E (τ j) (u_eig j - v_basis j)‖ ≤ ‖u_eig j - v_basis j‖ :=
    (hE.1 (τ j)).norm_le _
  have htri : ‖E (τ j) (u_eig j)‖ ≤ ‖E (τ j) (v_basis j)‖ + ‖E (τ j) (u_eig j - v_basis j)‖ := by
    have hsplit : E (τ j) (u_eig j) = E (τ j) (v_basis j) + E (τ j) (u_eig j - v_basis j) := by
      rw [← map_add, add_sub_cancel]
    rw [hsplit]; exact norm_add_le _ _
  have hu_norm : ‖E (τ j) (u_eig j)‖ = 1 := by rw [hu_eig j, u_eig.orthonormal.1 j]
  dsimp [ε] at hdist_j; linarith
end Papers.arxiv_2503_23206
end
