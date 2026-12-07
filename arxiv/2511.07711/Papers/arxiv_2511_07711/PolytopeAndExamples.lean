module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Arenas-Uribe, Hasan A. Poonawala,
   Jesse B. Hoagg, "Geometric Conditions for Lossless Convexification in Linear Optimal Control
   with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous",
   arXiv:2511.07711 (v3), https://arxiv.org/abs/2511.07711v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07711.Defs

import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linter.Style

/-!
# Polytope Structure of $\tilde{\mathcal{U}}_e$ and Actuator Set Examples

Formalizes Fact 1 and Examples 1–2 of
`main.tex` (`arXiv:2511.07711v3`, Sections 2 and 4):

- **Polytope characterization (`fact:augmented_set_polytope`)**: for any finite nonempty input set
  $\mathcal{U}$ in a finite-dimensional real normed space and any polyhedral convex cost
  $\psi$, $\tilde{\mathcal{U}}_e$ is a compact convex polyhedron (`Convex.IsCompactPolyhedron`)
  and a convex polytope (`Convex.IsPolytope`) admitting a finite half-space representation and
  equalling the convex hull of its finitely many extreme points.
- **Example 1 (`ex:set_example_1`)**: for $\mathcal{U} = \{-u_{\max}, 0, u_{\max}\}^m$ and
  $\psi(u) = \|u\|_1$ ($u_{\max} > 0$), $\mathrm{conv}(\mathcal{U}) = [-u_{\max}, u_{\max}]^m$
  and Assumption (A1) holds for all $m \in \mathbb{N}$.
- **Example 2 (`ex:set_example_2`)**: for $\mathcal{U} = \{0\} \cup \{\pm u_{\max} e_i\}$ and
  $\psi(u) = \|u\|_1$ ($u_{\max} > 0$), $\mathrm{conv}(\mathcal{U}) = \{u : \|u\|_1 \le u_{\max}\}$
  and Assumption (A1) holds for all $m \in \mathbb{N}$.

## Main declarations

- `relaxedAugmentedSet_isConvexPolyhedron`, `relaxedAugmentedSet_isCompactPolyhedron`,
  `relaxedAugmentedSet_isPolytope`, `relaxedAugmentedSet_exists_halfspaces`,
  `relaxedAugmentedSet_eq_convexHull_extremePoints`.
- `boxInputSet`, `boxInputSet_nonempty`, `convexHull_boxInputSet`, `boxInputSet_minCost_le`,
  `boxInputSet_satisfies_A1`.
- `axisInputSet`, `axisInputSet_nonempty`, `convexHull_axisInputSet`, `axisInputSet_minCost_le`,
  `axisInputSet_satisfies_A1`.

## Source correspondence

`main.tex` (`arXiv:2511.07711v3`):
- Section 2: `boxInputSet`, `boxInputSet_satisfies_A1`.
- Section 2: `axisInputSet`, `axisInputSet_satisfies_A1`.
- Section 4: `relaxedAugmentedSet_isCompactPolyhedron`,
  `relaxedAugmentedSet_isPolytope`, `relaxedAugmentedSet_exists_halfspaces`.

## Formalization notes

- In `main.tex` (lines 339, 341), the proof of Fact 1
  writes $0 \le \mu \le \bar{u}$ for $\mu \in [\underline{u},
  \bar{u}]$; `relaxedAugmentedSet_isCompactPolyhedron` holds directly for $\underline{u} \le \mu
  \le \bar{u}$ without assuming $\underline{u} \ge 0$.
-/

public section

namespace Papers.arxiv_2511_07711

open Set Finset

private lemma l1Norm_smul_single {m : ℕ} (i : Fin m) (a : ℝ) :
    l1Norm (a • EuclideanSpace.single i (1 : ℝ)) = |a| := by
  rw [l1Norm_def, EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_single, abs_one, mul_one]

/-! ### 1. Polytope characterization of $\tilde{\mathcal{U}}_e$ (Fact 1) -/

section FactAugmentedPolytope

private def fstContinuousAffine (U : Type*) [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] :
    U × ℝ →ᴬ[ℝ] U where
  toFun := Prod.fst
  linear := LinearMap.fst ℝ U ℝ
  map_vadd' _ _ := rfl
  cont := continuous_fst

private def upperBoundContinuousAffine (U : Type*) [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] (c : ℝ) : U × ℝ →ᴬ[ℝ] ℝ where
  toFun p := p.2 - c
  linear := LinearMap.snd ℝ U ℝ
  map_vadd' p v := by simp only [vadd_eq_add, Prod.snd_add, LinearMap.snd_apply]; ring
  cont := continuous_snd.sub continuous_const

private def lowerBoundContinuousAffine (U : Type*) [AddCommGroup U] [Module ℝ U]
    [TopologicalSpace U] (c : ℝ) : U × ℝ →ᴬ[ℝ] ℝ where
  toFun p := c - p.2
  linear := -LinearMap.snd ℝ U ℝ
  map_vadd' p v := by
    simp only [vadd_eq_add, Prod.snd_add, LinearMap.neg_apply, LinearMap.snd_apply]; ring
  cont := continuous_const.sub continuous_snd

/-- $\tilde{\mathcal{U}}_e$ is a convex polyhedron (`TauCeti.IsConvexPolyhedron`) whenever
$\mathcal{U}$ is finite nonempty in a finite-dimensional real normed space and $\psi$ is polyhedral
convex. -/
theorem relaxedAugmentedSet_isConvexPolyhedron {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (Uset : Finset U) (hU : Uset.Nonempty) {ψ : U → ℝ}
    (hψ : IsPolyhedralConvexFun ψ) :
    TauCeti.IsConvexPolyhedron (relaxedAugmentedSet Uset hU ψ) := by
  have hconv_poly : Convex.IsPolytope (convexHull ℝ (Uset : Set U)) := ⟨Uset, rfl⟩
  have hconv_ne : (convexHull ℝ (Uset : Set U)).Nonempty :=
    (Finset.coe_nonempty.mpr hU).convexHull
  have hconv_hpoly : TauCeti.IsConvexPolyhedron (convexHull ℝ (Uset : Set U)) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨hconv_ne, hconv_poly⟩).isConvexPolyhedron
  have h1 : TauCeti.IsConvexPolyhedron
      ((convexHull ℝ (Uset : Set U)) ×ˢ (Set.univ : Set ℝ)) := by
    rw [show (convexHull ℝ (Uset : Set U)) ×ˢ (Set.univ : Set ℝ) =
        (fstContinuousAffine U) ⁻¹' convexHull ℝ (Uset : Set U) from by
      ext p; simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_preimage]; rfl]
    exact hconv_hpoly.preimage (fstContinuousAffine U)
  have h2 : TauCeti.IsConvexPolyhedron
      ((Set.univ : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ)) := by
    have heq : (Set.univ : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ) =
        {p : U × ℝ | ∀ i : Fin 2,
          (if i = 0 then lowerBoundContinuousAffine U (minCost Uset hU ψ)
           else upperBoundContinuousAffine U (maxCost Uset hU ψ)) p ≤ 0} := by
      ext ⟨u, μ⟩
      simp only [Set.mem_prod, Set.mem_univ, Set.mem_Icc, true_and, Set.mem_ofPred_eq,
        Fin.forall_fin_two, Fin.isValue, ↓reduceIte, one_ne_zero, lowerBoundContinuousAffine,
        upperBoundContinuousAffine, ContinuousAffineMap.coe_mk, AffineMap.coe_mk, sub_nonpos]
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall _
  have hprod : TauCeti.IsConvexPolyhedron
      (convexHull ℝ (Uset : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ)) := by
    rw [show convexHull ℝ (Uset : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ) =
        ((convexHull ℝ (Uset : Set U)) ×ˢ (Set.univ : Set ℝ)) ∩
          ((Set.univ : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ)) by
      ext ⟨u, μ⟩; simp]
    exact h1.inter h2
  rw [relaxedAugmentedSet_def]
  exact hprod.inter hψ

/-- **Fact 1 (`fact:augmented_set_polytope`, polyhedron form)**: $\tilde{\mathcal{U}}_e$ is a
compact convex polyhedron (`Convex.IsCompactPolyhedron`). -/
theorem relaxedAugmentedSet_isCompactPolyhedron {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [FiniteDimensional ℝ U] (Uset : Finset U) (hU : Uset.Nonempty) {ψ : U → ℝ}
    (hψ : IsPolyhedralConvexFun ψ) :
    Convex.IsCompactPolyhedron (relaxedAugmentedSet Uset hU ψ) := by
  have hpoly := relaxedAugmentedSet_isConvexPolyhedron Uset hU hψ
  have hbox_cpt : IsCompact
      (convexHull ℝ (Uset : Set U) ×ˢ Set.Icc (minCost Uset hU ψ) (maxCost Uset hU ψ)) :=
    (Uset.finite_toSet.isCompact_convexHull ℝ).prod isCompact_Icc
  have hcpt : IsCompact (relaxedAugmentedSet Uset hU ψ) :=
    hbox_cpt.of_isClosed_subset hpoly.isClosed fun p hp ↦ by
      rw [relaxedAugmentedSet_def] at hp; exact hp.1
  exact ⟨relaxedAugmentedSet_nonempty Uset hU ψ, hcpt, hpoly⟩

/-- **Fact 1 (`fact:augmented_set_polytope`, polytope form)**: $\tilde{\mathcal{U}}_e$ is a
convex polytope (`Convex.IsPolytope`), i.e. the convex hull of a finite set of points. -/
theorem relaxedAugmentedSet_isPolytope {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (Uset : Finset U) (hU : Uset.Nonempty) {ψ : U → ℝ}
    (hψ : IsPolyhedralConvexFun ψ) :
    Convex.IsPolytope (relaxedAugmentedSet Uset hU ψ) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (relaxedAugmentedSet_isCompactPolyhedron Uset hU hψ)).2

/-- Half-space representation of $\tilde{\mathcal{U}}_e$ (Ziegler Thm 1.1). -/
theorem relaxedAugmentedSet_exists_halfspaces {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (Uset : Finset U) (hU : Uset.Nonempty) {ψ : U → ℝ}
    (hψ : IsPolyhedralConvexFun ψ) :
    ∃ (r : ℕ) (l : Fin r → StrongDual ℝ (U × ℝ)) (c : Fin r → ℝ),
      relaxedAugmentedSet Uset hU ψ = ⋂ i, (l i).supportingHalfspace (c i) := by
  obtain ⟨_, _, r, l, c, h⟩ :=
    Convex.isCompactPolyhedron_iff_exists_halfspace.mp
      (relaxedAugmentedSet_isCompactPolyhedron Uset hU hψ)
  exact ⟨r, l, c, h⟩

/-- $\tilde{\mathcal{U}}_e$ has finitely many extreme points and equals their convex hull. -/
theorem relaxedAugmentedSet_eq_convexHull_extremePoints {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [FiniteDimensional ℝ U] (Uset : Finset U) (hU : Uset.Nonempty) {ψ : U → ℝ}
    (hψ : IsPolyhedralConvexFun ψ) :
    ((relaxedAugmentedSet Uset hU ψ).extremePoints ℝ).Finite ∧
      relaxedAugmentedSet Uset hU ψ =
        convexHull ℝ ((relaxedAugmentedSet Uset hU ψ).extremePoints ℝ) := by
  have hP := relaxedAugmentedSet_isPolytope Uset hU hψ
  exact ⟨hP.extremePoints_finite, hP.convexHull_extremePoints⟩

end FactAugmentedPolytope

/-! ### 2. Example 1: Box discrete input set $\{-u_{\max}, 0, u_{\max}\}^m$ -/

section ExampleOne

/-- Discrete input set $\mathcal{U} = \{-u_{\max}, 0, u_{\max}\}^m$ in
`EuclideanSpace ℝ (Fin m)` from Example 1. -/
@[expose, nolint defsWithUnderscore]
noncomputable def boxInputSet (m : ℕ) (uMax : ℝ) : Finset (EuclideanSpace ℝ (Fin m)) :=
  by
    classical
    exact (Fintype.piFinset fun _ : Fin m ↦ ({-uMax, 0, uMax} : Finset ℝ)).image
      (WithLp.toLp 2)

/-- Definitional unfolding of `boxInputSet`. -/
theorem boxInputSet_def (m : ℕ) (uMax : ℝ) :
    boxInputSet m uMax =
      by
        classical
        exact (Fintype.piFinset fun _ : Fin m ↦ ({-uMax, 0, uMax} : Finset ℝ)).image
          (WithLp.toLp 2) := rfl

/-- Membership characterization for `boxInputSet`. -/
@[simp, grind =]
lemma mem_boxInputSet_iff {m : ℕ} {uMax : ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ boxInputSet m uMax ↔ ∀ i : Fin m, u i = -uMax ∨ u i = 0 ∨ u i = uMax := by
  classical
  simp only [boxInputSet_def, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact hf i
  · intro h
    refine ⟨u.ofLp, fun i ↦ h i, rfl⟩

/-- `0 ∈ boxInputSet m uMax`, so `boxInputSet m uMax` is always nonempty. -/
lemma zero_mem_boxInputSet (m : ℕ) (uMax : ℝ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ boxInputSet m uMax :=
  mem_boxInputSet_iff.mpr fun _ ↦ Or.inr (Or.inl rfl)

/-- Nonemptiness of `boxInputSet m uMax`. -/
lemma boxInputSet_nonempty (m : ℕ) (uMax : ℝ) : (boxInputSet m uMax).Nonempty :=
  ⟨0, zero_mem_boxInputSet m uMax⟩

/-- Convex hull characterization $\mathrm{conv}(\{-u_{\max}, 0, u_{\max}\}^m) =
[-u_{\max}, u_{\max}]^m$ for $u_{\max} \ge 0$. -/
theorem convexHull_boxInputSet {m : ℕ} {uMax : ℝ} (huMax : 0 ≤ uMax) :
    convexHull ℝ (boxInputSet m uMax : Set (EuclideanSpace ℝ (Fin m))) =
      {u | ∀ i : Fin m, u i ∈ Set.Icc (-uMax) uMax} := by
  let S₀ : Set ℝ := {-uMax, 0, uMax}
  have hS₀_hull : convexHull ℝ S₀ = Set.Icc (-uMax) uMax := by
    refine Subset.antisymm (convexHull_min ?_ (convex_Icc (-uMax) uMax)) ?_
    · rintro x (rfl | rfl | rfl) <;> simp [huMax]
    · have hseg : segment ℝ (-uMax) uMax ⊆ convexHull ℝ S₀ := by
        rw [← convexHull_pair]
        refine convexHull_mono ?_
        rintro x (rfl | rfl) <;> simp [S₀]
      rwa [segment_eq_Icc (by linarith)] at hseg
  have hpi : convexHull ℝ (Set.univ.pi (fun _ : Fin m ↦ S₀)) =
      Set.univ.pi (fun _ : Fin m ↦ Set.Icc (-uMax) uMax) := by
    rw [convexHull_pi]
    simp only [hS₀_hull]
  let e : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
  have himg : (e.toLinearMap : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) ''
      (Set.univ.pi (fun _ : Fin m ↦ S₀)) =
      (boxInputSet m uMax : Set (EuclideanSpace ℝ (Fin m))) := by
    ext u
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, Finset.mem_coe,
      mem_boxInputSet_iff, S₀, Set.mem_insert_iff, Set.mem_singleton_iff,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨f, hf, rfl⟩ i
      exact hf i
    · intro h
      exact ⟨u.ofLp, h, rfl⟩
  rw [← himg, ← e.toLinearMap.image_convexHull, hpi]
  ext u
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_ofPred_eq,
    LinearEquiv.coe_coe]
  exact ⟨fun ⟨f, hf, heq⟩ i ↦ heq ▸ hf i, fun h ↦ ⟨u.ofLp, h, rfl⟩⟩

/-- Minimum $\ell^1$ cost on `boxInputSet m uMax` equals `0`. -/
lemma minCost_boxInputSet (m : ℕ) (uMax : ℝ) :
    minCost (boxInputSet m uMax) (boxInputSet_nonempty m uMax) l1Norm = 0 := by
  refine le_antisymm ?_ ?_
  · have hle := minCost_le (ψ := l1Norm) (boxInputSet_nonempty m uMax) (zero_mem_boxInputSet m uMax)
    rwa [l1Norm_def, EuclideanSpace.l1Norm_zero] at hle
  · rw [minCost_def, Finset.le_inf'_iff]
    intro u _
    exact EuclideanSpace.l1Norm_nonneg u

/-- Lower bound $\underline{u} \le \|u\|_1$ for `boxInputSet m uMax`. -/
lemma boxInputSet_minCost_le (m : ℕ) (uMax : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    minCost (boxInputSet m uMax) (boxInputSet_nonempty m uMax) l1Norm ≤ l1Norm u := by
  rw [minCost_boxInputSet]
  exact EuclideanSpace.l1Norm_nonneg u

/-- Maximum $\ell^1$ cost on `boxInputSet m uMax` equals `m * uMax` when `0 ≤ uMax`. -/
lemma maxCost_boxInputSet (m : ℕ) {uMax : ℝ} (huMax : 0 ≤ uMax) :
    maxCost (boxInputSet m uMax) (boxInputSet_nonempty m uMax) l1Norm = (m : ℝ) * uMax := by
  let uTop : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ : Fin m ↦ uMax)
  have huTop_mem : uTop ∈ boxInputSet m uMax := mem_boxInputSet_iff.mpr fun _ ↦ Or.inr (Or.inr rfl)
  have huTop_val : l1Norm uTop = (m : ℝ) * uMax := by
    simp [EuclideanSpace.l1Norm_def, uTop, abs_of_nonneg huMax]
  refine le_antisymm ?_ ?_
  · rw [maxCost_def, Finset.sup'_le_iff]
    intro u hu
    rw [l1Norm_def, EuclideanSpace.l1Norm_def]
    calc
      ∑ i : Fin m, |u i| ≤ ∑ _i : Fin m, uMax := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases mem_boxInputSet_iff.mp hu i with h | h | h
        · simp [h, abs_of_nonneg huMax]
        · simp [h, huMax]
        · simp [h, abs_of_nonneg huMax]
      _ = (m : ℝ) * uMax := by simp
  · have hle := le_maxCost (ψ := l1Norm) (boxInputSet_nonempty m uMax) huTop_mem
    rwa [huTop_val] at hle

/-- **Example 1 (`ex:set_example_1`)**: for every dimension $m \in \mathbb{N}$ and $u_{\max} > 0$,
the box discrete input set $\mathcal{U} = \{-u_{\max}, 0, u_{\max}\}^m$ with $\psi(u) = \|u\|_1$
satisfies Assumption (A1). -/
theorem boxInputSet_satisfies_A1 (m : ℕ) {uMax : ℝ} (huMax : 0 < uMax) :
    AssumptionA1 (boxInputSet m uMax) (boxInputSet_nonempty m uMax) l1Norm := by
  classical
  have hU := boxInputSet_nonempty m uMax
  have hmin : minCost (boxInputSet m uMax) hU l1Norm = 0 := minCost_boxInputSet m uMax
  have hmax : maxCost (boxInputSet m uMax) hU l1Norm = (m : ℝ) * uMax :=
    maxCost_boxInputSet m huMax.le
  have hbox : convexHull ℝ (boxInputSet m uMax : Set (EuclideanSpace ℝ (Fin m))) =
      {u | ∀ i : Fin m, u i ∈ Set.Icc (-uMax) uMax} :=
    convexHull_boxInputSet huMax.le
  have hnorm_le_top (v : EuclideanSpace ℝ (Fin m))
      (hv : ∀ j, v j ∈ Set.Icc (-uMax) uMax) : l1Norm v ≤ (m : ℝ) * uMax := by
    rw [l1Norm_def, EuclideanSpace.l1Norm_def]
    calc
      ∑ j : Fin m, |v j| ≤ ∑ _j : Fin m, uMax :=
        Finset.sum_le_sum fun j _ ↦ abs_le.mpr (hv j)
      _ = (m : ℝ) * uMax := by simp
  rw [assumptionA1_iff]
  ext ⟨u, μ⟩
  constructor
  · intro hextr
    obtain ⟨hmem, hex⟩ := mem_extremePoints.mp hextr
    rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax] at hmem
    rcases hmem with ⟨hu_box, _, hμ_top, hμ_ge⟩
    have hμ_eq : μ = l1Norm u := by
      by_contra hne
      have hgt : l1Norm u < μ := lt_of_le_of_ne hμ_ge (Ne.symm hne)
      by_cases hlt_top : μ < (m : ℝ) * uMax
      · let ε : ℝ := min (μ - l1Norm u) ((m : ℝ) * uMax - μ) / 2
        have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hgt) (sub_pos.mpr hlt_top)) two_pos
        have hε1 : ε ≤ μ - l1Norm u := by
          dsimp only [ε]; linarith [min_le_left (μ - l1Norm u) ((m : ℝ) * uMax - μ)]
        have hε2 : ε ≤ (m : ℝ) * uMax - μ := by
          dsimp only [ε]; linarith [min_le_right (μ - l1Norm u) ((m : ℝ) * uMax - μ)]
        have hp1 : (u, μ - ε) ∈ relaxedAugmentedSet (boxInputSet m uMax) hU l1Norm := by
          rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax]
          exact ⟨hu_box, by linarith [EuclideanSpace.l1Norm_nonneg u], by linarith, by linarith⟩
        have hp2 : (u, μ + ε) ∈ relaxedAugmentedSet (boxInputSet m uMax) hU l1Norm := by
          rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax]
          exact ⟨hu_box, by linarith, by linarith, by linarith⟩
        have hseg : (u, μ) ∈ openSegment ℝ (u, μ - ε) (u, μ + ε) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          ext i
          · simp [PiLp.add_apply, PiLp.smul_apply]; ring
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
        have hpair := hex (u, μ - ε) hp1 (u, μ + ε) hp2 hseg
        have hsnd : μ - ε = μ := congrArg Prod.snd hpair.1
        linarith
      · have hμ_eq_top : μ = (m : ℝ) * uMax := le_antisymm hμ_top (not_lt.mp hlt_top)
        have hlt_sum : ∑ i : Fin m, |u i| < ∑ _i : Fin m, uMax := by
          simpa [EuclideanSpace.l1Norm_def, hμ_eq_top] using hgt
        have hex_i : ∃ i₀ : Fin m, |u i₀| < uMax := by
          by_contra hall
          push Not at hall
          exact absurd (Finset.sum_le_sum fun i _ ↦ hall i) hlt_sum.not_ge
        obtain ⟨i₀, hi₀⟩ := hex_i
        let ε : ℝ := (uMax - |u i₀|) / 2
        have hε : 0 < ε := div_pos (sub_pos.mpr hi₀) two_pos
        let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
        have hbox_pm (s : ℝ) (hs : |s| ≤ ε) :
            ∀ i : Fin m, (u + s • e₀) i ∈ Set.Icc (-uMax) uMax := fun i ↦ by
          by_cases hi : i = i₀
          · subst hi
            have hsingle : (u + s • e₀) i = u i + s := by simp [e₀]
            rw [hsingle, Set.mem_Icc]
            exact abs_le.mp (calc
              |u i + s| ≤ |u i| + |s| := abs_add_le _ _
              _ ≤ |u i| + ε := add_le_add_right hs _
              _ ≤ uMax := by dsimp [ε]; linarith)
          · have hsingle : (u + s • e₀) i = u i := by simp [e₀, hi]
            rw [hsingle]; exact hu_box i
        have hp1 : (u + (-ε) • e₀, μ) ∈ relaxedAugmentedSet (boxInputSet m uMax) hU l1Norm := by
          rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax]
          have h1 := hbox_pm (-ε) (by simp [abs_of_pos hε])
          exact ⟨h1, by positivity, hμ_top, hμ_eq_top ▸ hnorm_le_top _ h1⟩
        have hp2 : (u + ε • e₀, μ) ∈ relaxedAugmentedSet (boxInputSet m uMax) hU l1Norm := by
          rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax]
          have h2 := hbox_pm ε (by simp [abs_of_pos hε])
          exact ⟨h2, by positivity, hμ_top, hμ_eq_top ▸ hnorm_le_top _ h2⟩
        have hseg : (u, μ) ∈ openSegment ℝ (u + (-ε) • e₀, μ) (u + ε • e₀, μ) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          ext i
          · simp only [Prod.smul_fst, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
        have hpair := hex _ hp1 _ hp2 hseg
        have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ p.1 i₀) hpair.2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply,
          ↓reduceIte, mul_one] at hcoord
        linarith
    have hu_disc : u ∈ boxInputSet m uMax := by
      rw [mem_boxInputSet_iff]
      intro i
      by_contra hnot
      have hsub := hu_box i
      rw [Set.mem_Icc] at hsub
      have hne1 : u i ≠ -uMax := fun h ↦ hnot (Or.inl h)
      have hne2 : u i ≠ 0 := fun h ↦ hnot (Or.inr (Or.inl h))
      have hne3 : u i ≠ uMax := fun h ↦ hnot (Or.inr (Or.inr h))
      have ha1 : 0 < |u i| := abs_pos.mpr hne2
      have ha2 : |u i| < uMax := lt_of_le_of_ne (abs_le.mpr hsub) fun heq ↦ by
        rcases abs_eq huMax.le |>.mp heq with h | h
        · exact hne3 h
        · exact hne1 h
      have ha3 : 0 < uMax - |u i| := sub_pos.mpr ha2
      let ε : ℝ := min (|u i|) (uMax - |u i|) / 2
      have hε_pos : 0 < ε := div_pos (lt_min ha1 ha3) two_pos
      have hε_le_abs : ε ≤ |u i| :=
        (half_le_self (le_min ha1.le ha3.le)).trans (min_le_left _ _)
      have hε_le_rem : ε ≤ uMax - |u i| :=
        (half_le_self (le_min ha1.le ha3.le)).trans (min_le_right _ _)
      let eᵢ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i 1
      have hbox_pm (s : ℝ) (hs : |s| ≤ ε) :
          ∀ j : Fin m, (u + s • eᵢ) j ∈ Set.Icc (-uMax) uMax := fun j ↦ by
        by_cases hj : j = i
        · subst hj
          have hsingle : (u + s • eᵢ) j = u j + s := by simp [eᵢ]
          rw [hsingle, Set.mem_Icc]
          exact abs_le.mp (calc
            |u j + s| ≤ |u j| + |s| := abs_add_le _ _
            _ ≤ |u j| + ε := add_le_add_right hs _
            _ ≤ uMax := by linarith)
        · have hsingle : (u + s • eᵢ) j = u j := by simp [eᵢ, hj]
          rw [hsingle]; exact hu_box j
      have hnorm_sum (s : ℝ) : l1Norm (u + s • eᵢ) = l1Norm u - |u i| + |u i + s| := by
        simp only [EuclideanSpace.l1Norm_def]
        have hsplit (f : Fin m → ℝ) :
            ∑ j : Fin m, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
          (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
        rw [hsplit (fun j ↦ |(u + s • eᵢ) j|), hsplit (fun j ↦ |u j|)]
        have hrest : ∑ j ∈ Finset.univ.erase i, |(u + s • eᵢ) j| =
            ∑ j ∈ Finset.univ.erase i, |u j| := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [eᵢ, hne]
        have heq_i : (u + s • eᵢ) i = u i + s := by simp [eᵢ]
        rw [hrest, heq_i]
        ring
      have hnorm_avg :
          (1 / 2 : ℝ) * l1Norm (u + (-ε) • eᵢ) + (1 / 2 : ℝ) * l1Norm (u + ε • eᵢ) = l1Norm u := by
        rw [hnorm_sum (-ε), hnorm_sum ε]
        rcases lt_trichotomy (u i) 0 with hneg | hz | hpos
        · have h1 : u i + -ε < 0 := by linarith
          have h2 : u i + ε ≤ 0 := by
            have := abs_of_neg hneg
            linarith
          rw [abs_of_neg hneg, abs_of_neg h1, abs_of_nonpos h2]
          ring
        · exact absurd hz hne2
        · have h1 : 0 ≤ u i + -ε := by
            have := abs_of_pos hpos
            linarith
          have h2 : 0 < u i + ε := by linarith
          rw [abs_of_pos hpos, abs_of_nonneg h1, abs_of_pos h2]
          ring
      have hp1 : (u + (-ε) • eᵢ, l1Norm (u + (-ε) • eᵢ)) ∈
          relaxedAugmentedSet (boxInputSet m uMax) hU l1Norm := by
        rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax]
        have hbox1 := hbox_pm (-ε) (by simp [abs_of_pos hε_pos])
        exact ⟨hbox1, EuclideanSpace.l1Norm_nonneg (u + (-ε) • eᵢ), hnorm_le_top _ hbox1, le_rfl⟩
      have hp2 : (u + ε • eᵢ, l1Norm (u + ε • eᵢ)) ∈
          relaxedAugmentedSet (boxInputSet m uMax) hU l1Norm := by
        rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax]
        have hbox2 := hbox_pm ε (by simp [abs_of_pos hε_pos])
        exact ⟨hbox2, EuclideanSpace.l1Norm_nonneg (u + ε • eᵢ), hnorm_le_top _ hbox2, le_rfl⟩
      have hseg : (u, μ) ∈ openSegment ℝ (u + (-ε) • eᵢ, l1Norm (u + (-ε) • eᵢ))
          (u + ε • eᵢ, l1Norm (u + ε • eᵢ)) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        ext j
        · simp only [Prod.smul_fst, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
          linarith [hnorm_avg, hμ_eq]
      have hpair := hex _ hp1 _ hp2 hseg
      have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ p.1 i) hpair.2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eᵢ, PiLp.single_apply,
        ↓reduceIte, mul_one] at hcoord
      linarith
    exact ⟨u, Finset.mem_coe.mpr hu_disc, Prod.ext rfl hμ_eq.symm⟩
  · rintro ⟨v, hv, heq⟩
    obtain ⟨hv_eq, hμ_eq⟩ : v = u ∧ l1Norm v = μ := by simpa [Prod.ext_iff] using heq
    subst hv_eq; subst hμ_eq
    rw [Finset.mem_coe, mem_boxInputSet_iff] at hv
    refine mem_extremePoints.mpr
      ⟨graph_mem_relaxedAugmentedSet hU l1Norm (mem_boxInputSet_iff.mpr hv), ?_⟩
    rintro ⟨u₁, μ₁⟩ h1 ⟨u₂, μ₂⟩ h2 ⟨a, b, ha, hb, hab, hmix⟩
    rw [mem_relaxedAugmentedSet_iff, hbox, hmin, hmax] at h1 h2
    have hmix_u : a • u₁ + b • u₂ = v := congrArg Prod.fst hmix
    have hmix_μ : a * μ₁ + b * μ₂ = l1Norm v := congrArg Prod.snd hmix
    have hcoord_eq (i : Fin m) (hi : v i ≠ 0) : u₁ i = v i ∧ u₂ i = v i := by
      have hi1 := h1.1 i
      have hi2 := h2.1 i
      have hci : a * u₁ i + b * u₂ i = v i := by
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
          congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hmix_u
      rcases hv i with hneg | hz | hpos
      · have hle1 : -uMax ≤ u₁ i := hi1.1
        have hle2 : -uMax ≤ u₂ i := hi2.1
        have h1eq : u₁ i = -uMax := by nlinarith
        have h2eq : u₂ i = -uMax := by nlinarith
        exact ⟨h1eq.trans hneg.symm, h2eq.trans hneg.symm⟩
      · exact absurd hz hi
      · have hle1 : u₁ i ≤ uMax := hi1.2
        have hle2 : u₂ i ≤ uMax := hi2.2
        have h1eq : u₁ i = uMax := by nlinarith
        have h2eq : u₂ i = uMax := by nlinarith
        exact ⟨h1eq.trans hpos.symm, h2eq.trans hpos.symm⟩
    have hnorm_ge (w : EuclideanSpace ℝ (Fin m)) (hw : ∀ i, v i ≠ 0 → w i = v i) :
        l1Norm v ≤ l1Norm w := by
      simp only [EuclideanSpace.l1Norm_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : v i = 0
      · simp [hi, abs_nonneg]
      · simp [hw i hi]
    have hle1 : l1Norm v ≤ l1Norm u₁ := hnorm_ge u₁ fun i hi ↦ (hcoord_eq i hi).1
    have hle2 : l1Norm v ≤ l1Norm u₂ := hnorm_ge u₂ fun i hi ↦ (hcoord_eq i hi).2
    have hμ₁_eq : μ₁ = l1Norm v := by nlinarith [h1.2.2.2]
    have hμ₂_eq : μ₂ = l1Norm v := by nlinarith [h2.2.2.2]
    have hnorm1_eq : l1Norm u₁ = l1Norm v := le_antisymm (hμ₁_eq ▸ h1.2.2.2) hle1
    have hnorm2_eq : l1Norm u₂ = l1Norm v := le_antisymm (hμ₂_eq ▸ h2.2.2.2) hle2
    have hzero_eq (w : EuclideanSpace ℝ (Fin m)) (hw_nz : ∀ i, v i ≠ 0 → w i = v i)
        (hw_norm : l1Norm w = l1Norm v) : w = v := by
      ext i
      by_cases hi : v i = 0
      · simp only [EuclideanSpace.l1Norm_def] at hw_norm
        have hdiff : ∑ j : Fin m, (|w j| - |v j|) = 0 := by
          rw [Finset.sum_sub_distrib]; linarith
        have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ |w j| - |v j| := fun j _ ↦ by
          by_cases hj : v j = 0
          · simp [hj, abs_nonneg]
          · simp [hw_nz j hj]
        have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff i (Finset.mem_univ i)
        simp only [hi, abs_zero, sub_zero, abs_eq_zero] at hi0
        exact hi0.trans hi.symm
      · exact hw_nz i hi
    have hu1_eq : u₁ = v := hzero_eq u₁ (fun i hi ↦ (hcoord_eq i hi).1) hnorm1_eq
    have hu2_eq : u₂ = v := hzero_eq u₂ (fun i hi ↦ (hcoord_eq i hi).2) hnorm2_eq
    exact ⟨Prod.ext hu1_eq hμ₁_eq, Prod.ext hu2_eq hμ₂_eq⟩

end ExampleOne

/-! ### 3. Example 2: Axis-aligned discrete input set $\{0\} \cup \{\pm u_{\max} e_i\}$ -/

section ExampleTwo

/-- Discrete input set $\mathcal{U} = \{0\} \cup \{\pm u_{\max} e_i : i = 1, \dots, m\}$ in
`EuclideanSpace ℝ (Fin m)` from Example 2. -/
@[expose, nolint defsWithUnderscore]
noncomputable def axisInputSet (m : ℕ) (uMax : ℝ) : Finset (EuclideanSpace ℝ (Fin m)) :=
  by
    classical
    exact insert 0 ((Finset.univ : Finset (Fin m)).biUnion fun i ↦
      {uMax • EuclideanSpace.single i 1, (-uMax) • EuclideanSpace.single i 1})

/-- Definitional unfolding of `axisInputSet`. -/
theorem axisInputSet_def (m : ℕ) (uMax : ℝ) :
    axisInputSet m uMax =
      by
        classical
        exact insert 0 ((Finset.univ : Finset (Fin m)).biUnion fun i ↦
          {uMax • EuclideanSpace.single i 1, (-uMax) • EuclideanSpace.single i 1}) := rfl

/-- Membership characterization for `axisInputSet`. -/
@[simp, grind =]
lemma mem_axisInputSet_iff {m : ℕ} {uMax : ℝ} {u : EuclideanSpace ℝ (Fin m)} :
    u ∈ axisInputSet m uMax ↔
      u = 0 ∨ ∃ i : Fin m,
        u = uMax • EuclideanSpace.single i 1 ∨ u = (-uMax) • EuclideanSpace.single i 1 := by
  classical
  simp [axisInputSet_def]

/-- `0 ∈ axisInputSet m uMax`. -/
lemma zero_mem_axisInputSet (m : ℕ) (uMax : ℝ) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈ axisInputSet m uMax :=
  mem_axisInputSet_iff.mpr (Or.inl rfl)

/-- Nonemptiness of `axisInputSet m uMax`. -/
lemma axisInputSet_nonempty (m : ℕ) (uMax : ℝ) : (axisInputSet m uMax).Nonempty :=
  ⟨0, zero_mem_axisInputSet m uMax⟩

/-- Convex hull characterization $\mathrm{conv}(\{0\} \cup \{\pm u_{\max} e_i\}) =
\{u : \|u\|_1 \le u_{\max}\}$ for $u_{\max} > 0$. -/
theorem convexHull_axisInputSet {m : ℕ} {uMax : ℝ} (huMax : 0 < uMax) :
    convexHull ℝ (axisInputSet m uMax : Set (EuclideanSpace ℝ (Fin m))) =
      {u | l1Norm u ≤ uMax} := by
  have hconv_sub : Convex ℝ {u : EuclideanSpace ℝ (Fin m) | l1Norm u ≤ uMax} := by
    have hle := l1Norm_convexOn (m := m).convex_le uMax
    rwa [show {x : EuclideanSpace ℝ (Fin m) | x ∈ Set.univ ∧ l1Norm x ≤ uMax} =
        {u : EuclideanSpace ℝ (Fin m) | l1Norm u ≤ uMax} by ext u; simp] at hle
  refine Subset.antisymm (convexHull_min ?_ hconv_sub) ?_
  · intro u hu
    rw [Finset.mem_coe, mem_axisInputSet_iff] at hu
    rcases hu with rfl | ⟨i, rfl | rfl⟩
    · simp [EuclideanSpace.l1Norm_zero, huMax.le]
    · rw [Set.mem_ofPred_eq, l1Norm_smul_single, abs_of_pos huMax]
    · rw [Set.mem_ofPred_eq, l1Norm_smul_single, abs_neg, abs_of_pos huMax]
  · intro u hu
    rw [Set.mem_ofPred_eq] at hu
    let w₀ : ℝ := 1 - l1Norm u / uMax
    let w : Fin m → ℝ := fun i ↦ |u i| / uMax
    let v : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦
      (if 0 ≤ u i then uMax else -uMax) • EuclideanSpace.single i 1
    let wOpt : Option (Fin m) → ℝ := fun o ↦ match o with | none => w₀ | some i => w i
    let vOpt : Option (Fin m) → EuclideanSpace ℝ (Fin m) := fun o ↦ match o with
      | none => 0
      | some i => v i
    have hwOpt : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))), 0 ≤ wOpt o := by
      rintro (_ | i) _
      · exact sub_nonneg.mpr ((div_le_one huMax).mpr hu)
      · exact div_nonneg (abs_nonneg _) huMax.le
    have hsum_wOpt : ∑ o : Option (Fin m), wOpt o = 1 := by
      rw [Fintype.sum_option]
      have hs : ∑ i : Fin m, w i = l1Norm u / uMax := by
        simp only [w, ← Finset.sum_div, EuclideanSpace.l1Norm_def]
      dsimp only [wOpt, w₀]
      linarith
    have hvOpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin m))),
        vOpt o ∈ convexHull ℝ (axisInputSet m uMax : Set (EuclideanSpace ℝ (Fin m))) := by
      rintro (_ | i) _
      · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (zero_mem_axisInputSet m uMax))
      · refine subset_convexHull ℝ _
          (Finset.mem_coe.mpr (mem_axisInputSet_iff.mpr (Or.inr ⟨i, ?_⟩)))
        by_cases hi : 0 ≤ u i
        · simp [vOpt, v, hi]
        · simp [vOpt, v, hi]
    have hu_eq : ∑ o : Option (Fin m), wOpt o • vOpt o = u := by
      rw [Fintype.sum_option]
      ext j
      simp only [wOpt, vOpt, smul_zero, zero_add, WithLp.ofLp_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp only [PiLp.smul_apply, smul_eq_mul, v, PiLp.single_apply, ↓reduceIte, mul_one]
        by_cases hj : 0 ≤ u j
        · simp only [hj, ↓reduceIte, w, abs_of_nonneg hj]
          field_simp [huMax.ne']
        · simp only [hj, ↓reduceIte, w, abs_of_neg (lt_of_not_ge hj)]
          field_simp [huMax.ne']
      · intro i _ hij
        dsimp only [v]; split_ifs <;> simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [← hu_eq]
    exact (convex_convexHull ℝ _).sum_mem hwOpt hsum_wOpt hvOpt_mem

/-- Minimum $\ell^1$ cost on `axisInputSet m uMax` equals `0`. -/
lemma minCost_axisInputSet (m : ℕ) (uMax : ℝ) :
    minCost (axisInputSet m uMax) (axisInputSet_nonempty m uMax) l1Norm = 0 := by
  refine le_antisymm ?_ ?_
  · have hle := minCost_le (ψ := l1Norm)
      (axisInputSet_nonempty m uMax) (zero_mem_axisInputSet m uMax)
    rwa [l1Norm_def, EuclideanSpace.l1Norm_zero] at hle
  · rw [minCost_def, Finset.le_inf'_iff]
    intro u _
    exact EuclideanSpace.l1Norm_nonneg u

/-- Lower bound $\underline{u} \le \|u\|_1$ for `axisInputSet m uMax`. -/
lemma axisInputSet_minCost_le (m : ℕ) (uMax : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    minCost (axisInputSet m uMax) (axisInputSet_nonempty m uMax) l1Norm ≤ l1Norm u := by
  rw [minCost_axisInputSet]
  exact EuclideanSpace.l1Norm_nonneg u

/-- Maximum $\ell^1$ cost on `axisInputSet m uMax` equals `if m = 0 then 0 else uMax` when
`0 ≤ uMax`. -/
lemma maxCost_axisInputSet (m : ℕ) {uMax : ℝ} (huMax : 0 ≤ uMax) :
    maxCost (axisInputSet m uMax) (axisInputSet_nonempty m uMax) l1Norm =
      if m = 0 then 0 else uMax := by
  by_cases hm : m = 0
  · subst hm
    have hzero : ∀ u ∈ axisInputSet 0 uMax, l1Norm u = 0 := fun u _ ↦ by
      simp [EuclideanSpace.l1Norm_def]
    simp only [↓reduceIte, maxCost_def]
    refine le_antisymm (Finset.sup'_le _ _ fun u hu ↦ (hzero u hu).le) ?_
    have hle := Finset.le_sup' l1Norm (zero_mem_axisInputSet 0 uMax)
    rwa [l1Norm_def, EuclideanSpace.l1Norm_zero] at hle
  · simp only [hm, ↓reduceIte]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let i₀ : Fin m := ⟨0, hm_pos⟩
    let u₀ : EuclideanSpace ℝ (Fin m) := uMax • EuclideanSpace.single i₀ 1
    have hu₀_mem : u₀ ∈ axisInputSet m uMax :=
      mem_axisInputSet_iff.mpr (Or.inr ⟨i₀, Or.inl rfl⟩)
    have hu₀_val : l1Norm u₀ = uMax := by
      rw [l1Norm_smul_single, abs_of_nonneg huMax]
    refine le_antisymm ?_ ?_
    · rw [maxCost_def, Finset.sup'_le_iff]
      intro u hu
      rcases mem_axisInputSet_iff.mp hu with rfl | ⟨i, rfl | rfl⟩
      · simpa [EuclideanSpace.l1Norm_zero] using huMax
      · rw [l1Norm_smul_single, abs_of_nonneg huMax]
      · rw [l1Norm_smul_single, abs_neg, abs_of_nonneg huMax]
    · have hle := le_maxCost (ψ := l1Norm) (axisInputSet_nonempty m uMax) hu₀_mem
      rwa [hu₀_val] at hle

/-- **Example 2 (`ex:set_example_2`)**: for every dimension $m \in \mathbb{N}$ and $u_{\max} > 0$,
the axis-aligned discrete input set $\mathcal{U} = \{0\} \cup \{\pm u_{\max} e_i\}$ with
$\psi(u) = \|u\|_1$ satisfies Assumption (A1). -/
theorem axisInputSet_satisfies_A1 (m : ℕ) {uMax : ℝ} (huMax : 0 < uMax) :
    AssumptionA1 (axisInputSet m uMax) (axisInputSet_nonempty m uMax) l1Norm := by
  classical
  have hU := axisInputSet_nonempty m uMax
  have hmin : minCost (axisInputSet m uMax) hU l1Norm = 0 := minCost_axisInputSet m uMax
  have hmax : maxCost (axisInputSet m uMax) hU l1Norm = if m = 0 then 0 else uMax :=
    maxCost_axisInputSet m huMax.le
  have hball : convexHull ℝ (axisInputSet m uMax : Set (EuclideanSpace ℝ (Fin m))) =
      {u | l1Norm u ≤ uMax} :=
    convexHull_axisInputSet huMax
  rw [assumptionA1_iff]
  by_cases hm : m = 0
  · subst hm
    have hset : relaxedAugmentedSet (axisInputSet 0 uMax) hU l1Norm = {(0, 0)} := by
      ext ⟨u, μ⟩
      simp only [mem_relaxedAugmentedSet_iff, hball, hmin, hmax, ↓reduceIte,
        Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff]
      have hu0 : u = 0 := Subsingleton.elim u 0
      subst hu0
      simp only [EuclideanSpace.l1Norm_zero, true_and]
      exact ⟨fun ⟨_, h1, h2, _⟩ ↦ le_antisymm h2 h1, fun h ↦ by simp [h, huMax.le]⟩
    have himg : (fun u ↦ (u, l1Norm u)) '' (axisInputSet 0 uMax : Set (EuclideanSpace ℝ (Fin 0))) =
        {(0, 0)} := by
      ext ⟨u, μ⟩
      have hu0 : u = 0 := Subsingleton.elim u 0
      subst hu0
      simp [EuclideanSpace.l1Norm_zero, eq_comm]
    rw [hset, extremePoints_singleton, himg]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have hmax' : maxCost (axisInputSet m uMax) hU l1Norm = uMax := by simp [hmax, hm]
    let i₀ : Fin m := ⟨0, hm_pos⟩
    let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single i₀ 1
    ext ⟨u, μ⟩
    constructor
    · intro hextr
      obtain ⟨hmem, hex⟩ := mem_extremePoints.mp hextr
      rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax'] at hmem
      rcases hmem with ⟨hu_ball, hμ_nn, hμ_top, hμ_ge⟩
      have hμ_eq : μ = l1Norm u := by
        by_contra hne
        have hgt : l1Norm u < μ := lt_of_le_of_ne hμ_ge (Ne.symm hne)
        by_cases hlt_top : μ < uMax
        · let ε : ℝ := min (μ - l1Norm u) (uMax - μ) / 2
          have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hgt) (sub_pos.mpr hlt_top)) two_pos
          have hε1 : ε ≤ μ - l1Norm u := by
            dsimp only [ε]; linarith [min_le_left (μ - l1Norm u) (uMax - μ)]
          have hε2 : ε ≤ uMax - μ := by
            dsimp only [ε]; linarith [min_le_right (μ - l1Norm u) (uMax - μ)]
          have hp1 : (u, μ - ε) ∈ relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
            rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax']
            exact ⟨hu_ball, by linarith [EuclideanSpace.l1Norm_nonneg u], by linarith, by linarith⟩
          have hp2 : (u, μ + ε) ∈ relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
            rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax']
            exact ⟨hu_ball, by linarith, by linarith, by linarith⟩
          have hseg : (u, μ) ∈ openSegment ℝ (u, μ - ε) (u, μ + ε) := by
            refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
            ext i
            · simp [PiLp.add_apply, PiLp.smul_apply]; ring
            · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
          have hpair := hex _ hp1 _ hp2 hseg
          have hsnd : μ - ε = μ := congrArg Prod.snd hpair.1
          linarith
        · have hμ_eq_top : μ = uMax := le_antisymm hμ_top (not_lt.mp hlt_top)
          let ε : ℝ := (uMax - l1Norm u) / 2
          have hε : 0 < ε := div_pos (sub_pos.mpr (hμ_eq_top ▸ hgt)) two_pos
          have hnorm_e₀ : l1Norm e₀ = 1 := by simp [e₀]
          have hnorm_pm (s : ℝ) (hs : |s| ≤ ε) : l1Norm (u + s • e₀) ≤ uMax := by
            calc
              l1Norm (u + s • e₀) ≤ l1Norm u + l1Norm (s • e₀) :=
                EuclideanSpace.l1Norm_add_le _ _
              _ = l1Norm u + |s| := by
                have hsmul : l1Norm (s • e₀) = |s| * l1Norm e₀ :=
                  EuclideanSpace.l1Norm_smul s e₀
                rw [hsmul, hnorm_e₀, mul_one]
              _ ≤ l1Norm u + ε := add_le_add_right hs _
              _ ≤ uMax := by dsimp only [ε]; linarith
          have hp1 : (u + (-ε) • e₀, μ) ∈ relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
            rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax']
            exact ⟨hnorm_pm (-ε) (by simp [abs_of_pos hε]), hμ_nn, hμ_top,
              hμ_eq_top ▸ hnorm_pm (-ε) (by simp [abs_of_pos hε])⟩
          have hp2 : (u + ε • e₀, μ) ∈ relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
            rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax']
            exact ⟨hnorm_pm ε (by simp [abs_of_pos hε]), hμ_nn, hμ_top,
              hμ_eq_top ▸ hnorm_pm ε (by simp [abs_of_pos hε])⟩
          have hseg : (u, μ) ∈ openSegment ℝ (u + (-ε) • e₀, μ) (u + ε • e₀, μ) := by
            refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
            ext i
            · simp only [Prod.smul_fst, Prod.fst_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
            · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
          have hpair := hex _ hp1 _ hp2 hseg
          have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ p.1 i₀) hpair.2
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply,
            ↓reduceIte, mul_one] at hcoord
          linarith
      have hu_disc : u ∈ axisInputSet m uMax := by
        rcases eq_or_lt_of_le (EuclideanSpace.l1Norm_nonneg u) with h0 | hpos
        · exact ((EuclideanSpace.l1Norm_eq_zero_iff u).mp h0.symm) ▸ zero_mem_axisInputSet m uMax
        · have hnorm_eq : l1Norm u = uMax := by
            by_contra hne
            have hlt : l1Norm u < uMax := lt_of_le_of_ne hu_ball hne
            let t : ℝ := l1Norm u / uMax
            have ht_pos : 0 < t := div_pos hpos huMax
            have ht_lt1 : t < 1 := (div_lt_one huMax).mpr hlt
            let v : EuclideanSpace ℝ (Fin m) := (uMax / l1Norm u) • u
            have hv_norm : l1Norm v = uMax := by
              rw [l1Norm_def, EuclideanSpace.l1Norm_smul, abs_of_pos (div_pos huMax hpos),
                div_mul_cancel₀ _ hpos.ne']
            have hp0 : ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ)) ∈
                relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
              simpa [EuclideanSpace.l1Norm_zero] using
                graph_mem_relaxedAugmentedSet hU l1Norm (zero_mem_axisInputSet m uMax)
            have hpv : (v, uMax) ∈ relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
              rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax']
              exact ⟨hv_norm.le, huMax.le, le_rfl, hv_norm.le⟩
            have hseg : (u, μ) ∈ openSegment ℝ ((0 : EuclideanSpace ℝ (Fin m)), (0 : ℝ))
                (v, uMax) := by
              refine ⟨1 - t, t, sub_pos.mpr ht_lt1, ht_pos, sub_add_cancel 1 t, ?_⟩
              ext j
              · simp only [Prod.smul_fst, Prod.fst_add, smul_zero, zero_add, PiLp.smul_apply,
                  smul_eq_mul, v, t]
                field_simp [huMax.ne', hpos.ne']
              · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_zero, zero_add, t]
                rw [hμ_eq]; field_simp [huMax.ne']
            have hpair := hex _ hp0 _ hpv hseg
            have h0eq : (0 : ℝ) = μ := congrArg Prod.snd hpair.1
            linarith [hμ_eq, hpos]
          by_cases hsplit : ∃ i : Fin m, 0 < |u i| ∧ |u i| < uMax
          · obtain ⟨i, hi_pos, hi_lt⟩ := hsplit
            let t : ℝ := |u i| / uMax
            have ht_pos : 0 < t := div_pos hi_pos huMax
            have ht_lt1 : t < 1 := (div_lt_one huMax).mpr hi_lt
            let sgn : ℝ := if 0 ≤ u i then uMax else -uMax
            let v₁ : EuclideanSpace ℝ (Fin m) := sgn • EuclideanSpace.single i 1
            let v₂ : EuclideanSpace ℝ (Fin m) := (1 - t)⁻¹ • (u - t • v₁)
            have hv₁_norm : l1Norm v₁ = uMax := by
              have hsgn : |sgn| = uMax := by
                by_cases h : 0 ≤ u i <;> simp [sgn, h, abs_of_pos huMax]
              rw [l1Norm_smul_single, hsgn]
            have hv₁_i : v₁ i = sgn := by simp [v₁]
            have htv₁_i : (t • v₁) i = u i := by
              simp only [PiLp.smul_apply, smul_eq_mul, hv₁_i, t, sgn]
              by_cases h : 0 ≤ u i
              · simp only [h, ↓reduceIte, abs_of_nonneg h]
                field_simp [huMax.ne']
              · simp only [h, ↓reduceIte, abs_of_neg (lt_of_not_ge h)]
                field_simp [huMax.ne']
            have hv₂_i : v₂ i = 0 := by
              simp [v₂, htv₁_i]
            have hv₂_norm : l1Norm v₂ = uMax := by
              have hdiff_norm : l1Norm (u - t • v₁) = uMax - |u i| := by
                have hnorm_sum : ∑ j : Fin m, |u j| = uMax := by
                  simpa [EuclideanSpace.l1Norm_def] using hnorm_eq
                rw [l1Norm_def, EuclideanSpace.l1Norm_def]
                have hsplit_sum (f : Fin m → ℝ) :
                    ∑ j : Fin m, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
                  (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
                rw [hsplit_sum (fun j ↦ |(u - t • v₁) j|)]
                have hi0 : (u - t • v₁) i = 0 := by simp [htv₁_i]
                have hrest : ∑ j ∈ Finset.univ.erase i, |(u - t • v₁) j| =
                    ∑ j ∈ Finset.univ.erase i, |u j| := by
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
                  simp [v₁, hne]
                rw [hi0, abs_zero, zero_add, hrest]
                have h1 := hsplit_sum (fun j ↦ |u j|)
                linarith
              have hsmul : l1Norm v₂ = |(1 - t)⁻¹| * l1Norm (u - t • v₁) :=
                EuclideanSpace.l1Norm_smul (1 - t)⁻¹ (u - t • v₁)
              rw [hsmul, abs_of_pos (inv_pos.mpr (sub_pos.mpr ht_lt1)), hdiff_norm]
              dsimp [t]
              field_simp [huMax.ne', (sub_pos.mpr ht_lt1).ne']
            have hp1 : (v₁, uMax) ∈ relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
              rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax']
              exact ⟨hv₁_norm.le, huMax.le, le_rfl, hv₁_norm.le⟩
            have hp2 : (v₂, uMax) ∈ relaxedAugmentedSet (axisInputSet m uMax) hU l1Norm := by
              rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax']
              exact ⟨hv₂_norm.le, huMax.le, le_rfl, hv₂_norm.le⟩
            have hseg : (u, μ) ∈ openSegment ℝ (v₁, uMax) (v₂, uMax) := by
              refine ⟨t, 1 - t, ht_pos, sub_pos.mpr ht_lt1, add_sub_cancel t 1, ?_⟩
              ext j
              · simp only [Prod.smul_fst, Prod.fst_add, v₂, smul_smul,
                  mul_inv_cancel₀ (sub_pos.mpr ht_lt1).ne', one_smul, add_sub_cancel]
              · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
                rw [hμ_eq, hnorm_eq]; ring
            have hpair := hex _ hp1 _ hp2 hseg
            have hcoord : v₂ i = u i :=
              congrArg (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ p.1 i) hpair.2
            rw [hv₂_i] at hcoord
            rw [← hcoord, abs_zero] at hi_pos
            exact absurd hi_pos (lt_irrefl 0)
          · push Not at hsplit
            have hall : ∀ i : Fin m, u i = 0 ∨ |u i| = uMax := fun i ↦ by
              by_cases hz : u i = 0
              · exact Or.inl hz
              · have hle : |u i| ≤ l1Norm u :=
                  Finset.single_le_sum (fun j _ ↦ abs_nonneg (u j)) (Finset.mem_univ i)
                exact Or.inr (le_antisymm (hle.trans hnorm_eq.le) (hsplit i (abs_pos.mpr hz)))
            have hex_nz : ∃ i : Fin m, u i ≠ 0 := by
              by_contra h0
              push Not at h0
              have : l1Norm u = 0 := by simp [EuclideanSpace.l1Norm_def, h0]
              linarith [hnorm_eq, huMax]
            obtain ⟨i, hi_nz⟩ := hex_nz
            have hi_abs : |u i| = uMax := (hall i).resolve_left hi_nz
            have hothers : ∀ j : Fin m, j ≠ i → u j = 0 := fun j hj ↦ by
              by_contra hj_nz
              have hj_abs : |u j| = uMax := (hall j).resolve_left hj_nz
              have hge : |u i| + |u j| ≤ l1Norm u := by
                rw [l1Norm_def, EuclideanSpace.l1Norm_def]
                exact Finset.add_le_sum (f := fun k : Fin m ↦ |u k|) (fun _ _ ↦ abs_nonneg _)
                  (Finset.mem_univ i) (Finset.mem_univ j) hj.symm
              linarith [hnorm_eq, hi_abs, hj_abs, huMax]
            have hu_single : u = u i • EuclideanSpace.single i 1 := by
              ext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hothers j hj, hj]
            rw [mem_axisInputSet_iff]
            rcases abs_eq huMax.le |>.mp hi_abs with hpos_i | hneg_i
            · exact Or.inr ⟨i, Or.inl (by simpa [hpos_i] using hu_single)⟩
            · exact Or.inr ⟨i, Or.inr (by simpa [hneg_i] using hu_single)⟩
      exact ⟨u, Finset.mem_coe.mpr hu_disc, Prod.ext rfl hμ_eq.symm⟩
    · rintro ⟨v, hv, heq⟩
      obtain ⟨hv_eq, hμ_eq⟩ : v = u ∧ l1Norm v = μ := by simpa [Prod.ext_iff] using heq
      subst hv_eq; subst hμ_eq
      rw [Finset.mem_coe, mem_axisInputSet_iff] at hv
      refine mem_extremePoints.mpr
        ⟨graph_mem_relaxedAugmentedSet hU l1Norm (mem_axisInputSet_iff.mpr hv), ?_⟩
      rintro ⟨u₁, μ₁⟩ h1 ⟨u₂, μ₂⟩ h2 ⟨a, b, ha, hb, hab, hmix⟩
      rw [mem_relaxedAugmentedSet_iff, hball, hmin, hmax'] at h1 h2
      have hmix_u : a • u₁ + b • u₂ = v := congrArg Prod.fst hmix
      have hmix_μ : a * μ₁ + b * μ₂ = l1Norm v := congrArg Prod.snd hmix
      rcases hv with rfl | ⟨i, rfl | rfl⟩
      · simp only [EuclideanSpace.l1Norm_zero] at hmix_μ
        have hμ1 : μ₁ = 0 := by nlinarith [h1.2.1, h2.2.1]
        have hμ2 : μ₂ = 0 := by nlinarith [h1.2.1, h2.2.1]
        have hu1 : u₁ = 0 := (EuclideanSpace.l1Norm_eq_zero_iff u₁).mp
          (le_antisymm (hμ1 ▸ h1.2.2.2) (EuclideanSpace.l1Norm_nonneg u₁))
        have hu2 : u₂ = 0 := (EuclideanSpace.l1Norm_eq_zero_iff u₂).mp
          (le_antisymm (hμ2 ▸ h2.2.2.2) (EuclideanSpace.l1Norm_nonneg u₂))
        exact ⟨Prod.ext hu1 (by simp [hμ1]), Prod.ext hu2 (by simp [hμ2])⟩
      · have hnorm_u : l1Norm (uMax • EuclideanSpace.single i 1) = uMax := by
          rw [l1Norm_smul_single, abs_of_pos huMax]
        have hci : a * u₁ i + b * u₂ i = uMax := by
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hmix_u
        have hi1 : u₁ i ≤ uMax := (abs_le.mp ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (u₁ j))
          (Finset.mem_univ i)).trans h1.1)).2
        have hi2 : u₂ i ≤ uMax := (abs_le.mp ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (u₂ j))
          (Finset.mem_univ i)).trans h2.1)).2
        have hu1i : u₁ i = uMax := by nlinarith
        have hu2i : u₂ i = uMax := by nlinarith
        have hrest_zero (w : EuclideanSpace ℝ (Fin m)) (hw_ball : l1Norm w ≤ uMax)
            (hwi : w i = uMax) : w = uMax • EuclideanSpace.single i 1 := by
          have hsum_rest : ∑ j ∈ Finset.univ.erase i, |w j| = 0 := by
            have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ |w j|) (Finset.mem_univ i))
            rw [l1Norm_def, EuclideanSpace.l1Norm_def] at hw_ball
            have habs_i : |w i| = uMax := by simp [hwi, abs_of_pos huMax]
            linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ ↦ abs_nonneg (w j)]
          have hzero_j := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (w j)).mp
            hsum_rest
          ext j
          by_cases hj : j = i
          · subst hj; simp [hwi]
          · simp [hj, abs_eq_zero.mp (hzero_j j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))]
        have hu1 : u₁ = uMax • EuclideanSpace.single i 1 := hrest_zero u₁ h1.1 hu1i
        have hu2 : u₂ = uMax • EuclideanSpace.single i 1 := hrest_zero u₂ h2.1 hu2i
        have h1_ge : uMax ≤ μ₁ := by
          have h := h1.2.2.2; rw [hu1, hnorm_u] at h; exact h
        have h2_ge : uMax ≤ μ₂ := by
          have h := h2.2.2.2; rw [hu2, hnorm_u] at h; exact h
        have hμ1 : μ₁ = uMax := le_antisymm h1.2.2.1 h1_ge
        have hμ2 : μ₂ = uMax := le_antisymm h2.2.2.1 h2_ge
        exact ⟨Prod.ext hu1 (by rw [hμ1, hnorm_u]), Prod.ext hu2 (by rw [hμ2, hnorm_u])⟩
      · have hnorm_u : l1Norm ((-uMax) • EuclideanSpace.single i 1) = uMax := by
          rw [l1Norm_smul_single, abs_neg, abs_of_pos huMax]
        have hci : a * u₁ i + b * u₂ i = -uMax := by
          simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
            congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) hmix_u
        have hi1 : -uMax ≤ u₁ i := (abs_le.mp ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (u₁ j))
          (Finset.mem_univ i)).trans h1.1)).1
        have hi2 : -uMax ≤ u₂ i := (abs_le.mp ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (u₂ j))
          (Finset.mem_univ i)).trans h2.1)).1
        have hu1i : u₁ i = -uMax := by nlinarith
        have hu2i : u₂ i = -uMax := by nlinarith
        have hrest_zero (w : EuclideanSpace ℝ (Fin m)) (hw_ball : l1Norm w ≤ uMax)
            (hwi : w i = -uMax) : w = (-uMax) • EuclideanSpace.single i 1 := by
          have hsum_rest : ∑ j ∈ Finset.univ.erase i, |w j| = 0 := by
            have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ |w j|) (Finset.mem_univ i))
            rw [l1Norm_def, EuclideanSpace.l1Norm_def] at hw_ball
            have habs_i : |w i| = uMax := by simp [hwi, abs_neg, abs_of_pos huMax]
            linarith [Finset.sum_nonneg (s := Finset.univ.erase i) fun j _ ↦ abs_nonneg (w j)]
          have hzero_j := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (w j)).mp
            hsum_rest
          ext j
          by_cases hj : j = i
          · subst hj; simp [hwi]
          · simp [hj, abs_eq_zero.mp (hzero_j j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))]
        have hu1 : u₁ = (-uMax) • EuclideanSpace.single i 1 := hrest_zero u₁ h1.1 hu1i
        have hu2 : u₂ = (-uMax) • EuclideanSpace.single i 1 := hrest_zero u₂ h2.1 hu2i
        have h1_ge : uMax ≤ μ₁ := by
          have h := h1.2.2.2; rw [hu1, hnorm_u] at h; exact h
        have h2_ge : uMax ≤ μ₂ := by
          have h := h2.2.2.2; rw [hu2, hnorm_u] at h; exact h
        have hμ1 : μ₁ = uMax := le_antisymm h1.2.2.1 h1_ge
        have hμ2 : μ₂ = uMax := le_antisymm h2.2.2.1 h2_ge
        exact ⟨Prod.ext hu1 (by rw [hμ1, hnorm_u]), Prod.ext hu2 (by rw [hμ2, hnorm_u])⟩

end ExampleTwo

end Papers.arxiv_2511_07711
