module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rolf Schneider, "Measure transport via
   pseudo-cones", arXiv:2503.10449, https://arxiv.org/abs/2503.10449. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.PseudoCone.Basic
public import PaperLib.Geometry.Convex.PseudoCone.Radial
public import PaperLib.Geometry.Convex.PseudoCone.SphericalMap
public import PaperLib.Geometry.Convex.PseudoCone.Wulff
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.Geometry.Convex.PseudoCone.BoundaryMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Singular Dual Directions and Reverse Radial Gauss Map for Pseudo-Cones

This module formalizes Section 1 of Rolf Schneider's *"Measure transport via
pseudo-cones"* (`arXiv:2503.10449v2`) under standard Lean axioms:

- **Singular dual directions and Hausdorff dimension bound**:
  `Papers.arxiv_2503_10449.fullSingularDualDirs`
  ($\omega_K \subseteq \mathrm{cl}\,\Omega_{C^\circ}$),
  `fullSingularDualDirs_inter_omegaDualCone_eq_singularDualDirections`,
  `singularDualDirections_subset_fullSingularDualDirs`,
  `measurableSet_singularDualDirections`, and the sharp Hausdorff dimension bound
  $\dim_{\mathcal{H}}(\omega_K) \le \dim E - 2$ (`dimH_singularDualDirections_le`,
  `dimH_fullSingularDualDirs_le`).
- **Reverse radial Gauss map and scaling invariance**:
  `Papers.arxiv_2503_10449.revRadialGaussMap` ($\alpha_K^*$), radial recovery
  `pseudoRadialMap_revRadialGaussMap_eq`, outer normal characterization
  `isPseudoOuterNormal_revRadialGaussMap` and `eq_revRadialGaussMap_of_isPseudoOuterNormal`,
  continuity `continuousOn_revRadialGaussMap`, and positive homothety invariance
  `revRadialGaussMap_smul_pos`.
- **Concrete $\mathbb{R}^2$ boundary witness**:
  `exists_nonsingular_revRadialGaussMap_notMem_omegaCone` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2503_10449.fullSingularDualDirs`,
  `Papers.arxiv_2503_10449.fullSingularDualDirs_inter_omegaDualCone_eq_singularDualDirections`,
  `Papers.arxiv_2503_10449.singularDualDirections_subset_fullSingularDualDirs`,
  `Papers.arxiv_2503_10449.measurableSet_singularDualDirections`,
  `Papers.arxiv_2503_10449.dimH_singularDualDirections_le`,
  `Papers.arxiv_2503_10449.dimH_fullSingularDualDirs_le`.
- `Papers.arxiv_2503_10449.revRadialGaussMap`,
  `Papers.arxiv_2503_10449.revSphericalImageMap_ne_zero`,
  `Papers.arxiv_2503_10449.coe_revRadialGaussMap_of_mem_omegaDualCone`,
  `Papers.arxiv_2503_10449.revRadialGaussMap_mem_omegaConeSet`,
  `Papers.arxiv_2503_10449.revRadialGaussMap_mem_closure_omegaCone`,
  `Papers.arxiv_2503_10449.pseudoRadialMap_revRadialGaussMap_eq`,
  `Papers.arxiv_2503_10449.isPseudoOuterNormal_revRadialGaussMap`,
  `Papers.arxiv_2503_10449.eq_revRadialGaussMap_of_isPseudoOuterNormal`,
  `Papers.arxiv_2503_10449.continuousOn_revRadialGaussMap`,
  `Papers.arxiv_2503_10449.revSphericalImage_smul_pos`,
  `Papers.arxiv_2503_10449.singularDualDirections_smul_pos`,
  `Papers.arxiv_2503_10449.revRadialGaussMap_smul_pos`,
  `Papers.arxiv_2503_10449.exists_nonsingular_revRadialGaussMap_notMem_omegaCone`.

## Source correspondence

`Transport.pseudocones.tex`, Section 1 (`\label{sec1}`, p. 2):
- Singular dual directions $\omega_K$ and $\dim_{\mathcal{H}}(\omega_K) \le n - 2$:
  `fullSingularDualDirs`, `dimH_singularDualDirections_le`, `dimH_fullSingularDualDirs_le`.
- Borel measurability of singular dual directions: `measurableSet_singularDualDirections`.
- Reverse radial Gauss map $\alpha_K^*$, continuity off $\omega_K$, and scale invariance:
  `revRadialGaussMap`, `pseudoRadialMap_revRadialGaussMap_eq`, `continuousOn_revRadialGaussMap`,
  `revRadialGaussMap_smul_pos`.

## Formalization Notes

- Section 1, p. 2, line 150 & Section 3, p. 7, line 349: for a nonsingular dual direction
  $u \in \Omega_{C^\circ} \setminus \omega_K$, the unique normal basepoint $x \in \partial K$ need
  not avoid $\partial C$; hence $\alpha_K^*(u) = x / \|x\|$ takes values in
  $\mathrm{cl}\,\Omega_C$ rather than $\Omega_C$ in general, as witnessed on $\mathbb{R}^2$ by
  `exists_nonsingular_revRadialGaussMap_notMem_omegaCone`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_10449

/-! ### Private analytic and geometric helpers -/

private lemma unitOfNeZero_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

private lemma nontrivial_of_two_le_finrank {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) : Nontrivial E :=
  Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by norm_num) hdim)

private lemma sphere_mem_polarCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : ProperCone ℝ E} {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ closure (Convex.omegaDualCone C)) : u.1 ∈ Convex.polarCone C :=
  closure_minimal (s := Convex.omegaDualCone C)
    (t := (Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' (Convex.polarCone C : Set E))
    (fun _ hw ↦ Set.mem_preimage.mpr (interior_subset (Convex.mem_omegaDualCone.mp hw)))
    ((Convex.polarCone C).isClosed.preimage continuous_subtype_val) hu

private lemma finrank_orthogonal_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    Module.finrank ℝ (ℝ ∙ e₀)ᗮ = Module.finrank ℝ E - 1 := by
  have he_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀
  have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e₀)
  rw [finrank_span_singleton he_ne] at hsum
  omega

private lemma lipschitzOnWith_two_norm_inv_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    LipschitzOnWith 2 (fun x : E ↦ ‖x‖⁻¹ • x) {x : E | 1 ≤ ‖x‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  change 1 ≤ ‖x‖ at hx
  change 1 ≤ ‖y‖ at hy
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans_le hx
  have hy0 : 0 < ‖y‖ := zero_lt_one.trans_le hy
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  have hdecomp : ‖x‖⁻¹ • x - ‖y‖⁻¹ • y =
      ‖x‖⁻¹ • (x - y) + ((‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y := by
    rw [smul_sub]
    have hcoeff : (‖y‖ - ‖x‖) / (‖x‖ * ‖y‖) = ‖x‖⁻¹ - ‖y‖⁻¹ := by
      field_simp [hx0.ne', hy0.ne']
    rw [hcoeff, sub_smul]
    abel
  rw [hdecomp]
  have h1 : ‖‖x‖⁻¹ • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hx)
  have h2 : ‖((‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hx0 hy0),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hy0.ne']
    exact (div_le_self (abs_nonneg _) hx).trans
      (by rw [abs_sub_comm]; exact abs_norm_sub_norm_le x y)
  linarith [norm_add_le (‖x‖⁻¹ • (x - y)) (((‖y‖ - ‖x‖) / (‖x‖ * ‖y‖)) • y)]

/-! ### Section 1: Singular dual directions and Hausdorff dimension bound -/

section SingularDualDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **singular dual directions** $\omega_K \subseteq \mathrm{cl}\,\Omega_{C^\circ}$ of `K`:
unit vectors `u ∈ closure (Convex.omegaDualCone C)` that are outer unit normals of `K` at more than
one point of `K`. -/
def fullSingularDualDirs (C : ProperCone ℝ E) (K : Set E) :
    Set (Metric.sphere (0 : E) 1) :=
  {u ∈ closure (Convex.omegaDualCone C) |
    ¬ Set.Subsingleton {y : E | Convex.IsPseudoOuterNormal K y u.1}}

/-- Definitional unfolding of `fullSingularDualDirs`. -/
theorem fullSingularDualDirs_def (C : ProperCone ℝ E) (K : Set E) :
    fullSingularDualDirs C K =
      {u ∈ closure (Convex.omegaDualCone C) |
        ¬ Set.Subsingleton {y : E | Convex.IsPseudoOuterNormal K y u.1}} := rfl

@[simp, grind =]
theorem mem_fullSingularDualDirs {C : ProperCone ℝ E} {K : Set E}
    {u : Metric.sphere (0 : E) 1} :
    u ∈ fullSingularDualDirs C K ↔
      u ∈ closure (Convex.omegaDualCone C) ∧
        ¬ Set.Subsingleton {y : E | Convex.IsPseudoOuterNormal K y u.1} := Iff.rfl

/-- Inside the open dual domain `Convex.omegaDualCone C`, `fullSingularDualDirs C K` agrees with
`Convex.singularDualDirections C K`. -/
theorem fullSingularDualDirs_inter_omegaDualCone_eq_singularDualDirections
    {C : ProperCone ℝ E} {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    fullSingularDualDirs C K ∩ Convex.omegaDualCone C =
      Convex.singularDualDirections C K := by
  ext u
  simp only [mem_inter_iff, mem_fullSingularDualDirs, Convex.mem_singularDualDirections]
  have hset : ∀ (hu : u ∈ Convex.omegaDualCone C),
      Convex.revSphericalImage K {u} = {y : E | Convex.IsPseudoOuterNormal K y u.1} := fun hu ↦ by
    ext y
    rw [Convex.mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK
      (Set.singleton_subset_iff.mpr (subset_closure hu))]
    simp
  refine ⟨fun ⟨⟨_, hnot⟩, hu⟩ ↦ ⟨hu, by rwa [hset hu]⟩,
    fun ⟨hu, hnot⟩ ↦ ⟨⟨subset_closure hu, by rwa [← hset hu]⟩, hu⟩⟩

/-- Every `Convex.singularDualDirections C K` is contained in `fullSingularDualDirs C K`. -/
theorem singularDualDirections_subset_fullSingularDualDirs
    {C : ProperCone ℝ E} {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    Convex.singularDualDirections C K ⊆ fullSingularDualDirs C K := by
  rw [← fullSingularDualDirs_inter_omegaDualCone_eq_singularDualDirections hK]
  exact inter_subset_left

/-- The singular dual directions `Convex.singularDualDirections C K` form a Borel measurable subset
of `Metric.sphere (0 : E) 1`. -/
theorem measurableSet_singularDualDirections [MeasurableSpace E] [BorelSpace E]
    {C : ProperCone ℝ E} {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    MeasurableSet (Convex.singularDualDirections C K) := by
  let A : ℕ → ℕ → Set (Metric.sphere (0 : E) 1) := fun m R ↦
    {u ∈ Convex.omegaDualCone C |
      ∃ y₁ ∈ K ∩ Metric.closedBall (0 : E) R, ∃ y₂ ∈ K ∩ Metric.closedBall (0 : E) R,
        (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖y₁ - y₂‖ ∧
        ⟪y₁, u.1⟫ = Convex.pseudoSupportFun K u.1 ∧
        ⟪y₂, u.1⟫ = Convex.pseudoSupportFun K u.1}
  have heq : Convex.singularDualDirections C K = ⋃ (m : ℕ) (R : ℕ), A m R := by
    ext u
    simp only [Convex.mem_singularDualDirections, mem_iUnion, A, mem_sep_iff]
    constructor
    · rintro ⟨hu, hnot⟩
      rw [Set.Subsingleton] at hnot
      push Not at hnot
      obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hnot
      have hpos : 0 < ‖y₁ - y₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
      obtain ⟨R, hR⟩ := exists_nat_ge (max ‖y₁‖ ‖y₂‖)
      have hy₁K : y₁ ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hy₁.1
      have hy₂K : y₂ ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hy₂.1
      obtain ⟨w₁, hw₁, heq₁⟩ := hy₁.2
      obtain ⟨w₂, hw₂, heq₂⟩ := hy₂.2
      rw [mem_singleton_iff] at hw₁ hw₂
      subst hw₁ hw₂
      refine ⟨m, R, hu, y₁, ⟨hy₁K, ?_⟩, y₂, ⟨hy₂K, ?_⟩, hm.le, heq₁, heq₂⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (le_max_left _ _).trans hR
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact (le_max_right _ _).trans hR
    · rintro ⟨m, R, hu, y₁, ⟨hy₁K, _⟩, y₂, ⟨hy₂K, _⟩, hdist, heq₁, heq₂⟩
      refine ⟨hu, fun hsub ↦ ?_⟩
      have hmem_fr : ∀ y ∈ K, ⟪y, u.1⟫ = Convex.pseudoSupportFun K u.1 → y ∈ frontier K := by
        intro y hyK hy_eq
        refine ⟨subset_closure hyK, fun hy_int ↦ ?_⟩
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_int)
        have hpert : y + (r / 2) • u.1 ∈ K := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg (half_pos hr).le, norm_eq_of_mem_sphere u, mul_one]
          exact half_lt_self hr
        have hle := Convex.inner_le_pseudoSupportFun hK.subset (interior_subset hu) hpert
        rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
          norm_eq_of_mem_sphere u, one_pow, mul_one, ← hy_eq, real_inner_comm u.1 y] at hle
        linarith
      have h1 : y₁ ∈ Convex.revSphericalImage K {u} :=
        ⟨hmem_fr y₁ hy₁K heq₁, u, rfl, heq₁⟩
      have h2 : y₂ ∈ Convex.revSphericalImage K {u} :=
        ⟨hmem_fr y₂ hy₂K heq₂, u, rfl, heq₂⟩
      have heq_y : y₁ = y₂ := hsub h1 h2
      rw [heq_y, sub_self, norm_zero] at hdist
      have hpos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
      linarith
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun R ↦ ?_
  have hrel_closed : IsClosed ((Subtype.val : Convex.omegaDualCone C → Metric.sphere (0 : E) 1) ⁻¹'
      A m R) := by
    rw [← isSeqClosed_iff_isClosed]
    intro useq u₀ hmem htend
    let B : Set E := K ∩ Metric.closedBall (0 : E) R
    have hB_cpt : IsCompact B :=
      (isCompact_closedBall (0 : E) R).of_isClosed_subset
        (hK.isClosed.inter Metric.isClosed_closedBall) inter_subset_right
    choose y₁ hy₁B y₂ hy₂B hdist heq₁ heq₂ using fun n ↦ (hmem n).2
    obtain ⟨z₁, hz₁B, φ₁, hφ₁_mono, hφ₁_tend⟩ := hB_cpt.tendsto_subseq hy₁B
    obtain ⟨z₂, hz₂B, φ₂, hφ₂_mono, hφ₂_tend⟩ := hB_cpt.tendsto_subseq (fun n ↦ hy₂B (φ₁ n))
    let ψ := φ₁ ∘ φ₂
    have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
    have hy₁_tend : Tendsto (y₁ ∘ ψ) atTop (𝓝 z₁) := hφ₁_tend.comp hφ₂_mono.tendsto_atTop
    have hy₂_tend : Tendsto (y₂ ∘ ψ) atTop (𝓝 z₂) := hφ₂_tend
    have hu_tend : Tendsto (fun k ↦ ((useq (ψ k)).1 : E)) atTop (𝓝 (u₀.1 : E)) :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.comp
        (htend.comp hψ_mono.tendsto_atTop)
    have hsup_cont : ContinuousOn (Convex.pseudoSupportFun K)
        (interior (Convex.polarCone C : Set E)) :=
      Convex.continuousOn_pseudoSupportFun hK.nonempty hK.subset
    have hsup_tend : Tendsto (fun k ↦ Convex.pseudoSupportFun K (useq (ψ k)).1.1) atTop
        (𝓝 (Convex.pseudoSupportFun K u₀.1.1)) :=
      (hsup_cont.continuousWithinAt u₀.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall fun k ↦ (useq (ψ k)).2))
    have hdist_lim : (1 : ℝ) / ((m : ℝ) + 1) ≤ ‖z₁ - z₂‖ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds ((hy₁_tend.sub hy₂_tend).norm)
        (Eventually.of_forall fun k ↦ hdist (ψ k))
    have hz₁_eq : ⟪z₁, u₀.1.1⟫ = Convex.pseudoSupportFun K u₀.1.1 :=
      tendsto_nhds_unique (hy₁_tend.inner hu_tend)
        (hsup_tend.congr' (Eventually.of_forall fun k ↦ (heq₁ (ψ k)).symm))
    have hz₂_eq : ⟪z₂, u₀.1.1⟫ = Convex.pseudoSupportFun K u₀.1.1 :=
      tendsto_nhds_unique (hy₂_tend.inner hu_tend)
        (hsup_tend.congr' (Eventually.of_forall fun k ↦ (heq₂ (ψ k)).symm))
    exact ⟨u₀.2, z₁, hz₁B, z₂, hz₂B, hdist_lim, hz₁_eq, hz₂_eq⟩
  obtain ⟨F, hF_closed, hF_eq⟩ := isClosed_induced_iff.mp hrel_closed
  have hA_inter : A m R = Convex.omegaDualCone C ∩ F := by
    ext u
    constructor
    · intro hu
      exact ⟨hu.1, by
        have h1 : (⟨u, hu.1⟩ : Convex.omegaDualCone C) ∈ Subtype.val ⁻¹' A m R := hu
        rwa [← hF_eq] at h1⟩
    · rintro ⟨hu, huF⟩
      have h1 : (⟨u, hu⟩ : Convex.omegaDualCone C) ∈ Subtype.val ⁻¹' F := huF
      rwa [hF_eq] at h1
  rw [hA_inter]
  exact (Convex.isOpen_omegaDualCone C).measurableSet.inter hF_closed.measurableSet

/-- Minty's subgradient-graph bound: on an open convex subset `U` of a finite-dimensional real
inner product space `F`, the set of points admitting two distinct subgradients of `g : F → ℝ` has
Hausdorff dimension at most `Module.finrank ℝ F - 1`. -/
private lemma dimH_multiple_subgradients_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {U : Set F} {g : F → ℝ} :
    dimH {w ∈ U | ∃ p₁ p₂ : F, p₁ ≠ p₂ ∧
      (∀ w' ∈ U, g w + ⟪p₁, w' - w⟫ ≤ g w') ∧
      (∀ w' ∈ U, g w + ⟪p₂, w' - w⟫ ≤ g w')} ≤
      ((Module.finrank ℝ F - 1 : ℕ) : ℝ≥0∞) := by
  by_cases hnt : Nontrivial F
  · let S : Set F := {w ∈ U | ∃ p₁ p₂ : F, p₁ ≠ p₂ ∧
      (∀ w' ∈ U, g w + ⟪p₁, w' - w⟫ ≤ g w') ∧
      (∀ w' ∈ U, g w + ⟪p₂, w' - w⟫ ≤ g w')}
    let Γ : Set (F × F) := {q | q.1 ∈ U ∧ ∀ w' ∈ U, g q.1 + ⟪q.2, w' - q.1⟫ ≤ g w'}
    let M : F × F → F := fun q ↦ q.1 + q.2
    have hmono : ∀ q₁ ∈ Γ, ∀ q₂ ∈ Γ, ‖q₁.1 - q₂.1‖ ≤ ‖M q₁ - M q₂‖ := by
      intro q₁ hq₁ q₂ hq₂
      have h1 := hq₁.2 q₂.1 hq₂.1
      have h2 := hq₂.2 q₁.1 hq₁.1
      rw [inner_sub_right] at h1 h2
      have hmon : 0 ≤ ⟪q₁.2 - q₂.2, q₁.1 - q₂.1⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right]
        linarith
      have hdiff : M q₁ - M q₂ = (q₁.1 - q₂.1) + (q₁.2 - q₂.2) := by
        dsimp [M]; abel
      have hsq : ‖q₁.1 - q₂.1‖ ^ 2 ≤ ‖M q₁ - M q₂‖ ^ 2 := by
        rw [hdiff, norm_add_sq_real]
        have hcomm : ⟪q₁.1 - q₂.1, q₁.2 - q₂.2⟫ = ⟪q₁.2 - q₂.2, q₁.1 - q₂.1⟫ :=
          real_inner_comm _ _
        nlinarith [sq_nonneg ‖q₁.2 - q₂.2‖]
      nlinarith [norm_nonneg (q₁.1 - q₂.1), norm_nonneg (M q₁ - M q₂)]
    classical
    let π : F → F := fun z ↦ if h : ∃ q ∈ Γ, M q = z then h.choose.1 else 0
    have hπ_eq : ∀ q ∈ Γ, π (M q) = q.1 := by
      intro q hq
      dsimp only [π]
      split_ifs with hex
      · obtain ⟨hq', hMq'⟩ := hex.choose_spec
        have hle := hmono hex.choose hq' q hq
        rw [hMq', sub_self, norm_zero] at hle
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
      · exact (hex ⟨q, hq, rfl⟩).elim
    have hπ_lip : LipschitzOnWith 1 π (M '' Γ) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hπ_eq q₁ hq₁, hπ_eq q₂ hq₂]
      exact hmono q₁ hq₁ q₂ hq₂
    let b := stdOrthonormalBasis ℝ F
    let P : Fin (Module.finrank ℝ F) → ℚ → Set F := fun i r ↦ {z : F | ⟪z, b i⟫ = (r : ℝ)}
    have hcover : S ⊆ ⋃ (i : Fin (Module.finrank ℝ F)) (r : ℚ), π '' (M '' Γ ∩ P i r) := by
      intro w ⟨hwU, p₁, p₂, hp_ne, hp₁, hp₂⟩
      have hex_i : ∃ i : Fin (Module.finrank ℝ F), ⟪p₁, b i⟫ ≠ ⟪p₂, b i⟫ := by
        by_contra hall
        push Not at hall
        apply hp_ne
        exact b.repr.injective (by
          ext i
          rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply]
          change ⟪b i, p₁⟫ = ⟪b i, p₂⟫
          rw [real_inner_comm p₁ (b i), real_inner_comm p₂ (b i)]
          exact hall i)
      obtain ⟨i, hi⟩ := hex_i
      have hne_z : ⟪w + p₁, b i⟫ ≠ ⟪w + p₂, b i⟫ := by
        rw [inner_add_left, inner_add_left]
        intro heq
        exact hi (by linarith)
      obtain ⟨r, hr_btwn⟩ : ∃ r : ℚ,
          (r : ℝ) ∈ Set.uIcc ⟪w + p₁, b i⟫ ⟪w + p₂, b i⟫ := by
        rcases lt_or_gt_of_ne hne_z with hlt | hgt
        · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hlt
          exact ⟨r, by rw [Set.uIcc_of_le hlt.le]; exact ⟨hr₁.le, hr₂.le⟩⟩
        · obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn hgt
          exact ⟨r, by rw [Set.uIcc_of_ge hgt.le]; exact ⟨hr₁.le, hr₂.le⟩⟩
      let φ : ℝ → ℝ := fun t ↦ (1 - t) * ⟪w + p₁, b i⟫ + t * ⟪w + p₂, b i⟫
      have hφ_cont : Continuous φ := by fun_prop
      have hφ0 : φ 0 = ⟪w + p₁, b i⟫ := by simp [φ]
      have hφ1 : φ 1 = ⟪w + p₂, b i⟫ := by simp [φ]
      have hivt : (r : ℝ) ∈ φ '' Set.uIcc (0 : ℝ) 1 := by
        refine intermediate_value_uIcc hφ_cont.continuousOn ?_
        rwa [hφ0, hφ1]
      rw [Set.uIcc_of_le zero_le_one] at hivt
      obtain ⟨t, ht, hφt⟩ := hivt
      let p : F := (1 - t) • p₁ + t • p₂
      have hp_mem : (w, p) ∈ Γ := by
        refine ⟨hwU, fun w' hw' ↦ ?_⟩
        dsimp [p]
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h1 := mul_le_mul_of_nonneg_left (hp₁ w' hw') (sub_nonneg.mpr ht.2)
        have h2 := mul_le_mul_of_nonneg_left (hp₂ w' hw') ht.1
        linarith
      have hMp_P : M (w, p) ∈ P i r := by
        change ⟪w + ((1 - t) • p₁ + t • p₂), b i⟫ = (r : ℝ)
        have hcomb : w + ((1 - t) • p₁ + t • p₂) =
            (1 - t) • (w + p₁) + t • (w + p₂) := by
          module
        rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        exact hφt
      refine mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨r, ?_⟩⟩
      exact ⟨M (w, p), ⟨⟨(w, p), hp_mem, rfl⟩, hMp_P⟩, hπ_eq (w, p) hp_mem⟩
    have hdim_P : ∀ (i : Fin (Module.finrank ℝ F)) (r : ℚ),
        dimH (P i r) ≤ ((Module.finrank ℝ F - 1 : ℕ) : ℝ≥0∞) := by
      intro i r
      have hbi_norm : ‖b i‖ = 1 := b.orthonormal.1 i
      let ψ : (ℝ ∙ b i)ᗮ → F := fun y ↦ (r : ℝ) • b i + (y : F)
      have hψ_iso : Isometry ψ := TauCeti.isometry_smul_add_coe (r : ℝ)
      have hP_eq : P i r = ψ '' Set.univ := by
        ext z
        simp only [P, Set.mem_ofPred_eq, image_univ, mem_range]
        constructor
        · intro hz
          refine ⟨⟨z - (r : ℝ) • b i, ?_⟩, by simp [ψ]⟩
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hbi_norm, hz]
          ring
        · rintro ⟨y, rfl⟩
          have hy0 : ⟪(y : F), b i⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.2
          simp [ψ, inner_add_left, real_inner_smul_left, hbi_norm, hy0]
      rw [hP_eq, hψ_iso.dimH_image, Real.dimH_univ_eq_finrank, finrank_orthogonal_unit hbi_norm]
    calc dimH S
        ≤ dimH (⋃ (i : Fin (Module.finrank ℝ F)) (r : ℚ), π '' (M '' Γ ∩ P i r)) :=
          dimH_mono hcover
      _ = ⨆ (i : Fin (Module.finrank ℝ F)) (r : ℚ), dimH (π '' (M '' Γ ∩ P i r)) := by
          simp only [dimH_iUnion]
      _ ≤ ((Module.finrank ℝ F - 1 : ℕ) : ℝ≥0∞) := by
          refine iSup_le fun i ↦ iSup_le fun r ↦ ?_
          calc dimH (π '' (M '' Γ ∩ P i r))
              ≤ dimH (M '' Γ ∩ P i r) := (hπ_lip.mono inter_subset_left).dimH_image_le
            _ ≤ dimH (P i r) := dimH_mono inter_subset_right
            _ ≤ ((Module.finrank ℝ F - 1 : ℕ) : ℝ≥0∞) := hdim_P i r
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hsub : {w ∈ U | ∃ p₁ p₂ : F, p₁ ≠ p₂ ∧
        (∀ w' ∈ U, g w + ⟪p₁, w' - w⟫ ≤ g w') ∧
        (∀ w' ∈ U, g w + ⟪p₂, w' - w⟫ ≤ g w')}.Subsingleton :=
      fun _ _ _ _ ↦ Subsingleton.elim _ _
    rw [hsub.dimH_zero]
    exact zero_le

/-- **Hausdorff dimension bound for interior singular dual directions**: when `2 ≤ finrank ℝ E`,
`Convex.singularDualDirections C K` has Hausdorff dimension at most `finrank ℝ E - 2`. -/
theorem dimH_singularDualDirections_le {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    dimH (Convex.singularDualDirections C K) ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
  have : Nontrivial E := nontrivial_of_two_le_finrank hdim
  obtain ⟨e₀, he₀_norm, he₀_intC, hne₀_intP⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  let H : Submodule ℝ E := (ℝ ∙ e₀)ᗮ
  have hdimH : Module.finrank ℝ H = Module.finrank ℝ E - 1 := finrank_orthogonal_unit he₀_norm
  let U : Set H := {w : H | -e₀ + (w : E) ∈ interior (Convex.polarCone C : Set E)}
  let g : H → ℝ := fun w ↦ Convex.pseudoSupportFun K (-e₀ + (w : E))
  let S : Set H := {w ∈ U | ∃ p₁ p₂ : H, p₁ ≠ p₂ ∧
    (∀ w' ∈ U, g w + ⟪p₁, w' - w⟫ ≤ g w') ∧
    (∀ w' ∈ U, g w + ⟪p₂, w' - w⟫ ≤ g w')}
  let Φ : H → E := fun w ↦ ‖-e₀ + (w : E)‖⁻¹ • (-e₀ + (w : E))
  have hnorm_ge_one : ∀ w : H, 1 ≤ ‖-e₀ + (w : E)‖ := fun w ↦ by
    have horth : ⟪-e₀, (w : E)⟫ = 0 := by
      rw [inner_neg_left, real_inner_comm]
      exact neg_eq_zero.mpr (Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2)
    have hsq : ‖-e₀ + (w : E)‖ ^ 2 = 1 + ‖(w : E)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_neg, he₀_norm, horth]
      ring
    nlinarith [norm_nonneg (-e₀ + (w : E)), sq_nonneg ‖(w : E)‖]
  have hΦ_lip : LipschitzWith 2 Φ := by
    have haff : LipschitzWith 1 (fun w : H ↦ -e₀ + (w : E)) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
        simp
    have hmaps : MapsTo (fun w : H ↦ -e₀ + (w : E)) Set.univ {x : E | 1 ≤ ‖x‖} :=
      fun w _ ↦ hnorm_ge_one w
    have hcomp := lipschitzOnWith_two_norm_inv_smul.comp haff.lipschitzOnWith hmaps
    exact (lipschitzOnWith_univ.mp hcomp).weaken (by norm_num)
  have himg_sub : ((↑) : Metric.sphere (0 : E) 1 → E) '' Convex.singularDualDirections C K ⊆
      Φ '' S := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hu_om, hu_not⟩ := Convex.mem_singularDualDirections.mp hu
    rw [Set.Subsingleton] at hu_not
    push Not at hu_not
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := hu_not
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
    have he₀u_neg : ⟪e₀, u.1⟫ < 0 := by
      have he₀_intPP : e₀ ∈ interior (Convex.polarCone (Convex.polarCone C) : Set E) := by
        rw [Convex.polarCone_polarCone]; exact he₀_intC
      exact (Convex.interior_polarCone_iff (Convex.polarCone C) e₀).mp he₀_intPP u.1
        (interior_subset hu_om) hu_ne
    set c : ℝ := (-⟪e₀, u.1⟫)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr he₀u_neg)
    have horth_w : c • u.1 + e₀ ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, real_inner_comm e₀ u.1]
      dsimp [c]
      rw [inv_neg, neg_mul, inv_mul_cancel₀ he₀u_neg.ne]
      ring
    let w : H := ⟨c • u.1 + e₀, horth_w⟩
    have hw_eq : -e₀ + (w : E) = c • u.1 := by dsimp [w]; abel
    have hwU : w ∈ U := by
      change -e₀ + (w : E) ∈ interior (Convex.polarCone C : Set E)
      rw [hw_eq]
      exact interior_maximal
        (by rintro _ ⟨z, hz, rfl⟩
            exact (Convex.polarCone C).smul_mem (interior_subset hz) hc_pos.le)
        ((Homeomorph.smulOfNeZero c hc_pos.ne').isOpenMap _ isOpen_interior) ⟨u.1, hu_om, rfl⟩
    let projH : E → H := fun y ↦ ⟨y - ⟪y, e₀⟫ • e₀, by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm]
      ring⟩
    have hdecomp : ∀ y : E, ∀ z : H, ⟪y, -e₀ + (z : E)⟫ = -⟪y, e₀⟫ + ⟪projH y, z⟫ := by
      intro y z
      have hz0 : ⟪e₀, (z : E)⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2
      change ⟪y, -e₀ + (z : E)⟫ = -⟪y, e₀⟫ + ⟪y - ⟪y, e₀⟫ • e₀, (z : E)⟫
      rw [inner_add_right, inner_neg_right, inner_sub_left, real_inner_smul_left, hz0]
      ring
    have hsubgrad : ∀ y ∈ Convex.revSphericalImage K {u},
        g w = -⟪y, e₀⟫ + ⟪projH y, w⟫ ∧ ∀ w' ∈ U, g w + ⟪projH y, w' - w⟫ ≤ g w' := by
      intro y hy
      have hyK : y ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hy.1
      obtain ⟨w₀, hw₀, hy_sup⟩ := hy.2
      rw [mem_singleton_iff] at hw₀
      have hy_sup_u : ⟪y, u.1⟫ = Convex.pseudoSupportFun K u.1 := hw₀ ▸ hy_sup
      have hgw_eq : g w = -⟪y, e₀⟫ + ⟪projH y, w⟫ := by
        calc g w = Convex.pseudoSupportFun K (c • u.1) := by dsimp [g]; rw [hw_eq]
          _ = c * Convex.pseudoSupportFun K u.1 := Convex.pseudoSupportFun_smul_right K hc_pos u.1
          _ = c * ⟪y, u.1⟫ := by rw [← hy_sup_u]
          _ = ⟪y, c • u.1⟫ := (real_inner_smul_right y u.1 c).symm
          _ = ⟪y, -e₀ + (w : E)⟫ := by rw [← hw_eq]
          _ = -⟪y, e₀⟫ + ⟪projH y, w⟫ := hdecomp y w
      refine ⟨hgw_eq, fun w' hw' ↦ ?_⟩
      have hle : ⟪-e₀ + (w' : E), y⟫ ≤ g w' :=
        Convex.inner_le_pseudoSupportFun hK.subset (interior_subset hw') hyK
      rw [real_inner_comm, hdecomp y w'] at hle
      have hlin : g w + ⟪projH y, w' - w⟫ = -⟪y, e₀⟫ + ⟪projH y, w'⟫ := by
        rw [hgw_eq, inner_sub_right]
        ring
      linarith
    obtain ⟨heq₁, hsg₁⟩ := hsubgrad y₁ hy₁
    obtain ⟨heq₂, hsg₂⟩ := hsubgrad y₂ hy₂
    have hp_ne : projH y₁ ≠ projH y₂ := by
      intro hp_eq
      have hye₀_eq : ⟪y₁, e₀⟫ = ⟪y₂, e₀⟫ := by
        rw [hp_eq] at heq₁
        linarith
      have hy₁_rec : y₁ = (projH y₁ : E) + ⟪y₁, e₀⟫ • e₀ := by simp [projH]
      have hy₂_rec : y₂ = (projH y₂ : E) + ⟪y₂, e₀⟫ • e₀ := by simp [projH]
      apply hy_ne
      rw [hy₁_rec, hy₂_rec, hp_eq, hye₀_eq]
    have hwS : w ∈ S := ⟨hwU, projH y₁, projH y₂, hp_ne, hsg₁, hsg₂⟩
    refine ⟨w, hwS, ?_⟩
    dsimp [Φ]
    rw [hw_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, norm_eq_of_mem_sphere u, mul_one,
      smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  rw [← isometry_subtype_coe.dimH_image]
  calc dimH (((↑) : Metric.sphere (0 : E) 1 → E) '' Convex.singularDualDirections C K)
      ≤ dimH (Φ '' S) := dimH_mono himg_sub
    _ ≤ dimH S := hΦ_lip.dimH_image_le S
    _ ≤ ((Module.finrank ℝ H - 1 : ℕ) : ℝ≥0∞) := dimH_multiple_subgradients_le
    _ = ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
        rw [show Module.finrank ℝ H - 1 = Module.finrank ℝ E - 2 by omega]

/-- **Hausdorff dimension bound for all singular dual directions**: when `2 ≤ finrank ℝ E`,
`fullSingularDualDirs C K` has Hausdorff dimension at most `finrank ℝ E - 2`. -/
theorem dimH_fullSingularDualDirs_le {C : ProperCone ℝ E}
    (hsal : ((C : PointedCone ℝ E) : ConvexCone ℝ E).Salient)
    (hint : (interior (C : Set E)).Nonempty)
    (hdim : 2 ≤ Module.finrank ℝ E)
    {K : Set E} (hK : Convex.IsCPseudoCone C K) :
    dimH (fullSingularDualDirs C K) ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
  have : Nontrivial E := nontrivial_of_two_le_finrank hdim
  obtain ⟨e₀, he₀_norm, he₀_intC, hne₀_intP⟩ :=
    Convex.exists_unit_axis_mem_interior_inter_neg_interior_polarCone hsal hint
  let H : Submodule ℝ E := (ℝ ∙ e₀)ᗮ
  have hdimH : Module.finrank ℝ H = Module.finrank ℝ E - 1 := finrank_orthogonal_unit he₀_norm
  let Φ : H → E := fun w ↦ ‖-e₀ + (w : E)‖⁻¹ • (-e₀ + (w : E))
  have hnorm_ge_one : ∀ w : H, 1 ≤ ‖-e₀ + (w : E)‖ := fun w ↦ by
    have horth : ⟪-e₀, (w : E)⟫ = 0 := by
      rw [inner_neg_left, real_inner_comm]
      exact neg_eq_zero.mpr (Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2)
    have hsq : ‖-e₀ + (w : E)‖ ^ 2 = 1 + ‖(w : E)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_neg, he₀_norm, horth]
      ring
    nlinarith [norm_nonneg (-e₀ + (w : E)), sq_nonneg ‖(w : E)‖]
  have hΦ_lip : LipschitzWith 2 Φ := by
    have haff : LipschitzWith 1 (fun w : H ↦ -e₀ + (w : E)) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
        simp
    have hmaps : MapsTo (fun w : H ↦ -e₀ + (w : E)) Set.univ {x : E | 1 ≤ ‖x‖} :=
      fun w _ ↦ hnorm_ge_one w
    have hcomp := lipschitzOnWith_two_norm_inv_smul.comp haff.lipschitzOnWith hmaps
    exact (lipschitzOnWith_univ.mp hcomp).weaken (by norm_num)
  let ψ : H → E := fun w ↦ (-1 : ℝ) • e₀ + (w : E)
  have hψ_eq : ∀ w : H, ψ w = -e₀ + (w : E) := fun w ↦ by simp [ψ]
  have hψ_cont : Continuous ψ := continuous_const.add continuous_subtype_val
  let W : Set H := ψ ⁻¹' (Convex.polarCone C : Set E)
  have hW_closed : IsClosed W := (Convex.polarCone C).isClosed.preimage hψ_cont
  have hW_conv : Convex ℝ W := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change ψ (a • w₁ + b • w₂) ∈ Convex.polarCone C
    have hlin : ψ (a • w₁ + b • w₂) = a • ψ w₁ + b • ψ w₂ := by
      simp only [hψ_eq, Submodule.coe_add, Submodule.coe_smul_of_tower]
      calc -e₀ + (a • (w₁ : E) + b • (w₂ : E))
          = (a + b) • (-e₀) + (a • (w₁ : E) + b • (w₂ : E)) := by rw [hab, one_smul]
        _ = a • (-e₀ + (w₁ : E)) + b • (-e₀ + (w₂ : E)) := by module
    rw [hlin]
    exact (Convex.polarCone C).convex hw₁ hw₂ ha hb hab
  have h0_intW : (0 : H) ∈ interior W := by
    refine interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hψ_cont) ?_
    change ψ 0 ∈ interior (Convex.polarCone C : Set E)
    simpa [hψ_eq] using hne₀_intP
  have hW_bdd : Bornology.IsBounded W := by
    have he₀_intPP : -(-e₀) ∈ interior (Convex.polarCone (Convex.polarCone C) : Set E) := by
      rw [neg_neg, Convex.polarCone_polarCone]; exact he₀_intC
    obtain ⟨c₁, hc₁, hbound⟩ :=
      Convex.exists_pos_mul_norm_le_inner_of_neg_mem_interior_polarCone he₀_intPP
    refine isBounded_iff_forall_norm_le.mpr ⟨1 / c₁, fun w hw ↦ ?_⟩
    have hle := hbound (ψ w) hw
    have horth : ⟪(w : E), -e₀⟫ = 0 := by
      rw [inner_neg_right]
      exact neg_eq_zero.mpr (Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2)
    have hinner : ⟪ψ w, -e₀⟫ = 1 := by
      rw [hψ_eq, inner_add_left, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_self_eq_norm_sq, he₀_norm, horth]
      ring
    rw [hinner] at hle
    have hnw : ‖(w : E)‖ ≤ ‖ψ w‖ := by
      have horth' : ⟪-e₀, (w : E)⟫ = 0 := by rw [real_inner_comm]; exact horth
      have hsq : ‖ψ w‖ ^ 2 = 1 + ‖(w : E)‖ ^ 2 := by
        rw [hψ_eq, norm_add_sq_real, norm_neg, he₀_norm, horth']
        ring
      nlinarith [norm_nonneg (ψ w), norm_nonneg (w : E)]
    change ‖(w : E)‖ ≤ 1 / c₁
    exact hnw.trans ((le_div_iff₀' hc₁).mpr hle)
  have hbd_dim : dimH (frontier W) ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := by
    let HType : Type _ := H
    borelize HType
    obtain ⟨R, hR⟩ := hW_bdd.subset_closedBall (0 : H)
    set R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_max_of_lt_right zero_lt_one
    let AW : ConvexBody H := ⟨W, hW_conv,
      Metric.isCompact_iff_isClosed_bounded.mpr ⟨hW_closed, hW_bdd⟩, ⟨0, interior_subset h0_intW⟩⟩
    let BB : ConvexBody H := ⟨Metric.closedBall (0 : H) R', convex_closedBall 0 R',
      isCompact_closedBall 0 R', ⟨0, Metric.mem_closedBall_self hR'_pos.le⟩⟩
    have hAB : (AW : Set H) ⊆ BB := hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
    have hmono := Convex.euclideanHausdorffMeasure_frontier_mono hAB ⟨0, h0_intW⟩
    have hfr_ball : frontier (BB : Set H) = Metric.sphere (0 : H) R' :=
      frontier_closedBall (0 : H) hR'_pos.ne'
    have hfin_ball : μHE[Module.finrank ℝ H - 1] (Metric.sphere (0 : H) R') < ⊤ := by
      rw [TauCeti.euclideanHausdorffMeasure_sphere (0 : H) hR'_pos]
      exact ENNReal.mul_lt_top
        (ENNReal.mul_lt_top (ENNReal.natCast_ne_top _).lt_top measure_ball_lt_top)
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    have hfin_W : μHE[Module.finrank ℝ H - 1] (frontier W) < ⊤ := by
      calc μHE[Module.finrank ℝ H - 1] (frontier W)
          ≤ μHE[Module.finrank ℝ H - 1] (frontier (BB : Set H)) := hmono
        _ = μHE[Module.finrank ℝ H - 1] (Metric.sphere (0 : H) R') := by rw [hfr_ball]
        _ < ⊤ := hfin_ball
    have hraw_W : μH[(Module.finrank ℝ H - 1 : ℕ)] (frontier W) < ⊤ :=
      MeasureTheory.Measure.euclideanHausdorffMeasure_lt_top_iff.mp hfin_W
    have hd_le := dimH_le_of_hausdorffMeasure_ne_top (d := (Module.finrank ℝ H - 1 : ℕ)) hraw_W.ne
    simpa [show Module.finrank ℝ H - 1 = Module.finrank ℝ E - 2 by omega] using hd_le
  have hbd_sub : ((↑) : Metric.sphere (0 : E) 1 → E) ''
      (fullSingularDualDirs C K \ Convex.omegaDualCone C) ⊆ Φ '' frontier W := by
    rintro _ ⟨u, ⟨hu_full, hu_not_om⟩, rfl⟩
    have huP : u.1 ∈ Convex.polarCone C := sphere_mem_polarCone hu_full.1
    have hu_ne : u.1 ≠ 0 := fun h0 ↦ by have h1 := norm_eq_of_mem_sphere u; simp [h0] at h1
    have he₀u_neg : ⟪e₀, u.1⟫ < 0 := by
      have he₀_intPP : e₀ ∈ interior (Convex.polarCone (Convex.polarCone C) : Set E) := by
        rw [Convex.polarCone_polarCone]; exact he₀_intC
      exact (Convex.interior_polarCone_iff (Convex.polarCone C) e₀).mp he₀_intPP u.1 huP hu_ne
    set c : ℝ := (-⟪e₀, u.1⟫)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (neg_pos.mpr he₀u_neg)
    have horth_w : c • u.1 + e₀ ∈ H := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_add_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, real_inner_comm e₀ u.1]
      dsimp [c]
      rw [inv_neg, neg_mul, inv_mul_cancel₀ he₀u_neg.ne]
      ring
    let w : H := ⟨c • u.1 + e₀, horth_w⟩
    have hw_eq : -e₀ + (w : E) = c • u.1 := by dsimp [w]; abel
    have hψw_fr : ψ w ∈ frontier (Convex.polarCone C : Set E) := by
      rw [hψ_eq, hw_eq]
      refine ⟨subset_closure ((Convex.polarCone C).smul_mem huP hc_pos.le), fun hint_cu ↦ ?_⟩
      apply hu_not_om
      rw [Convex.mem_omegaDualCone]
      have h1 : c⁻¹ • (c • u.1) ∈ interior (Convex.polarCone C : Set E) :=
        interior_maximal
          (by rintro _ ⟨z, hz, rfl⟩
              exact (Convex.polarCone C).smul_mem (interior_subset hz) (inv_pos.mpr hc_pos).le)
          ((Homeomorph.smulOfNeZero c⁻¹ (inv_ne_zero hc_pos.ne')).isOpenMap _ isOpen_interior)
          ⟨c • u.1, hint_cu, rfl⟩
      rwa [inv_smul_smul₀ hc_pos.ne'] at h1
    have hw_frW : w ∈ frontier W := by
      have hfr_slice := Convex.frontier_inter_inner_eq_eq_image (Convex.polarCone C).isClosed
        (Convex.polarCone C).convex he₀_norm (-1) ⟨-e₀, hne₀_intP, by
          rw [inner_neg_left, real_inner_self_eq_norm_sq, he₀_norm]; ring⟩
      have hψw_slice : ψ w ∈ frontier (Convex.polarCone C : Set E) ∩ {x : E | ⟪x, e₀⟫ = -1} := by
        refine ⟨hψw_fr, ?_⟩
        rw [Set.mem_ofPred_eq, hψ_eq, inner_add_left, inner_neg_left, real_inner_self_eq_norm_sq,
          he₀_norm, Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2]
        ring
      rw [hfr_slice] at hψw_slice
      obtain ⟨y, hy_fr, hy_eq⟩ := hψw_slice
      have hwy : y = w := Subtype.ext (by
        have h1 : (-1 : ℝ) • e₀ + (y : E) = (-1 : ℝ) • e₀ + (w : E) := hy_eq
        exact add_left_cancel h1)
      exact hwy ▸ hy_fr
    refine ⟨w, hw_frW, ?_⟩
    dsimp [Φ]
    rw [hw_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, norm_eq_of_mem_sphere u, mul_one,
      smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
  have hsplit : fullSingularDualDirs C K =
      Convex.singularDualDirections C K ∪
        (fullSingularDualDirs C K \ Convex.omegaDualCone C) := by
    rw [← fullSingularDualDirs_inter_omegaDualCone_eq_singularDualDirections hK,
      inter_union_sdiff]
  rw [hsplit, dimH_union]
  refine max_le (dimH_singularDualDirections_le hsal hint hdim hK) ?_
  rw [← isometry_subtype_coe.dimH_image]
  calc dimH (((↑) : Metric.sphere (0 : E) 1 → E) ''
          (fullSingularDualDirs C K \ Convex.omegaDualCone C))
      ≤ dimH (Φ '' frontier W) := dimH_mono hbd_sub
    _ ≤ dimH (frontier W) := hΦ_lip.dimH_image_le (frontier W)
    _ ≤ ((Module.finrank ℝ E - 2 : ℕ) : ℝ≥0∞) := hbd_dim

end SingularDualDirections

/-! ### Section 2: Reverse radial Gauss map $\alpha_K^*$ and boundary witness -/

section ReverseRadialGaussMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The **reverse radial Gauss map** $\alpha_K^* : S_E \to S_E$, normalizing the reverse spherical
image basepoint `Convex.revSphericalImageMap K u` when nonzero and returning `u` off the support
domain. -/
noncomputable def revRadialGaussMap (K : Set E) (u : Metric.sphere (0 : E) 1) :
    Metric.sphere (0 : E) 1 := by
  classical
  exact if hy : Convex.revSphericalImageMap K u ≠ 0 then
    ⟨‖Convex.revSphericalImageMap K u‖⁻¹ • Convex.revSphericalImageMap K u, by
      rw [mem_sphere_zero_iff_norm, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
  else u

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `revRadialGaussMap`. -/
theorem revRadialGaussMap_def (K : Set E) (u : Metric.sphere (0 : E) 1) :
    revRadialGaussMap K u = by
      classical
      exact if hy : Convex.revSphericalImageMap K u ≠ 0 then
        ⟨‖Convex.revSphericalImageMap K u‖⁻¹ • Convex.revSphericalImageMap K u, by
          rw [mem_sphere_zero_iff_norm, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]⟩
      else u := rfl

/-- On `Convex.omegaDualCone C`, `Convex.revSphericalImageMap K u` is nonzero for any
$C$-pseudo-cone `K`. -/
theorem revSphericalImageMap_ne_zero {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C) :
    Convex.revSphericalImageMap K u ≠ 0 := by
  intro h0
  have hmem := Convex.revSphericalImageMap_mem hK hu
  have hyK : Convex.revSphericalImageMap K u ∈ K := by
    have hcl := frontier_subset_closure hmem.1
    rwa [hK.isClosed.closure_eq] at hcl
  exact hK.zero_notMem (h0 ▸ hyK)

/-- On `Convex.omegaDualCone C`, `revRadialGaussMap K u` normalizes
`Convex.revSphericalImageMap K u` directly. -/
theorem coe_revRadialGaussMap_of_mem_omegaDualCone {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C) :
    (revRadialGaussMap K u : E) =
      ‖Convex.revSphericalImageMap K u‖⁻¹ • Convex.revSphericalImageMap K u := by
  have hne := revSphericalImageMap_ne_zero hK hu
  rw [revRadialGaussMap_def]
  split_ifs
  rfl

/-- On `Convex.omegaDualCone C`, `revRadialGaussMap K u` belongs to `Convex.omegaConeSet C K`. -/
theorem revRadialGaussMap_mem_omegaConeSet {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C) :
    revRadialGaussMap K u ∈ Convex.omegaConeSet C K := by
  set y := Convex.revSphericalImageMap K u
  have hy_mem := Convex.revSphericalImageMap_mem hK hu
  have hyK : y ∈ K := by
    have hcl := frontier_subset_closure hy_mem.1
    rwa [hK.isClosed.closure_eq] at hcl
  have hy_ne : y ≠ 0 := revSphericalImageMap_ne_zero hK hu
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  rw [Convex.mem_omegaConeSet, Convex.mem_radialConeDomain,
    coe_revRadialGaussMap_of_mem_omegaDualCone hK hu]
  refine ⟨C.smul_mem (hK.subset hyK) (inv_nonneg.mpr hnorm_pos.le), ‖y‖, hnorm_pos, ?_⟩
  change ‖y‖ • (‖y‖⁻¹ • y) ∈ K
  rwa [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]

/-- When `interior C` is nonempty, `revRadialGaussMap K u` lies in `closure (Convex.omegaCone C)`
for every `u ∈ Convex.omegaDualCone C`. -/
theorem revRadialGaussMap_mem_closure_omegaCone {C : ProperCone ℝ E}
    (hint : (interior (C : Set E)).Nonempty) {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C) :
    revRadialGaussMap K u ∈ closure (Convex.omegaCone C) :=
  Convex.omegaConeSet_subset_closure_omegaCone hint (revRadialGaussMap_mem_omegaConeSet hK hu)

/-- Applying `Convex.pseudoRadialMap K` to `revRadialGaussMap K u` recovers
`Convex.revSphericalImageMap K u`. -/
theorem pseudoRadialMap_revRadialGaussMap_eq {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C) :
    Convex.pseudoRadialMap K (revRadialGaussMap K u) = Convex.revSphericalImageMap K u := by
  set y := Convex.revSphericalImageMap K u
  set v := revRadialGaussMap K u
  have hy_mem := Convex.revSphericalImageMap_mem hK hu
  have hyK : y ∈ K := by
    have hcl := frontier_subset_closure hy_mem.1
    rwa [hK.isClosed.closure_eq] at hcl
  have hy_ne : y ≠ 0 := revSphericalImageMap_ne_zero hK hu
  have hnorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hv_dom : v.1 ∈ Convex.radialConeDomain C K := revRadialGaussMap_mem_omegaConeSet hK hu
  have hv_coe : v.1 = ‖y‖⁻¹ • y := coe_revRadialGaussMap_of_mem_omegaDualCone hK hu
  have hsmul_y : ‖y‖ • v.1 = y := by
    rw [hv_coe, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
  have hrad_le : Convex.pseudoRadialFun K v.1 ≤ ‖y‖ := by
    refine (Convex.smul_mem_iff_pseudoRadialFun_le hK.isPseudoCone hv_dom hnorm_pos).mp ?_
    rwa [hsmul_y]
  have hrad_ge : ‖y‖ ≤ Convex.pseudoRadialFun K v.1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨hr_pos, hr_mem, _⟩ := Convex.exists_smul_eq_pseudoRadialFun hK.isPseudoCone hv_dom
    obtain ⟨w, hw, hy_sup⟩ := hy_mem.2
    rw [mem_singleton_iff] at hw
    have hy_sup_u : ⟪y, u.1⟫ = Convex.pseudoSupportFun K u.1 := hw ▸ hy_sup
    have huy_neg : ⟪u.1, y⟫ < 0 := (Convex.interior_polarCone_iff C u.1).mp hu y
      (hK.subset hyK) hy_ne
    have huv_neg : ⟪u.1, v.1⟫ < 0 := by
      rw [hv_coe, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr hnorm_pos) huy_neg
    have hle_sup : ⟪u.1, Convex.pseudoRadialFun K v.1 • v.1⟫ ≤ Convex.pseudoSupportFun K u.1 :=
      Convex.inner_le_pseudoSupportFun hK.subset (interior_subset hu) hr_mem
    have hy_sup_comm : Convex.pseudoSupportFun K u.1 = ‖y‖ * ⟪u.1, v.1⟫ := by
      calc Convex.pseudoSupportFun K u.1 = ⟪y, u.1⟫ := hy_sup_u.symm
        _ = ⟪u.1, y⟫ := real_inner_comm u.1 y
        _ = ⟪u.1, ‖y‖ • v.1⟫ := congrArg (⟪u.1, ·⟫) hsmul_y.symm
        _ = ‖y‖ * ⟪u.1, v.1⟫ := real_inner_smul_right u.1 v.1 ‖y‖
    rw [real_inner_smul_right, hy_sup_comm] at hle_sup
    have hstrict : ‖y‖ * ⟪u.1, v.1⟫ < Convex.pseudoRadialFun K v.1 * ⟪u.1, v.1⟫ :=
      mul_lt_mul_of_neg_right hlt huv_neg
    linarith
  have hrad_eq : Convex.pseudoRadialFun K v.1 = ‖y‖ := le_antisymm hrad_le hrad_ge
  rw [Convex.pseudoRadialMap_def, hrad_eq, hsmul_y]

/-- On `Convex.omegaDualCone C`, `u.1` is an outer unit normal of `K` at
`Convex.pseudoRadialMap K (revRadialGaussMap K u)`. -/
theorem isPseudoOuterNormal_revRadialGaussMap {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C) :
    Convex.IsPseudoOuterNormal K (Convex.pseudoRadialMap K (revRadialGaussMap K u)) u.1 := by
  rw [pseudoRadialMap_revRadialGaussMap_eq hK hu]
  have hmem := (Convex.mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK
    (Set.singleton_subset_iff.mpr (subset_closure hu))).mp (Convex.revSphericalImageMap_mem hK hu)
  obtain ⟨w, hw, hnor⟩ := hmem
  rw [mem_singleton_iff] at hw
  exact hw ▸ hnor

/-- At a nonsingular dual direction
`u ∈ Convex.omegaDualCone C \ Convex.singularDualDirections C K`, `revRadialGaussMap K u` is the
unique direction `v ∈ Convex.omegaConeSet C K` at whose radial boundary point `u.1` is an outer
unit normal of `K`. -/
theorem eq_revRadialGaussMap_of_isPseudoOuterNormal {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C \ Convex.singularDualDirections C K)
    {v : Metric.sphere (0 : E) 1} (hv : v ∈ Convex.omegaConeSet C K)
    (hnor : Convex.IsPseudoOuterNormal K (Convex.pseudoRadialMap K v) u.1) :
    v = revRadialGaussMap K u := by
  have hrev_mem : Convex.pseudoRadialMap K v ∈ Convex.revSphericalImage K {u} :=
    (Convex.mem_revSphericalImage_iff_exists_isPseudoOuterNormal hK
      (Set.singleton_subset_iff.mpr (subset_closure hu.1))).mpr ⟨u, rfl, hnor⟩
  have heq_map := Convex.eq_revSphericalImageMap_of_mem hK hu hrev_mem
  rw [← pseudoRadialMap_revRadialGaussMap_eq hK hu.1] at heq_map
  exact Convex.pseudoRadialMap_injOn hK.isPseudoCone hv
    (revRadialGaussMap_mem_omegaConeSet hK hu.1) heq_map

/-- **Continuity of the reverse radial Gauss map**: `revRadialGaussMap K` is continuous on
`Convex.omegaDualCone C \ Convex.singularDualDirections C K`. -/
theorem continuousOn_revRadialGaussMap {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) :
    ContinuousOn (revRadialGaussMap K)
      (Convex.omegaDualCone C \ Convex.singularDualDirections C K) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hcont_map := Convex.continuousOn_revSphericalImageMap hK
  have hne : ∀ u ∈ Convex.omegaDualCone C \ Convex.singularDualDirections C K,
      ‖Convex.revSphericalImageMap K u‖ ≠ 0 :=
    fun u hu ↦ norm_ne_zero_iff.mpr (revSphericalImageMap_ne_zero hK hu.1)
  have hcont_val : ContinuousOn
      (fun u : Metric.sphere (0 : E) 1 ↦
        ‖Convex.revSphericalImageMap K u‖⁻¹ • Convex.revSphericalImageMap K u)
      (Convex.omegaDualCone C \ Convex.singularDualDirections C K) :=
    ((continuous_norm.comp_continuousOn hcont_map).inv₀ hne).smul hcont_map
  rw [continuousOn_iff_continuous_domRestrict] at hcont_val
  refine hcont_val.congr fun ⟨u, hu⟩ ↦ ?_
  exact (coe_revRadialGaussMap_of_mem_omegaDualCone hK hu.1).symm

omit [FiniteDimensional ℝ E] in
/-- Scaling a set by `c > 0` scales its reverse spherical image by `c`. -/
theorem revSphericalImage_smul_pos {K : Set E} {c : ℝ} (hc : 0 < c)
    (ω : Set (Metric.sphere (0 : E) 1)) :
    Convex.revSphericalImage (c • K) ω = c • Convex.revSphericalImage K ω := by
  let h : E ≃ₜ E := Homeomorph.smulOfNeZero c hc.ne'
  have hfr : frontier (c • K) = c • frontier K := by
    change frontier (h '' K) = h '' frontier K
    exact (h.image_frontier K).symm
  ext y
  simp only [Convex.mem_revSphericalImage, hfr, mem_smul_set]
  constructor
  · rintro ⟨⟨z, hz_fr, rfl⟩, u, huω, heq⟩
    refine ⟨z, ⟨hz_fr, u, huω, ?_⟩, rfl⟩
    rw [Convex.pseudoSupportFun_set_smul K hc, real_inner_smul_left] at heq
    exact mul_left_cancel₀ hc.ne' heq
  · rintro ⟨z, ⟨hz_fr, u, huω, heq⟩, rfl⟩
    refine ⟨⟨z, hz_fr, rfl⟩, u, huω, ?_⟩
    rw [Convex.pseudoSupportFun_set_smul K hc, real_inner_smul_left, heq]

/-- Scaling a set by `c > 0` leaves `Convex.singularDualDirections` invariant. -/
theorem singularDualDirections_smul_pos {C : ProperCone ℝ E} {K : Set E} {c : ℝ} (hc : 0 < c) :
    Convex.singularDualDirections C (c • K) = Convex.singularDualDirections C K := by
  ext u
  simp only [Convex.mem_singularDualDirections, revSphericalImage_smul_pos hc]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · intro hsub y₁ hy₁ y₂ hy₂
    exact smul_right_injective E hc.ne' (hsub ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, rfl⟩)
  · rintro hsub _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    rw [hsub hy₁ hy₂]

/-- Scaling a $C$-pseudo-cone by `c > 0` leaves `revRadialGaussMap` invariant on
`Convex.omegaDualCone C \ Convex.singularDualDirections C K`. -/
theorem revRadialGaussMap_smul_pos {C : ProperCone ℝ E} {K : Set E}
    (hK : Convex.IsCPseudoCone C K) {c : ℝ} (hc : 0 < c)
    {u : Metric.sphere (0 : E) 1}
    (hu : u ∈ Convex.omegaDualCone C \ Convex.singularDualDirections C K) :
    revRadialGaussMap (c • K) u = revRadialGaussMap K u := by
  have hu_c : u ∈ Convex.omegaDualCone C \ Convex.singularDualDirections C (c • K) := by
    rwa [singularDualDirections_smul_pos hc]
  have hmap_eq : Convex.revSphericalImageMap (c • K) u = c • Convex.revSphericalImageMap K u :=
    (Convex.eq_revSphericalImageMap_of_mem (hK.smul_pos hc) hu_c <| by
      rw [revSphericalImage_smul_pos hc]
      exact ⟨Convex.revSphericalImageMap K u, Convex.revSphericalImageMap_mem hK hu.1, rfl⟩).symm
  apply Subtype.ext
  rw [coe_revRadialGaussMap_of_mem_omegaDualCone (hK.smul_pos hc) hu_c.1,
    coe_revRadialGaussMap_of_mem_omegaDualCone hK hu.1, hmap_eq, norm_smul,
    Real.norm_of_nonneg hc.le, mul_inv, smul_smul]
  have hscalar : c⁻¹ * ‖Convex.revSphericalImageMap K u‖⁻¹ * c =
      ‖Convex.revSphericalImageMap K u‖⁻¹ := by
    field_simp [hc.ne']
  rw [hscalar]

private noncomputable def vecFinTwo (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

@[simp] private lemma vecFinTwo_zero (a b : ℝ) : vecFinTwo a b 0 = a := rfl
@[simp] private lemma vecFinTwo_one (a b : ℝ) : vecFinTwo a b 1 = b := rfl

private lemma norm_vecFinTwo (a b : ℝ) : ‖vecFinTwo a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [vecFinTwo, Real.norm_eq_abs, sq_abs]

private lemma inner_vecFinTwo (z : EuclideanSpace ℝ (Fin 2)) (c d : ℝ) :
    ⟪z, vecFinTwo c d⟫ = z 0 * c + z 1 * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial, show (vecFinTwo c d).ofLp 0 = c from rfl,
    show (vecFinTwo c d).ofLp 1 = d from rfl]
  ring

/-- **Boundary normal basepoint counterexample on `EuclideanSpace ℝ (Fin 2)`**: for the nonnegative
quadrant `C = Convex.nonnegQuadrantFinTwo` and the truncated quadrant
`K = Convex.truncatedQuadrantFinTwo`, the dual direction `u = (-4/5, -3/5)` belongs to
`Convex.omegaDualCone C \ Convex.singularDualDirections C K` and has unique reverse spherical image
`{(0, 1)}`, so `Convex.revSphericalImageMap K u ∉ interior C` and
`revRadialGaussMap K u ∉ Convex.omegaCone C` (while lying in `closure (Convex.omegaCone C)`). -/
theorem exists_nonsingular_revRadialGaussMap_notMem_omegaCone :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      u ∈ Convex.omegaDualCone Convex.nonnegQuadrantFinTwo \
        Convex.singularDualDirections Convex.nonnegQuadrantFinTwo Convex.truncatedQuadrantFinTwo ∧
      Convex.revSphericalImage Convex.truncatedQuadrantFinTwo {u} =
        {(EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]} ∧
      Convex.revSphericalImageMap Convex.truncatedQuadrantFinTwo u ∉
        interior (Convex.nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) ∧
      revRadialGaussMap Convex.truncatedQuadrantFinTwo u ∉
        Convex.omegaCone Convex.nonnegQuadrantFinTwo ∧
      revRadialGaussMap Convex.truncatedQuadrantFinTwo u ∈
        closure (Convex.omegaCone Convex.nonnegQuadrantFinTwo) := by
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨vecFinTwo (-4 / 5) (-3 / 5), by
      rw [mem_sphere_zero_iff_norm, norm_vecFinTwo]; norm_num⟩
  let y₀ : EuclideanSpace ℝ (Fin 2) := vecFinTwo 0 1
  have hu_om : u ∈ Convex.omegaDualCone Convex.nonnegQuadrantFinTwo := by
    rw [Convex.mem_omegaDualCone, Convex.interior_polarCone_iff]
    intro y hy hy0
    rw [Convex.mem_nonnegQuadrantFinTwo] at hy
    rw [real_inner_comm]
    change ⟪y, vecFinTwo (-4 / 5) (-3 / 5)⟫ < 0
    rw [inner_vecFinTwo]
    have hy_pos : 0 < y 0 ∨ 0 < y 1 := by
      by_contra hnot
      push Not at hnot
      apply hy0
      ext i; fin_cases i <;> simp <;> linarith [hnot.1, hnot.2, hy.1, hy.2]
    rcases hy_pos with h0 | h1 <;> linarith [hy.1, hy.2]
  have hy₀_K : y₀ ∈ Convex.truncatedQuadrantFinTwo := by
    rw [Convex.mem_truncatedQuadrantFinTwo]
    simp [y₀]
  have hy₀_not_intK : y₀ ∉ interior Convex.truncatedQuadrantFinTwo := by
    intro hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hmem : vecFinTwo (-r / 2) 1 ∈ Convex.truncatedQuadrantFinTwo :=
      interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : vecFinTwo (-r / 2) 1 - y₀ = vecFinTwo (-r / 2) 0 := by
          ext i; fin_cases i <;> simp [vecFinTwo, y₀]
        rw [hdiff, norm_vecFinTwo]
        have hsq : (-r / 2) ^ 2 + 0 ^ 2 = (r / 2) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (half_pos hr).le]
        exact half_lt_self hr
    rw [Convex.mem_truncatedQuadrantFinTwo] at hmem
    have h0 : 0 ≤ -r / 2 := hmem.1
    linarith
  have hy₀_fr : y₀ ∈ frontier Convex.truncatedQuadrantFinTwo :=
    ⟨subset_closure hy₀_K, hy₀_not_intK⟩
  have hsup : Convex.pseudoSupportFun Convex.truncatedQuadrantFinTwo u.1 = -3 / 5 := by
    refine le_antisymm ?_ ?_
    · rw [Convex.pseudoSupportFun_le_iff Convex.isCPseudoCone_truncatedQuadrantFinTwo.nonempty
        Convex.isCPseudoCone_truncatedQuadrantFinTwo.subset (interior_subset hu_om)]
      intro z hz
      rw [Convex.mem_truncatedQuadrantFinTwo] at hz
      rw [real_inner_comm]
      change ⟪z, vecFinTwo (-4 / 5) (-3 / 5)⟫ ≤ -3 / 5
      rw [inner_vecFinTwo]
      linarith [hz.1, hz.2.1, hz.2.2]
    · have hle := Convex.inner_le_pseudoSupportFun
        Convex.isCPseudoCone_truncatedQuadrantFinTwo.subset (interior_subset hu_om) hy₀_K
      rw [real_inner_comm] at hle
      change ⟪y₀, vecFinTwo (-4 / 5) (-3 / 5)⟫ ≤ _ at hle
      rw [inner_vecFinTwo] at hle
      simp [y₀] at hle
      linarith
  have hrev_eq : Convex.revSphericalImage Convex.truncatedQuadrantFinTwo {u} = {y₀} := by
    ext z
    simp only [Convex.mem_revSphericalImage, mem_singleton_iff]
    constructor
    · rintro ⟨hz_fr, w, rfl, hz_eq⟩
      have hzK : z ∈ Convex.truncatedQuadrantFinTwo :=
        Convex.isCPseudoCone_truncatedQuadrantFinTwo.isClosed.closure_eq ▸
          frontier_subset_closure hz_fr
      rw [Convex.mem_truncatedQuadrantFinTwo] at hzK
      change ⟪z, vecFinTwo (-4 / 5) (-3 / 5)⟫ = _ at hz_eq
      rw [inner_vecFinTwo, hsup] at hz_eq
      have hz0 : z 0 = 0 := by linarith [hzK.1, hzK.2.1, hzK.2.2]
      have hz1 : z 1 = 1 := by linarith [hzK.1, hzK.2.1, hzK.2.2, hz0]
      ext i; fin_cases i <;> simp [y₀, vecFinTwo, hz0, hz1]
    · rintro rfl
      refine ⟨hy₀_fr, u, rfl, ?_⟩
      change ⟪y₀, vecFinTwo (-4 / 5) (-3 / 5)⟫ = _
      rw [inner_vecFinTwo, hsup]
      simp [y₀]
  have hu_nonsing : u ∈ Convex.omegaDualCone Convex.nonnegQuadrantFinTwo \
      Convex.singularDualDirections Convex.nonnegQuadrantFinTwo Convex.truncatedQuadrantFinTwo := by
    refine ⟨hu_om, ?_⟩
    rw [Convex.mem_singularDualDirections, hrev_eq]
    intro ⟨_, hnot⟩
    exact hnot subsingleton_singleton
  have hmap_eq : Convex.revSphericalImageMap Convex.truncatedQuadrantFinTwo u = y₀ := by
    have hmem := Convex.revSphericalImageMap_mem Convex.isCPseudoCone_truncatedQuadrantFinTwo hu_om
    rwa [hrev_eq, mem_singleton_iff] at hmem
  have hy₀_not_intC : y₀ ∉
      interior (Convex.nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint)
    have hmem : vecFinTwo (-r / 2) 1 ∈
        (Convex.nonnegQuadrantFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
      interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : vecFinTwo (-r / 2) 1 - y₀ = vecFinTwo (-r / 2) 0 := by
          ext i; fin_cases i <;> simp [vecFinTwo, y₀]
        rw [hdiff, norm_vecFinTwo]
        have hsq : (-r / 2) ^ 2 + 0 ^ 2 = (r / 2) ^ 2 := by ring
        rw [hsq, Real.sqrt_sq (half_pos hr).le]
        exact half_lt_self hr
    have h0 : 0 ≤ -r / 2 := (Convex.mem_nonnegQuadrantFinTwo.mp hmem).1
    linarith
  have hnorm_y₀ : ‖y₀‖ = 1 := by
    rw [norm_vecFinTwo]; norm_num
  have hgauss_coe : (revRadialGaussMap Convex.truncatedQuadrantFinTwo u :
      EuclideanSpace ℝ (Fin 2)) = y₀ := by
    rw [coe_revRadialGaussMap_of_mem_omegaDualCone Convex.isCPseudoCone_truncatedQuadrantFinTwo
      hu_om, hmap_eq, hnorm_y₀, inv_one, one_smul]
  refine ⟨u, hu_nonsing, hrev_eq, hmap_eq ▸ hy₀_not_intC, ?_,
    revRadialGaussMap_mem_closure_omegaCone Convex.interior_nonnegQuadrantFinTwo_nonempty
      Convex.isCPseudoCone_truncatedQuadrantFinTwo hu_om⟩
  rw [Convex.mem_omegaCone, hgauss_coe]
  exact hy₀_not_intC

end ReverseRadialGaussMap

end Papers.arxiv_2503_10449
