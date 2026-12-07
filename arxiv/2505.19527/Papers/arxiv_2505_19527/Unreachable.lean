module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Djameleddine Belgoumri, Mohamed
   Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal, "Rolling Ball Optimizer: Learning by
   ironing out loss landscape wrinkles", arXiv:2505.19527 (v3),
   https://arxiv.org/abs/2505.19527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2505_19527.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Unreachable Points, Sharp Minima, and Openness for RBO

This module formalizes the unreachability theory of the Rolling Ball Optimizer (RBO) in
`arXiv:2505.19527v3` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsUnreachable`: `ρ`-unreachability of a point `p ∈ ℝ^(d + 1)` with respect to `f : ℝ^d → ℝ`,
  characterized via both norms and disjointness of `Metric.sphere p ρ` from
  `epigraph f \ Metric.thickening ρ (graph f)`.
- `not_sphere_subset_thickening_parabola`: explicit witness on `f θ = ‖θ‖ ^ 2`, `p = 0`, `ρ = 1`
  showing that `0` is `1`-unreachable even though `graphPt 1 0 (-1) ∈ Metric.sphere 0 1` lies
  outside `Metric.thickening 1 (graph f)`.
- `unreachable_sharp_minima`, `unreachable_sharp_minima_at`: at a local minimum `θ₀` of a `C²`
  function `f` with positive Hessian operator norm `σ = ‖TauCeti.hessianOperator f θ₀‖`, the
  graph point `(θ₀, f θ₀)` is `ρ`-unreachable for every `ρ > 1 / σ`.
- `sharpness_quadratic_witness`, `sharpness_quadratic_witness_twoD`: sharpness and non-vacuity
  witnesses on `f θ = (1 / 2) * ‖θ‖ ^ 2` in dimensions `d = 1` and `d = 2`.
- `isOpen_unreachable`, `isOpen_unreachable_graph`, `open_unreachables`,
  `parabola_unreachable_open_nhd_witness`: openness of the set of `ρ`-unreachable points in
  `graph f` together with explicit non-degenerate witnesses.

## Source correspondence

- `analysis.tex`: `\label{sub:analysis:unreachables}`,
  `\label{def:unreachable}`, `\label{prop:unreachable-minima}`, `\label{lemma:open-unreachables}`.
- `proofs.tex`: proofs of `\label{prop:unreachable-minima}` and
  `\label{lemma:open-unreachables}`, and `\label{fig:unreachable-sharp}`.
-/

public section

namespace Papers.arxiv_2505_19527

open Filter Metric Set Topology
open scoped InnerProductSpace

section UnreachableDefinitions

variable {d : ℕ}

/-- A point `p ∈ ℝ^(d + 1)` is `ρ`-unreachable with respect to `f : ℝ^d → ℝ` if every ball of
radius `ρ` centered at `c ∈ epigraph f` with `p` on its boundary contains a point of `graph f`
strictly in its interior. -/
def IsUnreachable (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : Prop :=
  ∀ c ∈ epigraph f, dist c p = ρ → ∃ q ∈ graph f, dist c q < ρ

/-- Definitional unfolding of `IsUnreachable`. -/
theorem isUnreachable_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ) :
    IsUnreachable f ρ =
      fun p ↦ ∀ c ∈ epigraph f, dist c p = ρ → ∃ q ∈ graph f, dist c q < ρ := by
  ext p
  rfl

/-- Pointwise characterization of `IsUnreachable`. -/
@[simp, grind =]
theorem isUnreachable_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {p : EuclideanSpace ℝ (Fin (d + 1))} :
    IsUnreachable f ρ p ↔
      ∀ c ∈ epigraph f, dist c p = ρ → ∃ q ∈ graph f, dist c q < ρ :=
  Iff.rfl

/-- Norm formulation of `IsUnreachable`: every center `c ∈ epigraph f` at distance `‖c - p‖ = ρ`
satisfies `‖c - q‖ < ρ` for some `q ∈ graph f`. -/
theorem isUnreachable_iff_norm {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ}
    {p : EuclideanSpace ℝ (Fin (d + 1))} :
    IsUnreachable f ρ p ↔
      ∀ c ∈ epigraph f, ‖c - p‖ = ρ → ∃ q ∈ graph f, ‖c - q‖ < ρ := by
  simp only [isUnreachable_iff, dist_eq_norm]

/-- Equivalent set-disjointness formulation of `IsUnreachable`: `p` is `ρ`-unreachable if and
only if the sphere `Metric.sphere p ρ` is disjoint from
`epigraph f \ Metric.thickening ρ (graph f)`. -/
theorem isUnreachable_iff_disjoint_sphere_epigraph_diff_thickening
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ} {p : EuclideanSpace ℝ (Fin (d + 1))} :
    IsUnreachable f ρ p ↔
      Disjoint (Metric.sphere p ρ) (epigraph f \ Metric.thickening ρ (graph f)) := by
  rw [isUnreachable_iff, Set.disjoint_left]
  simp only [Metric.mem_sphere, Set.mem_sdiff, Metric.mem_thickening_iff, not_and, not_not]
  constructor
  · intro h c hcp hcepi
    exact h c hcepi hcp
  · intro h c hcepi hcp
    exact h hcp hcepi

/-- Counterexample showing that `IsUnreachable f ρ p` does not require the full sphere
`Metric.sphere p ρ` to be contained in `Metric.thickening ρ (graph f)`: for `d = 1`,
`f θ = ‖θ‖ ^ 2`, `ρ = 1`, and `p = 0 ∈ graph f`, the point `0` is `1`-unreachable, yet
`graphPt 1 0 (-1)` lies on `Metric.sphere 0 1` and outside `Metric.thickening 1 (graph f)`. -/
theorem not_sphere_subset_thickening_parabola :
    IsUnreachable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2) 1 0 ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ graph (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2) ∧
      graphPt 1 0 (-1) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      graphPt 1 0 (-1) ∉
        Metric.thickening 1 (graph (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2)) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ ‖θ‖ ^ 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isUnreachable_iff]
    intro c hc hdist
    have hc_eq : c = graphPt 1 (paramProj 1 c) (heightProj 1 c) :=
      (graphPt_paramProj_heightProj c).symm
    have hepi : ‖paramProj 1 c‖ ^ 2 ≤ heightProj 1 c := mem_epigraph_iff.mp hc
    have hsq : ‖paramProj 1 c‖ ^ 2 + heightProj 1 c ^ 2 = 1 := by
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = graphPt 1 0 0 := graphPt_zero.symm
      have hd : dist c (graphPt 1 0 0) ^ 2 = 1 := by
        rw [← h0, hdist, one_pow]
      rw [hc_eq, dist_sq_graphPt, dist_zero_right, sub_zero] at hd
      exact hd
    by_cases hθ : paramProj 1 c = 0
    · have hy_sq : heightProj 1 c ^ 2 = 1 := by
        rw [hθ, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        exact hsq
      have hy_nn : 0 ≤ heightProj 1 c := by
        have hsq_nn : 0 ≤ ‖paramProj 1 c‖ ^ 2 := sq_nonneg _
        linarith
      have hy_one : heightProj 1 c = 1 := by nlinarith
      let θ' : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
      have hθ'_norm : ‖θ'‖ = (1 / 2 : ℝ) := by
        have hsq' : ‖θ'‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [θ', PiLp.single_apply]
        nlinarith [norm_nonneg θ']
      refine ⟨graphPt 1 θ' (f θ'), graphPt_self_mem_graph f θ', ?_⟩
      have hd_sq : dist c (graphPt 1 θ' (f θ')) ^ 2 < 1 ^ 2 := by
        rw [hc_eq, hθ, hy_one, dist_sq_graphPt, dist_zero_left, hθ'_norm]
        simp only [f, hθ'_norm]
        norm_num
      nlinarith [dist_nonneg (x := c) (y := graphPt 1 θ' (f θ'))]
    · have hθ_pos : 0 < ‖paramProj 1 c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hθ)
      have hy_le : heightProj 1 c ≤ 1 := by
        have h1 : heightProj 1 c ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖paramProj 1 c‖]
        nlinarith
      have hdiff_nn : 0 ≤ heightProj 1 c - ‖paramProj 1 c‖ ^ 2 := sub_nonneg.mpr hepi
      have hdiff_lt : heightProj 1 c - ‖paramProj 1 c‖ ^ 2 < 1 := by linarith
      refine ⟨graphPt 1 (paramProj 1 c) (f (paramProj 1 c)),
        graphPt_self_mem_graph f (paramProj 1 c), ?_⟩
      have hd_sq : dist c (graphPt 1 (paramProj 1 c) (f (paramProj 1 c))) ^ 2 < 1 ^ 2 := by
        have hdist_eq :
            dist c (graphPt 1 (paramProj 1 c) (f (paramProj 1 c))) ^ 2 =
              dist (paramProj 1 c) (paramProj 1 c) ^ 2 +
                (heightProj 1 c - f (paramProj 1 c)) ^ 2 := by
          conv_lhs => arg 1; arg 1; rw [hc_eq]
          exact dist_sq_graphPt _ _ _ _
        rw [hdist_eq, dist_self, zero_pow two_ne_zero, zero_add]
        dsimp only [f]
        nlinarith
      nlinarith [dist_nonneg (x := c) (y := graphPt 1 (paramProj 1 c) (f (paramProj 1 c)))]
  · simp
  · rw [Metric.mem_sphere, dist_zero_right, norm_graphPt_zero]
    norm_num
  · rw [Metric.mem_thickening_iff]
    rintro ⟨q, hq, hdist⟩
    have hq_eq : q = graphPt 1 (paramProj 1 q) (f (paramProj 1 q)) := by
      conv_lhs => rw [← graphPt_paramProj_heightProj q, mem_graph_iff.mp hq]
    have hd_sq : dist (graphPt 1 (0 : EuclideanSpace ℝ (Fin 1)) (-1)) q ^ 2 < 1 ^ 2 := by
      nlinarith [dist_nonneg (x := graphPt 1 (0 : EuclideanSpace ℝ (Fin 1)) (-1)) (y := q)]
    rw [hq_eq, dist_sq_graphPt, dist_zero_left] at hd_sq
    simp only [f] at hd_sq
    have hsq_nn : 0 ≤ ‖paramProj 1 q‖ ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg (‖paramProj 1 q‖ ^ 2)]

end UnreachableDefinitions

section UnreachableSharpMinima

variable {d : ℕ}

/-- At a local minimum `θ₀` of a function `f` that is `C²` at `θ₀`, the Hessian operator is
positive semidefinite: `0 ≤ ⟪TauCeti.hessianOperator f θ₀ v, v⟫_ℝ` for all `v`. -/
theorem hessianOperator_inner_nonneg_of_isLocalMin {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f θ₀) (hmin : IsLocalMin f θ₀)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ⟪TauCeti.hessianOperator f θ₀ v, v⟫_ℝ := by
  rw [TauCeti.inner_hessianOperator_left]
  exact TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
    ((hf.eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)) hmin v

/-- At a local minimum `θ₀` of a `C²` function `f` with `σ = ‖TauCeti.hessianOperator f θ₀‖ > 0`,
there exists a unit vector `u` realizing `⟪TauCeti.hessianOperator f θ₀ u, u⟫_ℝ = σ`. -/
theorem exists_unit_hessianOperator_inner_eq_norm {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f θ₀) (hmin : IsLocalMin f θ₀)
    (hσ : 0 < ‖TauCeti.hessianOperator f θ₀‖) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      ⟪TauCeti.hessianOperator f θ₀ u, u⟫_ℝ = ‖TauCeti.hessianOperator f θ₀‖ := by
  let H := TauCeti.hessianOperator f θ₀
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hH0 : H = 0 := ContinuousLinearMap.ext fun x ↦ Subsingleton.elim _ _
    simp [H, hH0] at hσ
  have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hsphere_cpt : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_sphere 0 1
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ⟪H v, v⟫_ℝ :=
    H.continuous.inner continuous_id
  obtain ⟨u, hu_mem, hu_max⟩ := hsphere_cpt.exists_isMaxOn hsphere_ne hcont.continuousOn
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_mem
  have hsymm : H.IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hf.isSelfAdjoint_hessianOperator
  have hray_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ H.rayleighQuotient x := by
    intro x
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
    exact div_nonneg (hessianOperator_inner_nonneg_of_isLocalMin hf hmin x) (sq_nonneg _)
  have hray_le : ∀ x : EuclideanSpace ℝ (Fin d), |H.rayleighQuotient x| ≤ ⟪H u, u⟫_ℝ := by
    intro x
    rw [abs_of_nonneg (hray_nonneg x)]
    by_cases hx : x = 0
    · rw [hx, ContinuousLinearMap.rayleighQuotient_apply_zero]
      exact hessianOperator_inner_nonneg_of_isLocalMin hf hmin u
    · have hnormx : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
      have hunit_mem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [norm_smul, hx]
      have hray_eq : H.rayleighQuotient x = ⟪H (‖x‖⁻¹ • x), ‖x‖⁻¹ • x⟫_ℝ := by
        rw [← H.rayleigh_smul x hnormx]
        simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
          norm_smul, hx]
      rw [hray_eq]
      exact hu_max hunit_mem
  have hnorm_le : ‖H‖ ≤ ⟪H u, u⟫_ℝ := by
    rw [H.norm_eq_iSup_rayleighQuotient hsymm]
    exact ciSup_le hray_le
  have hinner_le : ⟪H u, u⟫_ℝ ≤ ‖H‖ := by
    have hray_u : H.rayleighQuotient u = ⟪H u, u⟫_ℝ := by
      simp [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        hu_norm]
    have habs : |H.rayleighQuotient u| = ⟪H u, u⟫_ℝ := by
      rw [abs_of_nonneg (hray_nonneg u), hray_u]
    rw [← habs]
    exact H.rayleighQuotient_le_norm u
  exact ⟨u, hu_norm, le_antisymm hinner_le hnorm_le⟩

/-- If `f` is `C²` at a local minimum `θ₀` with positive sharpness
`σ = ‖TauCeti.hessianOperator f θ₀‖ > 0`, then `(θ₀, f θ₀)` is `ρ`-unreachable for every
`ρ > 1 / σ`. -/
theorem unreachable_sharp_minima_at {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f θ₀) (hmin : IsLocalMin f θ₀)
    (hσ : 0 < ‖TauCeti.hessianOperator f θ₀‖) {ρ : ℝ}
    (hρ : 1 / ‖TauCeti.hessianOperator f θ₀‖ < ρ) :
    IsUnreachable f ρ (graphPt d θ₀ (f θ₀)) := by
  have hρ_pos : 0 < ρ := lt_trans (one_div_pos.mpr hσ) hρ
  have hρσ : 1 < ρ * ‖TauCeti.hessianOperator f θ₀‖ := by
    rwa [div_lt_iff₀ hσ] at hρ
  have hf' : fderiv ℝ f θ₀ = 0 := hmin.fderiv_eq_zero
  have hf_diff : DifferentiableAt ℝ f θ₀ := hf.differentiableAt (by norm_num)
  rw [isUnreachable_iff]
  intro c hc hdist
  have hc_eq : c = graphPt d (paramProj d c) (heightProj d c) :=
    (graphPt_paramProj_heightProj c).symm
  have hepi : f (paramProj d c) ≤ heightProj d c := mem_epigraph_iff.mp hc
  have hdist_sq : dist (paramProj d c) θ₀ ^ 2 + (heightProj d c - f θ₀) ^ 2 = ρ ^ 2 := by
    have hd : dist c (graphPt d θ₀ (f θ₀)) ^ 2 = ρ ^ 2 := by rw [hdist]
    rw [hc_eq, dist_sq_graphPt] at hd
    exact hd
  by_cases hθ : paramProj d c = θ₀
  · have hy_sq : (heightProj d c - f θ₀) ^ 2 = ρ ^ 2 := by
      simpa [hθ] using hdist_sq
    have hy_nn : 0 ≤ heightProj d c - f θ₀ := by
      rw [hθ] at hepi
      exact sub_nonneg.mpr hepi
    have hy_eq : heightProj d c = f θ₀ + ρ := by nlinarith
    obtain ⟨u, hu_norm, hu_inner⟩ := exists_unit_hessianOperator_inner_eq_norm hf hmin hσ
    let g₁ : ℝ → ℝ := fun t ↦ f (θ₀ + t • u)
    let h : ℝ → ℝ := fun t ↦ f θ₀ + ρ - g₁ t
    let ψ : ℝ → ℝ := fun t ↦ t ^ 2 + h t ^ 2
    have hf_at : ContDiffAt ℝ 2 f (θ₀ + (0 : ℝ) • u) := by simpa using hf
    have hg₁_cd : ContDiffAt ℝ 2 g₁ 0 :=
      hf_at.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))
    have hh_cd : ContDiffAt ℝ 2 h 0 :=
      (contDiffAt_const (c := f θ₀ + ρ)).sub hg₁_cd
    have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add θ₀
    have hg₁_deriv : HasDerivAt g₁ 0 0 := by
      have h0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (θ₀ + (0 : ℝ) • u) := by
        simpa [hf'] using hf_diff.hasFDerivAt
      have hc0 := h0.comp_hasDerivAt 0 hline
      simp only [zero_apply] at hc0
      exact hc0
    have hh_deriv : HasDerivAt h 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (f θ₀ + ρ)).fun_sub hg₁_deriv
    have hψ_deriv : HasDerivAt ψ 0 0 := by
      have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
        simpa using hasDerivAt_pow 2 (0 : ℝ)
      have hh2 : HasDerivAt (fun t : ℝ ↦ h t ^ 2) 0 0 := by
        simpa using hh_deriv.fun_pow 2
      simpa using ht2.fun_add hh2
    have hψ_cd : ContDiffAt ℝ 2 ψ 0 :=
      (contDiffAt_id.pow 2).add (hh_cd.pow 2)
    have hg₁_d2 : iteratedDeriv 2 g₁ 0 = ‖TauCeti.hessianOperator f θ₀‖ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd2 := hf_at.deriv_deriv_comp_add_smul
      simp only [zero_smul, add_zero] at hd2
      rw [hd2, ← TauCeti.inner_hessianOperator_left, hu_inner]
    have hh_d2 : iteratedDeriv 2 h 0 = -‖TauCeti.hessianOperator f θ₀‖ := by
      have heq : h = (fun _ ↦ f θ₀ + ρ) - g₁ := rfl
      rw [heq, iteratedDeriv_sub contDiffAt_const hg₁_cd, iteratedDeriv_const]
      simp [hg₁_d2]
    have hh2_d2 :
        iteratedDeriv 2 (fun t : ℝ ↦ h t ^ 2) 0 =
          -2 * ρ * ‖TauCeti.hessianOperator f θ₀‖ := by
      have hcomp : (fun t : ℝ ↦ h t ^ 2) = (fun y : ℝ ↦ y ^ 2) ∘ h := rfl
      rw [hcomp, TauCeti.iteratedDeriv_two_comp (by fun_prop) hh_cd]
      have hh0 : h 0 = ρ := by simp [h, g₁]
      rw [hh_deriv.deriv, map_zero, zero_add, hh0, hh_d2]
      have hd := (hasDerivAt_pow 2 ρ).hasFDerivAt.fderiv
      rw [hd, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have ht2_d2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 2) 0 = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := by
        ext t
        simp
      change deriv (deriv (fun t : ℝ ↦ t ^ 2)) 0 = 2
      rw [hd1]
      simp
    have hψ_d2 : deriv (deriv ψ) 0 < 0 := by
      have hψ_eq : deriv (deriv ψ) 0 = iteratedDeriv 2 ψ 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hadd : ψ = (fun t : ℝ ↦ t ^ 2) + (fun t : ℝ ↦ h t ^ 2) := rfl
      have ht2_cd : ContDiffAt ℝ 2 (fun t : ℝ ↦ t ^ 2) 0 := contDiffAt_id.pow 2
      rw [hψ_eq, hadd, iteratedDeriv_add ht2_cd (hh_cd.pow 2), ht2_d2, hh2_d2]
      linarith
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ψ t < ψ 0 :=
      TauCeti.eventually_gt_of_deriv_deriv_neg hψ_d2 hψ_deriv.deriv hψ_cd.continuousAt
    obtain ⟨t, ht_lt⟩ := hev.exists
    have hψ0 : ψ 0 = ρ ^ 2 := by simp [ψ, h, g₁]
    refine ⟨graphPt d (θ₀ + t • u) (f (θ₀ + t • u)),
      graphPt_self_mem_graph f (θ₀ + t • u), ?_⟩
    have hd_sq : dist c (graphPt d (θ₀ + t • u) (f (θ₀ + t • u))) ^ 2 = ψ t := by
      rw [hc_eq, hθ, hy_eq, dist_sq_graphPt]
      have hθ_dist : dist θ₀ (θ₀ + t • u) ^ 2 = t ^ 2 := by
        rw [dist_eq_norm, show θ₀ - (θ₀ + t • u) = (-t) • u by module, norm_smul, hu_norm,
          mul_one, Real.norm_eq_abs, abs_neg, sq_abs]
      rw [hθ_dist]
    have hd_lt_sq : dist c (graphPt d (θ₀ + t • u) (f (θ₀ + t • u))) ^ 2 < ρ ^ 2 := by
      rw [hd_sq, ← hψ0]
      exact ht_lt
    nlinarith [dist_nonneg (x := c) (y := graphPt d (θ₀ + t • u) (f (θ₀ + t • u)))]
  · let v : EuclideanSpace ℝ (Fin d) := paramProj d c - θ₀
    let γ : ℝ → ℝ := fun t ↦ dist c (graphPt d (θ₀ + t • v) (f (θ₀ + t • v))) ^ 2
    have hγ_eq :
        ∀ t : ℝ, γ t = (1 - t) ^ 2 * ‖v‖ ^ 2 + (heightProj d c - f (θ₀ + t • v)) ^ 2 := by
      intro t
      dsimp only [γ]
      conv_lhs => rw [hc_eq, dist_sq_graphPt]
      have hsub : paramProj d c - (θ₀ + t • v) = (1 - t) • v := by
        simp only [v]
        module
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hγ_deriv : HasDerivAt γ (-2 * ‖v‖ ^ 2) 0 := by
      have heq : γ = fun t ↦ (1 - t) ^ 2 * ‖v‖ ^ 2 + (heightProj d c - f (θ₀ + t • v)) ^ 2 :=
        funext hγ_eq
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 * ‖v‖ ^ 2) (-2 * ‖v‖ ^ 2) 0 := by
        have hbase : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) 1).fun_sub (hasDerivAt_id 0)
        simpa using (hbase.fun_pow 2).mul_const (‖v‖ ^ 2)
      have hline : HasDerivAt (fun t : ℝ ↦ θ₀ + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ₀
      have hf0 : HasDerivAt (fun t : ℝ ↦ f (θ₀ + t • v)) 0 0 := by
        have h0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (θ₀ + (0 : ℝ) • v) := by
          simpa [hf'] using hf_diff.hasFDerivAt
        have hc0 := h0.comp_hasDerivAt 0 hline
        simp only [zero_apply] at hc0
        exact hc0
      have h2 : HasDerivAt (fun t : ℝ ↦ (heightProj d c - f (θ₀ + t • v)) ^ 2) 0 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) (heightProj d c)).fun_sub hf0).fun_pow 2
      simpa using h1.fun_add h2
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hθ))
    have htend : Tendsto (fun t : ℝ ↦ (γ t - γ 0) / t) (𝓝[>] 0) (𝓝 (-2 * ‖v‖ ^ 2)) := by
      have ht := hasDerivAt_iff_tendsto_slope.mp hγ_deriv
      have hslope : (fun t : ℝ ↦ (γ t - γ 0) / t) = slope γ 0 := by
        ext t
        rw [slope_def_field, sub_zero]
      rw [hslope]
      exact ht.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
    have hlt_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ (γ t - γ 0) / t < 0 :=
      eventually_mem_nhdsWithin.and (htend.eventually (gt_mem_nhds (by linarith)))
    obtain ⟨t, ht_pos, hslope_lt⟩ := hlt_ev.exists
    have hγ_lt : γ t < γ 0 := by
      have := mul_neg_of_neg_of_pos hslope_lt ht_pos
      rw [div_mul_cancel₀ _ ht_pos.ne'] at this
      linarith
    have hγ0 : γ 0 = ρ ^ 2 := by
      simp only [γ, zero_smul, add_zero, hdist]
    refine ⟨graphPt d (θ₀ + t • v) (f (θ₀ + t • v)),
      graphPt_self_mem_graph f (θ₀ + t • v), ?_⟩
    have hd_sq : dist c (graphPt d (θ₀ + t • v) (f (θ₀ + t • v))) ^ 2 < ρ ^ 2 := by
      simpa [γ, hγ0] using hγ_lt
    nlinarith [dist_nonneg (x := c) (y := graphPt d (θ₀ + t • v) (f (θ₀ + t • v)))]

/-- Unreachable sharp minima: for a `C²` function `f : ℝ^d → ℝ`, a local minimum `θ₀` with
positive sharpness `σ = ‖TauCeti.hessianOperator f θ₀‖ > 0`, and every radius `ρ > 1 / σ`, the
graph point `(θ₀, f θ₀)` is `ρ`-unreachable. -/
theorem unreachable_sharp_minima {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f)
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hmin : IsLocalMin f θ₀)
    (hσ : 0 < ‖TauCeti.hessianOperator f θ₀‖) {ρ : ℝ}
    (hρ : 1 / ‖TauCeti.hessianOperator f θ₀‖ < ρ) :
    IsUnreachable f ρ (graphPt d θ₀ (f θ₀)) :=
  unreachable_sharp_minima_at hf.contDiffAt hmin hσ hρ

private theorem hessianOperator_half_norm_sq {d : ℕ} :
    TauCeti.hessianOperator (fun θ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) 0 =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  have hf_fderiv : fderiv ℝ f = innerSL ℝ := by
    funext θ
    apply ContinuousLinearMap.ext
    intro v
    have hfd : HasFDerivAt f (innerSL ℝ θ) θ := by
      have h0 := (hasStrictFDerivAt_norm_sq θ).hasFDerivAt.const_mul (1 / 2 : ℝ)
      have hscale : (1 / 2 : ℝ) • (2 • innerSL ℝ θ) = innerSL ℝ θ := by
        apply ContinuousLinearMap.ext
        intro x
        simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
        ring
      rwa [hscale] at h0
    rw [hfd.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [TauCeti.inner_hessianOperator_left, hf_fderiv, ContinuousLinearMap.fderiv]
  exact innerSL_apply_apply ℝ v w

private theorem not_isUnreachable_one_half_norm_sq {d : ℕ} :
    ¬ IsUnreachable (fun θ : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) 1
        (graphPt d 0 0) := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  intro hunr
  rw [isUnreachable_iff] at hunr
  have hc_epi : graphPt d (0 : EuclideanSpace ℝ (Fin d)) 1 ∈ epigraph f := by
    simp [f]
  have hc_dist : dist (graphPt d (0 : EuclideanSpace ℝ (Fin d)) 1) (graphPt d 0 0) = 1 := by
    rw [dist_graphPt_same]; norm_num
  obtain ⟨q, hq_mem, hq_lt⟩ := hunr (graphPt d 0 1) hc_epi hc_dist
  have hq_eq : q = graphPt d (paramProj d q) (f (paramProj d q)) := by
    conv_lhs => rw [← graphPt_paramProj_heightProj q, mem_graph_iff.mp hq_mem]
  have hd_sq : dist (graphPt d (0 : EuclideanSpace ℝ (Fin d)) 1) q ^ 2 < 1 ^ 2 := by
    nlinarith [dist_nonneg (x := graphPt d (0 : EuclideanSpace ℝ (Fin d)) 1) (y := q)]
  rw [hq_eq, dist_sq_graphPt, dist_zero_left] at hd_sq
  simp only [f] at hd_sq
  have halg : ‖paramProj d q‖ ^ 2 + (1 - (1 / 2 : ℝ) * ‖paramProj d q‖ ^ 2) ^ 2 =
      1 + (1 / 4 : ℝ) * (‖paramProj d q‖ ^ 2) ^ 2 := by ring
  rw [halg] at hd_sq
  linarith [sq_nonneg (‖paramProj d q‖ ^ 2)]

/-- Sharpness witness on the 1D quadratic `f θ = (1 / 2) * ‖θ‖ ^ 2`: we have
`‖TauCeti.hessianOperator f 0‖ = 1`, `(0, 0)` is `ρ`-unreachable for every `ρ > 1`, and `(0, 0)`
is not `1`-unreachable (witnessed by `c = (0, 1)`). -/
theorem sharpness_quadratic_witness :
    ‖TauCeti.hessianOperator (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) 0‖ = 1 ∧
      (∀ ρ : ℝ, 1 < ρ →
        IsUnreachable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) ρ
          (graphPt 1 0 0)) ∧
      ¬ IsUnreachable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) 1
        (graphPt 1 0 0) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  have hσ_eq : ‖TauCeti.hessianOperator f 0‖ = 1 := by
    rw [hessianOperator_half_norm_sq, ContinuousLinearMap.norm_id]
  refine ⟨hσ_eq, ?_, not_isUnreachable_one_half_norm_sq⟩
  intro ρ hρ
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hmin : IsLocalMin f 0 :=
    Filter.Eventually.of_forall fun θ ↦ by
      simp only [f, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  have hσ_pos : 0 < ‖TauCeti.hessianOperator f 0‖ := by rw [hσ_eq]; exact zero_lt_one
  have hρ' : 1 / ‖TauCeti.hessianOperator f 0‖ < ρ := by rwa [hσ_eq, div_one]
  simpa [f] using unreachable_sharp_minima hf_cd hmin hσ_pos hρ'

/-- Multi-dimensional (`d = 2`) sharpness witness on `f θ = (1 / 2) * ‖θ‖ ^ 2`:
`‖TauCeti.hessianOperator f 0‖ = 1`, `(0, 0)` is `ρ`-unreachable for every `ρ > 1`, and `(0, 0)`
is not `1`-unreachable. -/
theorem sharpness_quadratic_witness_twoD :
    ‖TauCeti.hessianOperator (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) 0‖ = 1 ∧
      (∀ ρ : ℝ, 1 < ρ →
        IsUnreachable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) ρ
          (graphPt 2 0 0)) ∧
      ¬ IsUnreachable (fun θ : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2) 1
        (graphPt 2 0 0) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
  have hσ_eq : ‖TauCeti.hessianOperator f 0‖ = 1 := by
    rw [hessianOperator_half_norm_sq, ContinuousLinearMap.norm_id]
  refine ⟨hσ_eq, ?_, not_isUnreachable_one_half_norm_sq⟩
  intro ρ hρ
  have hf_cd : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hmin : IsLocalMin f 0 :=
    Filter.Eventually.of_forall fun θ ↦ by
      simp only [f, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  have hσ_pos : 0 < ‖TauCeti.hessianOperator f 0‖ := by rw [hσ_eq]; exact zero_lt_one
  have hρ' : 1 / ‖TauCeti.hessianOperator f 0‖ < ρ := by rwa [hσ_eq, div_one]
  simpa [f] using unreachable_sharp_minima hf_cd hmin hσ_pos hρ'

end UnreachableSharpMinima

section OpenUnreachables

variable {d : ℕ}

/-- For a continuous function `f : ℝ^d → ℝ` and any `ρ : ℝ`, the set of `ρ`-unreachable points
in `ℝ^(d + 1)` is open. -/
theorem isOpen_unreachable {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (ρ : ℝ) :
    IsOpen {p : EuclideanSpace ℝ (Fin (d + 1)) | IsUnreachable f ρ p} := by
  rw [Metric.isOpen_iff]
  intro p hp
  have hdisj : Disjoint (Metric.sphere p ρ) (epigraph f \ Metric.thickening ρ (graph f)) :=
    isUnreachable_iff_disjoint_sphere_epigraph_diff_thickening.mp hp
  have hE_closed : IsClosed (epigraph f \ Metric.thickening ρ (graph f)) :=
    (isClosed_epigraph hf).sdiff Metric.isOpen_thickening
  obtain ⟨r, hr_pos, hr_lt⟩ :=
    Metric.exists_pos_forall_lt_edist (isCompact_sphere p ρ) hE_closed hdisj
  refine ⟨(r : ℝ), hr_pos, fun q hq ↦ ?_⟩
  rw [mem_ofPred_eq, isUnreachable_iff_disjoint_sphere_epigraph_diff_thickening,
    Set.disjoint_left]
  intro c hc_sph hc_E
  have hdist_cq : dist c q = ρ := Metric.mem_sphere.mp hc_sph
  have hdist_qp : dist q p < (r : ℝ) := Metric.mem_ball.mp hq
  let a : EuclideanSpace ℝ (Fin (d + 1)) := c + (p - q)
  have ha_sph : a ∈ Metric.sphere p ρ := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsub : a - p = c - q := by
      simp only [a]
      abel
    rw [hsub, ← dist_eq_norm]
    exact hdist_cq
  have hed := hr_lt a ha_sph c hc_E
  have hlt : (r : ℝ) < dist a c := by
    rw [edist_nndist, ENNReal.coe_lt_coe] at hed
    rw [← coe_nndist]
    exact NNReal.coe_lt_coe.mpr hed
  have ha_c : dist a c = dist q p := by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : a - c = -(q - p) := by
      simp only [a]
      abel
    rw [hsub, norm_neg]
  linarith

/-- For a continuous function `f : ℝ^d → ℝ` and `ρ : ℝ`, the set of `ρ`-unreachable points is
open in the subspace topology of `graph f`. -/
theorem isOpen_unreachable_graph {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (ρ : ℝ) :
    IsOpen {p : ↥(graph f) | IsUnreachable f ρ p.1} :=
  (isOpen_unreachable hf ρ).preimage continuous_subtype_val

/-- Non-isolated unreachable points: for a continuous function `f : ℝ^d → ℝ` and any
`ρ`-unreachable point `p`, there exists `ε > 0` such that every point of
`Metric.ball p ε ∩ graph f` is also `ρ`-unreachable. -/
theorem open_unreachables {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    {ρ : ℝ} {p : EuclideanSpace ℝ (Fin (d + 1))} (hunreach : IsUnreachable f ρ p) :
    ∃ ε > 0, ∀ q ∈ Metric.ball p ε ∩ graph f, IsUnreachable f ρ q := by
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_unreachable hf ρ) p hunreach
  exact ⟨ε, hε_pos, fun _ hq ↦ hball hq.1⟩

/-- Intended-domain non-vacuity witness for openness of unreachable points: on `d = 1` and
`f θ = ‖θ‖ ^ 2`, `(0, 0)` is `1`-unreachable and admits an open neighborhood `Metric.ball 0 ε ∩ Γ`
containing non-zero graph points, every point of which is `1`-unreachable. -/
theorem parabola_unreachable_open_nhd_witness :
    IsUnreachable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2) 1 0 ∧
      ∃ ε > 0,
        (∃ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ∩
          graph (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2), q ≠ 0) ∧
        ∀ q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε ∩
          graph (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2),
          IsUnreachable (fun θ : EuclideanSpace ℝ (Fin 1) ↦ ‖θ‖ ^ 2) 1 q := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ ‖θ‖ ^ 2
  have hunr0 : IsUnreachable f 1 0 := not_sphere_subset_thickening_parabola.1
  have hf_cont : Continuous f := continuous_norm.pow 2
  obtain ⟨ε, hε_pos, hball⟩ := open_unreachables hf_cont hunr0
  refine ⟨hunr0, ε, hε_pos, ?_, hball⟩
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by norm_num)
  have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
  have ht_le_eps : t ≤ ε / 2 := min_le_left _ _
  let θ : EuclideanSpace ℝ (Fin 1) := t • EuclideanSpace.single 0 1
  have hθ_norm : ‖θ‖ = t := by
    have hsq : ‖θ‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [θ, PiLp.single_apply]
    nlinarith [norm_nonneg θ]
  let q : EuclideanSpace ℝ (Fin 2) := graphPt 1 θ (f θ)
  have hq_ball : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε := by
    rw [Metric.mem_ball, dist_zero_right]
    have hq_sq : ‖q‖ ^ 2 < ε ^ 2 := by
      have h0 : ‖q‖ ^ 2 = t ^ 2 + t ^ 4 := by
        simp only [q, norm_sq_graphPt, f, hθ_norm]
        ring
      rw [h0]
      have ht_sq : t ^ 2 ≤ (ε / 2) ^ 2 := by nlinarith
      have ht_sq_quarter : t ^ 2 ≤ 1 / 4 := by nlinarith
      have ht_pow4 : t ^ 4 ≤ (1 / 4 : ℝ) * t ^ 2 := by nlinarith [sq_nonneg t]
      nlinarith
    nlinarith [norm_nonneg q]
  have hq_ne : q ≠ 0 := by
    intro h0
    have hp_proj := congrArg (paramProj 1) h0
    simp only [q, paramProj_graphPt, map_zero] at hp_proj
    have hn := congrArg norm hp_proj
    rw [hθ_norm, norm_zero] at hn
    linarith
  exact ⟨q, ⟨hq_ball, graphPt_self_mem_graph f θ⟩, hq_ne⟩

end OpenUnreachables

end Papers.arxiv_2505_19527
