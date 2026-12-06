module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Kadets, M. Manskova, "Norms of partial
   sums operators for a basis with respect to a filter", arXiv:2509.20002 (v1),
   https://arxiv.org/abs/2509.20002v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import TauCeti.Analysis.Normed.Lp.Dual
public import TauCeti.Analysis.Normed.Module.FinitelyRepresentable

import PaperLib.Analysis.BanachLocalTheory.Dvoretzky
import PaperLib.Analysis.BanachLocalTheory.MaureyPisier
import PaperLib.Geometry.Convex.Plank.BanachPlank
import PaperLib.Geometry.Convex.Plank.ComplexHilbertPlank
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Acceptable and Weak-Star Acceptable Sequences

Formalization of Section 2 of V. Kadets and M. Manskova, *Norms of partial sums operators for a
basis with respect to a filter* (`arXiv:2509.20002` (v1),
`Norms_partial_sums_for_F-basis.tex`), excluding the two
`ℓ_p` (`1 < p < 2`) acceptability theorems which live in `LpAcceptability.lean`.

## Main declarations

- `Papers.arxiv_2509_20002.weakDualClusterPt_zero_iff_forall_finset_lt`,
  `Papers.arxiv_2509_20002.weakSpaceClusterPt_zero_iff_forall_finset_lt`: neighborhood-basis
  characterizations of weak-star and weak cluster points at `0`.
- `Papers.arxiv_2509_20002.IsAcceptable`, `Papers.arxiv_2509_20002.isAcceptable_def`,
  `Papers.arxiv_2509_20002.isAcceptable_iff`,
  `Papers.arxiv_2509_20002.isAcceptable_iff_zero_mem_closure_range`: `X`-acceptable sequences of
  positive reals (`‖x n‖ = a n` with weak cluster point `0`) and closure characterization via
  `T1Space`.
- `Papers.arxiv_2509_20002.IsWeakStarAcceptable`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_def`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_iff`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_iff_zero_mem_closure_range`:
  `(w^*, X^*)`-acceptable sequences of positive reals and weak-star closure characterization.
- `Papers.arxiv_2509_20002.isWeakStarAcceptable_of_isAcceptable_strongDual`:
  `E^*`-acceptability implies `(w^*, E^*)`-acceptability.
- `Papers.arxiv_2509_20002.isWeakStarAcceptable_hilbert_tfae`,
  `Papers.arxiv_2509_20002.exists_real_hilbertBasis_nat`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_hilbert_iff`: Hilbert-space TFAE characterization
  via `HilbertBasis ℕ ℝ H` and `¬ Summable (fun n ↦ ((a n) ^ 2)⁻¹)` (via Keith Ball's complex
  plank theorem).
- `Papers.arxiv_2509_20002.isAcceptable_of_not_summable_sq_inv`,
  `Papers.arxiv_2509_20002.isAcceptable_strongDual_of_not_summable_sq_inv`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_of_not_summable_sq_inv`: Dvoretzky-based
  sufficiency of `¬ Summable (fun n ↦ ((a n) ^ 2)⁻¹)` in every infinite-dimensional real normed
  space and dual.
- `Papers.arxiv_2509_20002.not_summable_inv_of_isWeakStarAcceptable`,
  `Papers.arxiv_2509_20002.not_summable_inv_of_isAcceptable`: universal
  `¬ Summable (fun n ↦ (a n)⁻¹)` obstruction via Keith Ball's real Banach plank theorem.
- `Papers.arxiv_2509_20002.isAcceptable_iff_not_summable_inv_of_finitelyRepresentable_lp_top`:
  characterization of `X`-acceptability when `ℓ_∞(ℕ, ℝ)` is finitely representable in `X`.
- `Papers.arxiv_2509_20002.clusterPt_zero_smul_of_tsum_abs_le`,
  `Papers.arxiv_2509_20002.forall_summable_abs_iff_exists_tsum_abs_le`: weak-star
  absolute-summability cluster criterion and its uniform-boundedness equivalence via
  `banach_steinhaus`.
- `Papers.arxiv_2509_20002.finitelyRepresentable_lp_top_strongDual_lp_one`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_of_finitelyRepresentable_lp_top_tfae`: complete
  `ℓ_∞`-dual acceptability TFAE characterization and canonical `E = ℓ₁(ℕ, ℝ)` instance via
  `lp.dualEquiv`.
- `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_one_nat_succ`,
  `Papers.arxiv_2509_20002.not_isWeakStarAcceptable_lp_two_nat_succ`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_lp_two_sqrt_nat_succ`,
  `Papers.arxiv_2509_20002.isAcceptable_lp_two_sqrt_nat_succ`,
  `Papers.arxiv_2509_20002.not_isWeakStarAcceptable_lp_one_two_pow`: concrete positive,
  separation, and refutation witnesses on `ℓ₁(ℕ, ℝ)` and `ℓ₂(ℕ, ℝ)`.

## Source correspondence

`Norms_partial_sums_for_F-basis.tex` (Section 2):
- `\label{def-w*accept}`: `Papers.arxiv_2509_20002.IsAcceptable`,
  `Papers.arxiv_2509_20002.IsWeakStarAcceptable`.
- `\label{propX-vers_W*}`:
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_of_isAcceptable_strongDual`.
- `\label{theo-Kad-cyl1}`: `Papers.arxiv_2509_20002.isWeakStarAcceptable_hilbert_tfae`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_hilbert_iff`.
- `\label{theo-Kad-cyl2}`:
  `Papers.arxiv_2509_20002.isAcceptable_strongDual_of_not_summable_sq_inv`,
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_of_not_summable_sq_inv`.
- `\label{theo-Kad-Ball}`: `Papers.arxiv_2509_20002.not_summable_inv_of_isWeakStarAcceptable`,
  `Papers.arxiv_2509_20002.not_summable_inv_of_isAcceptable`.
- `\label{theor-ell_inf}`:
  `Papers.arxiv_2509_20002.isAcceptable_iff_not_summable_inv_of_finitelyRepresentable_lp_top`.
- `\label{lem1}`: `Papers.arxiv_2509_20002.clusterPt_zero_smul_of_tsum_abs_le`.
- `\label{remarkrem}`: `Papers.arxiv_2509_20002.forall_summable_abs_iff_exists_tsum_abs_le`.
- `\label{theorE*=ell_inf}`:
  `Papers.arxiv_2509_20002.isWeakStarAcceptable_of_finitelyRepresentable_lp_top_tfae`,
  `Papers.arxiv_2509_20002.finitelyRepresentable_lp_top_strongDual_lp_one`.
-/

@[expose] public section

namespace Papers.arxiv_2509_20002

open Filter Metric Set Topology
open scoped ENNReal InnerProductSpace

/-! ### 1. Weak/weak-star cluster point characterizations and acceptability definitions -/

section BasicDefs

private lemma weakBilin_clusterPt_zero_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (f : ℕ → WeakBilin B) :
    ClusterPt (0 : WeakBilin B) (Filter.map f Filter.atTop) ↔
      ∀ s : Finset F, ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∀ v ∈ s, |B (f n) v| < ε := by
  rw [(LinearMap.hasBasis_weakBilin B).clusterPt_iff_frequently]
  simp only [SeminormFamily.basisSets_iff, Filter.frequently_map, Filter.frequently_atTop]
  constructor
  · intro h s ε hε N
    obtain ⟨n, hnN, hn_ball⟩ :=
      h ((s.sup B.toSeminormFamily).ball 0 ε) ⟨s, ε, hε, rfl⟩ N
    have hy : (s.sup B.toSeminormFamily) (f n) < ε :=
      (s.sup B.toSeminormFamily).mem_ball_zero.mp hn_ball
    refine ⟨n, hnN, fun v hv ↦ ?_⟩
    exact (Seminorm.le_finset_sup_apply hv).trans_lt hy
  · rintro h U ⟨s, ε, hε, rfl⟩ N
    obtain ⟨n, hnN, hn_lt⟩ := h s ε hε N
    refine ⟨n, hnN,
      (s.sup B.toSeminormFamily).mem_ball_zero.mpr (Seminorm.finset_sup_apply_lt hε fun v hv ↦ ?_)⟩
    change ‖B (f n) v‖ < ε
    rw [Real.norm_eq_abs]
    exact hn_lt v hv

private lemma clusterPt_atTop_iff_mem_closure_range {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {y : ℕ → Y} {a : Y} (hy : ∀ n, y n ≠ a) :
    ClusterPt a (Filter.map y Filter.atTop) ↔ a ∈ closure (Set.range y) := by
  constructor
  · intro hcl
    rw [mem_closure_iff_clusterPt]
    exact hcl.mono (Filter.le_principal_iff.mpr (Filter.mem_map.mpr
      (Filter.Eventually.of_forall Set.mem_range_self)))
  · intro hmem
    rw [clusterPt_iff_frequently]
    simp_rw [Filter.frequently_map, Filter.frequently_atTop]
    intro U hU N
    let S : Set Y := y '' ↑(Finset.range N)
    have hS_closed : IsClosed S := ((Finset.range N).finite_toSet.image y).isClosed
    have ha_notMem : a ∉ S := by
      rintro ⟨n, _, hna⟩
      exact hy n hna
    have hV : U ∩ Sᶜ ∈ 𝓝 a := Filter.inter_mem hU (hS_closed.isOpen_compl.mem_nhds ha_notMem)
    obtain ⟨z, ⟨hzU, hzS⟩, n, rfl⟩ := mem_closure_iff_nhds.mp hmem (U ∩ Sᶜ) hV
    refine ⟨n, ?_, hzU⟩
    by_contra hlt
    push Not at hlt
    exact hzS ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hlt), rfl⟩

/-- Neighborhood-basis characterization of `0` being a cluster point in the weak-star topology
`WeakDual ℝ X`. -/
theorem weakDualClusterPt_zero_iff_forall_finset_lt {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [Module ℝ X] (f : ℕ → WeakDual ℝ X) :
    ClusterPt (0 : WeakDual ℝ X) (Filter.map f Filter.atTop) ↔
      ∀ s : Finset X, ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∀ v ∈ s, |f n v| < ε :=
  weakBilin_clusterPt_zero_iff (topDualPairing ℝ X) f

/-- Neighborhood-basis characterization of `0` being a cluster point in the weak topology
`WeakSpace ℝ X`. -/
theorem weakSpaceClusterPt_zero_iff_forall_finset_lt {X : Type*} [AddCommGroup X]
    [TopologicalSpace X] [Module ℝ X] (x : ℕ → X) :
    ClusterPt (0 : WeakSpace ℝ X) (Filter.map (fun n ↦ toWeakSpace ℝ X (x n)) Filter.atTop) ↔
      ∀ s : Finset (StrongDual ℝ X), ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, ∀ φ ∈ s, |φ (x n)| < ε :=
  weakBilin_clusterPt_zero_iff (topDualPairing ℝ X).flip (fun n ↦ toWeakSpace ℝ X (x n))

/-- A sequence of positive reals `a : ℕ → ℝ` is **`X`-acceptable** if there exists a sequence
`x : ℕ → X` with `‖x n‖ = a n` for all `n` such that `0` is a weak cluster point of `(x n)`. -/
def IsAcceptable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 < a n) ∧ ∃ x : ℕ → X, (∀ n, ‖x n‖ = a n) ∧
    ClusterPt (0 : WeakSpace ℝ X) (Filter.map (fun n ↦ toWeakSpace ℝ X (x n)) Filter.atTop)

/-- Definitional unfolding of `IsAcceptable`. -/
lemma isAcceptable_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ℕ → ℝ) :
    IsAcceptable X a = ((∀ n, 0 < a n) ∧ ∃ x : ℕ → X, (∀ n, ‖x n‖ = a n) ∧
      ClusterPt (0 : WeakSpace ℝ X) (Filter.map (fun n ↦ toWeakSpace ℝ X (x n)) Filter.atTop)) :=
  rfl

/-- Logical equivalence unfolding `IsAcceptable`. -/
@[simp, grind =]
lemma isAcceptable_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {a : ℕ → ℝ} :
    IsAcceptable X a ↔ (∀ n, 0 < a n) ∧ ∃ x : ℕ → X, (∀ n, ‖x n‖ = a n) ∧
      ClusterPt (0 : WeakSpace ℝ X) (Filter.map (fun n ↦ toWeakSpace ℝ X (x n)) Filter.atTop) :=
  Iff.rfl

/-- Characterization of `IsAcceptable` via `0` belonging to the weak closure of the
range `{toWeakSpace ℝ X (x n) | n : ℕ}` (since `WeakSpace ℝ X` is `T1Space` and `‖x n‖ > 0`). -/
theorem isAcceptable_iff_zero_mem_closure_range {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a : ℕ → ℝ} :
    IsAcceptable X a ↔ (∀ n, 0 < a n) ∧ ∃ x : ℕ → X, (∀ n, ‖x n‖ = a n) ∧
      (0 : WeakSpace ℝ X) ∈ closure (Set.range fun n ↦ toWeakSpace ℝ X (x n)) := by
  rw [isAcceptable_iff]
  refine and_congr_right fun ha ↦ exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  refine clusterPt_atTop_iff_mem_closure_range fun n h0 ↦ ?_
  have hxn : x n = 0 := (toWeakSpace ℝ X).injective (by simpa using h0)
  have hnorm := hx n
  rw [hxn, norm_zero] at hnorm
  linarith [ha n]

/-- A sequence of positive reals `a : ℕ → ℝ` is **`(w^*, X^*)`-acceptable** if there exists a
sequence `x : ℕ → StrongDual ℝ X` with `‖x n‖ = a n` for all `n` such that `0` is a weak-star
cluster point of `(x n)`. -/
def IsWeakStarAcceptable (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ X, (∀ n, ‖x n‖ = a n) ∧
    ClusterPt (0 : WeakDual ℝ X) (Filter.map (fun n ↦ StrongDual.toWeakDual (x n)) Filter.atTop)

/-- Definitional unfolding of `IsWeakStarAcceptable`. -/
lemma isWeakStarAcceptable_def (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℕ → ℝ) :
    IsWeakStarAcceptable X a = ((∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ X,
      (∀ n, ‖x n‖ = a n) ∧ ClusterPt (0 : WeakDual ℝ X)
        (Filter.map (fun n ↦ StrongDual.toWeakDual (x n)) Filter.atTop)) :=
  rfl

/-- Logical equivalence unfolding `IsWeakStarAcceptable`. -/
@[simp, grind =]
lemma isWeakStarAcceptable_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {a : ℕ → ℝ} :
    IsWeakStarAcceptable X a ↔ (∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ X,
      (∀ n, ‖x n‖ = a n) ∧ ClusterPt (0 : WeakDual ℝ X)
        (Filter.map (fun n ↦ StrongDual.toWeakDual (x n)) Filter.atTop) :=
  Iff.rfl

/-- Characterization of `IsWeakStarAcceptable` via `0` belonging to the weak-star
closure of the range `{StrongDual.toWeakDual (x n) | n : ℕ}`. -/
theorem isWeakStarAcceptable_iff_zero_mem_closure_range {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a : ℕ → ℝ} :
    IsWeakStarAcceptable X a ↔ (∀ n, 0 < a n) ∧ ∃ x : ℕ → StrongDual ℝ X,
      (∀ n, ‖x n‖ = a n) ∧
        (0 : WeakDual ℝ X) ∈ closure (Set.range fun n ↦ StrongDual.toWeakDual (x n)) := by
  rw [isWeakStarAcceptable_iff]
  refine and_congr_right fun ha ↦ exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
  refine clusterPt_atTop_iff_mem_closure_range fun n h0 ↦ ?_
  have hxn : x n = 0 := StrongDual.toWeakDual.injective (by simpa using h0)
  have hnorm := hx n
  rw [hxn, norm_zero] at hnorm
  linarith [ha n]

/-- Every `StrongDual ℝ E`-acceptable sequence is `(w^*, E^*)`-acceptable, since the weak-star
topology `σ(E^*, E)` is coarser than the weak topology `σ(E^*, E^{**})`. -/
theorem isWeakStarAcceptable_of_isAcceptable_strongDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℕ → ℝ} (h : IsAcceptable (StrongDual ℝ E) a) :
    IsWeakStarAcceptable E a := by
  classical
  obtain ⟨ha, x, hx_norm, hx_cl⟩ := isAcceptable_iff.mp h
  refine isWeakStarAcceptable_iff.mpr ⟨ha, x, hx_norm, ?_⟩
  rw [weakDualClusterPt_zero_iff_forall_finset_lt]
  rw [weakSpaceClusterPt_zero_iff_forall_finset_lt] at hx_cl
  intro s ε hε N
  obtain ⟨n, hnN, hn_lt⟩ := hx_cl (s.image (NormedSpace.inclusionInDoubleDual ℝ E)) ε hε N
  refine ⟨n, hnN, fun v hv ↦ ?_⟩
  simpa only [StrongDual.toWeakDual_apply, NormedSpace.dual_def] using
    hn_lt (NormedSpace.inclusionInDoubleDual ℝ E v) (Finset.mem_image_of_mem _ hv)

end BasicDefs

/-! ### 2. Hilbert-space characterization and Dvoretzky theorem -/

section HilbertAndDvoretzky

private lemma memℓp_ofReal_complex (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Memℓp (fun k : ℕ ↦ (y k : ℂ)) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  simpa [Complex.norm_real] using (memℓp_gen_iff h2).mp (lp.memℓp y)

private def lpRealToComplex (y : lp (fun _ : ℕ ↦ ℝ) 2) : lp (fun _ : ℕ ↦ ℂ) 2 :=
  ⟨fun k ↦ (y k : ℂ), memℓp_ofReal_complex y⟩

private lemma norm_lpRealToComplex (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    ‖lpRealToComplex y‖ = ‖y‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsq : ‖lpRealToComplex y‖ ^ (2 : ℝ≥0∞).toReal = ‖y‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum h2, lp.norm_rpow_eq_tsum h2]
    refine tsum_congr fun k ↦ ?_
    change ‖(y k : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = ‖y k‖ ^ (2 : ℝ≥0∞).toReal
    rw [Complex.norm_real]
  exact Real.rpow_left_injOn h2.ne' (norm_nonneg _) (norm_nonneg _) hsq

private lemma memℓp_re_complex (z : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun k : ℕ ↦ (z k).re) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  refine ((memℓp_gen_iff h2).mp (lp.memℓp z)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
  simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm (z k)

private lemma memℓp_im_complex (z : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun k : ℕ ↦ (z k).im) 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  refine ((memℓp_gen_iff h2).mp (lp.memℓp z)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ h2.le
  simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm (z k)

private lemma norm_sq_inner_lpRealToComplex_eq (y : lp (fun _ : ℕ ↦ ℝ) 2)
    (z : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖⟪lpRealToComplex y, z⟫_ℂ‖ ^ 2 =
      ⟪y, ⟨fun k ↦ (z k).re, memℓp_re_complex z⟩⟫_ℝ ^ 2 +
      ⟪y, ⟨fun k ↦ (z k).im, memℓp_im_complex z⟩⟫_ℝ ^ 2 := by
  let zRe : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ (z k).re, memℓp_re_complex z⟩
  let zIm : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ (z k).im, memℓp_im_complex z⟩
  have hsum := lp.hasSum_inner (𝕜 := ℂ) (lpRealToComplex y) z
  have hre : (⟪lpRealToComplex y, z⟫_ℂ).re = ⟪y, zRe⟫_ℝ := by
    have h1 := (Complex.reCLM.hasSum hsum).tsum_eq.symm
    rw [lp.inner_eq_tsum]
    refine h1.trans (tsum_congr fun k ↦ ?_)
    simp [Complex.reCLM_apply, RCLike.inner_apply, lpRealToComplex, zRe, mul_comm]
  have him : (⟪lpRealToComplex y, z⟫_ℂ).im = ⟪y, zIm⟫_ℝ := by
    have h1 := (Complex.imCLM.hasSum hsum).tsum_eq.symm
    rw [lp.inner_eq_tsum]
    refine h1.trans (tsum_congr fun k ↦ ?_)
    simp [Complex.imCLM_apply, RCLike.inner_apply, lpRealToComplex, zIm, mul_comm]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, ← sq, ← sq]

/-- **Hilbert-space acceptability characterization**: for a Hilbert space
`H` with countable orthonormal basis `e : HilbertBasis ℕ ℝ H` and positive reals `a : ℕ → ℝ`,
the following are equivalent:
1. `a` is `(w^*, H^*)`-acceptable;
2. `0` is a weak cluster point of `(a n • e n)`;
3. `∑ n, (a n)⁻²` diverges. -/
theorem isWeakStarAcceptable_hilbert_tfae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (e : HilbertBasis ℕ ℝ H)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    List.TFAE
      [IsWeakStarAcceptable H a,
       ClusterPt (0 : WeakSpace ℝ H)
         (Filter.map (fun n ↦ toWeakSpace ℝ H (a n • e n)) Filter.atTop),
       ¬ Summable (fun n : ℕ ↦ ((a n) ^ 2)⁻¹)] := by
  classical
  tfae_have 2 → 1 := fun hcl ↦ by
    refine isWeakStarAcceptable_iff.mpr
      ⟨ha, fun n ↦ InnerProductSpace.toDual ℝ H (a n • e n), fun n ↦ ?_, ?_⟩
    · rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg (ha n).le,
        e.orthonormal.1 n, mul_one]
    · rw [weakDualClusterPt_zero_iff_forall_finset_lt]
      rw [weakSpaceClusterPt_zero_iff_forall_finset_lt] at hcl
      intro s ε hε N
      obtain ⟨n, hnN, hn_lt⟩ := hcl (s.image (InnerProductSpace.toDual ℝ H)) ε hε N
      refine ⟨n, hnN, fun h hs ↦ ?_⟩
      have h1 := hn_lt (InnerProductSpace.toDual ℝ H h) (Finset.mem_image_of_mem _ hs)
      simpa only [StrongDual.toWeakDual_apply, InnerProductSpace.toDual_apply_apply,
        real_inner_comm] using h1
  tfae_have 3 → 2 := fun hdiv ↦ by
    rw [weakSpaceClusterPt_zero_iff_forall_finset_lt]
    intro s ε hε N
    have hsum_s : Summable (fun n ↦ (ε ^ 2)⁻¹ * ∑ φ ∈ s, φ (e n) ^ 2) := by
      refine (summable_sum fun φ _ ↦ ?_).mul_left (ε ^ 2)⁻¹
      have hsq := e.summable_inner_mul_inner ((InnerProductSpace.toDual ℝ H).symm φ)
        ((InnerProductSpace.toDual ℝ H).symm φ)
      refine hsq.congr fun n ↦ ?_
      rw [InnerProductSpace.toDual_symm_apply,
        real_inner_comm ((InnerProductSpace.toDual ℝ H).symm φ),
        InnerProductSpace.toDual_symm_apply, sq]
    have hex : ∃ n ≥ N, (ε ^ 2)⁻¹ * ∑ φ ∈ s, φ (e n) ^ 2 < ((a n) ^ 2)⁻¹ := by
      by_contra hle
      push Not at hle
      apply hdiv
      rw [← summable_nat_add_iff N]
      exact (hsum_s.comp_injective (add_left_injective N)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun k ↦ hle (k + N) (Nat.le_add_left N k)
    obtain ⟨n, hnN, hn_lt⟩ := hex
    refine ⟨n, hnN, fun φ hφ ↦ ?_⟩
    have hsq_lt : (a n * φ (e n)) ^ 2 < ε ^ 2 := by
      have hle_sum : φ (e n) ^ 2 ≤ ∑ ψ ∈ s, ψ (e n) ^ 2 :=
        Finset.single_le_sum (fun ψ _ ↦ sq_nonneg (ψ (e n))) hφ
      have hlt_eps : ∑ ψ ∈ s, ψ (e n) ^ 2 < ε ^ 2 * ((a n) ^ 2)⁻¹ := by
        have hmul := mul_lt_mul_of_pos_left hn_lt (sq_pos_of_pos hε)
        rwa [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hε).ne', one_mul] at hmul
      calc (a n * φ (e n)) ^ 2 = a n ^ 2 * φ (e n) ^ 2 := by ring
        _ ≤ a n ^ 2 * ∑ ψ ∈ s, ψ (e n) ^ 2 :=
            mul_le_mul_of_nonneg_left hle_sum (sq_nonneg (a n))
        _ < a n ^ 2 * (ε ^ 2 * ((a n) ^ 2)⁻¹) :=
            mul_lt_mul_of_pos_left hlt_eps (sq_pos_of_pos (ha n))
        _ = ε ^ 2 := by field_simp [(ha n).ne']
    rw [map_smul, smul_eq_mul, ← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]
    exact hsq_lt
  tfae_have 1 → 3 := fun hacc hsum ↦ by
    obtain ⟨_, x, hx_norm, hx_cl⟩ := isWeakStarAcceptable_iff.mp hacc
    let u : ℕ → H := fun n ↦ (a n)⁻¹ • (InnerProductSpace.toDual ℝ H).symm (x n)
    let v : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lpRealToComplex (e.repr (u n))
    have hv_norm : ∀ n, ‖v n‖ = 1 := fun n ↦ by
      rw [norm_lpRealToComplex, e.repr.norm_map, norm_smul,
        Real.norm_of_nonneg (inv_pos.mpr (ha n)).le, LinearIsometryEquiv.norm_map, hx_norm n,
        inv_mul_cancel₀ (ha n).ne']
    let t : ℕ → ℝ := fun n ↦ √2 * (a n)⁻¹
    have ht_nn : ∀ n, 0 ≤ t n := fun n ↦ mul_nonneg (Real.sqrt_nonneg _) (inv_pos.mpr (ha n)).le
    have ht_sum : Summable (fun n ↦ t n ^ 2) := by
      simpa [t, mul_pow, Real.sq_sqrt zero_le_two, inv_pow] using hsum.mul_left 2
    obtain ⟨z, _, hz_ge⟩ := InnerProductSpace.exists_mem_closedBall_norm_inner_ge_of_summable
      v hv_norm t ht_nn ht_sum
    let wRe : H := e.repr.symm ⟨fun k ↦ (z k).re, memℓp_re_complex z⟩
    let wIm : H := e.repr.symm ⟨fun k ↦ (z k).im, memℓp_im_complex z⟩
    have hge_two : ∀ n, 2 ≤ (x n wRe) ^ 2 + (x n wIm) ^ 2 := fun n ↦ by
      have hzn := pow_le_pow_left₀ (ht_nn n) (hz_ge n) 2
      have hwRe : e.repr wRe = ⟨fun k ↦ (z k).re, memℓp_re_complex z⟩ :=
        e.repr.apply_symm_apply _
      have hwIm : e.repr wIm = ⟨fun k ↦ (z k).im, memℓp_im_complex z⟩ :=
        e.repr.apply_symm_apply _
      rw [norm_sq_inner_lpRealToComplex_eq, ← hwRe, ← hwIm,
        e.repr.inner_map_map, e.repr.inner_map_map] at hzn
      have hre_eq : ⟪u n, wRe⟫_ℝ = (a n)⁻¹ * x n wRe := by
        simp only [u, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
      have him_eq : ⟪u n, wIm⟫_ℝ = (a n)⁻¹ * x n wIm := by
        simp only [u, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
      rw [hre_eq, him_eq] at hzn
      have hsq_t : t n ^ 2 = 2 * ((a n) ^ 2)⁻¹ := by
        dsimp only [t]
        rw [mul_pow, Real.sq_sqrt zero_le_two, inv_pow]
      rw [hsq_t] at hzn
      have hmul := mul_le_mul_of_nonneg_left hzn (sq_nonneg (a n))
      calc (2 : ℝ) = a n ^ 2 * (2 * ((a n) ^ 2)⁻¹) := by field_simp [(ha n).ne']
        _ ≤ a n ^ 2 * (((a n)⁻¹ * x n wRe) ^ 2 + ((a n)⁻¹ * x n wIm) ^ 2) := hmul
        _ = (x n wRe) ^ 2 + (x n wIm) ^ 2 := by field_simp [(ha n).ne']
    rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hx_cl
    obtain ⟨n, _, hn⟩ := hx_cl {wRe, wIm} 1 zero_lt_one 0
    have h1 : |x n wRe| < 1 := by simpa using hn wRe (Finset.mem_insert_self _ _)
    have h2 : |x n wIm| < 1 := by
      simpa using hn wIm (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have h1sq : (x n wRe) ^ 2 < 1 := by nlinarith [abs_lt.mp h1]
    have h2sq : (x n wIm) ^ 2 < 1 := by nlinarith [abs_lt.mp h2]
    linarith [hge_two n]
  tfae_finish

private lemma countable_of_orthonormal_real {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [TopologicalSpace.SeparableSpace H] {v : ι → H}
    (hv : Orthonormal ℝ v) : Countable ι := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H
  have hpick (i : ι) : ∃ d : D, dist (v i) (d : H) < 1 / 2 := by
    obtain ⟨d, hdB, hdD⟩ := hD_dense.inter_open_nonempty (Metric.ball (v i) (1 / 2))
      Metric.isOpen_ball ⟨v i, Metric.mem_ball_self (by norm_num)⟩
    exact ⟨⟨d, hdD⟩, by simpa [Metric.mem_ball, dist_comm] using hdB⟩
  choose f hf using hpick
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    have hdist : dist (v i) (v j) = √2 := by
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real,
        hv.1 i, hv.1 j, hv.2 hne]
      norm_num
    have hlt : dist (v i) (v j) < 1 := calc
      dist (v i) (v j) ≤ dist (v i) (f i : H) + dist (f i : H) (v j) := dist_triangle _ _ _
      _ = dist (v i) (f i : H) + dist (v j) (f j : H) := by rw [hij, dist_comm (f j : H)]
      _ < 1 / 2 + 1 / 2 := add_lt_add (hf i) (hf j)
      _ = 1 := by norm_num
    have hgt : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have : Countable D := hD_count.to_subtype
  exact hinj.countable

private lemma infinite_of_hilbertBasis_real {ι H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hinf : ¬ FiniteDimensional ℝ H) (b : HilbertBasis ι ℝ H) :
    Infinite ι := by
  by_contra hnotinf
  have : Finite ι := not_infinite_iff_finite.mp hnotinf
  let φ : H →ₗ[ℝ] (ι → ℝ) :=
    (lpSubmodule ℝ (fun _ : ι ↦ ℝ) 2).subtype.comp b.repr.toLinearEquiv.toLinearMap
  exact hinf (Module.Finite.of_injective φ fun _ _ hxy ↦ b.repr.injective (lp.ext hxy))

/-- Every separable infinite-dimensional real Hilbert space admits a countable `HilbertBasis`
indexed by `ℕ`. -/
theorem exists_real_hilbertBasis_nat {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℝ H) :
    Nonempty (HilbertBasis ℕ ℝ H) := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  have : Countable w := countable_of_orthonormal_real b.orthonormal
  have : Infinite w := infinite_of_hilbertBasis_real hH b
  let : Encodable w := Encodable.ofCountable w
  let : Denumerable w := Denumerable.ofEncodableOfInfinite w
  let e : w ≃ ℕ := Denumerable.eqv w
  refine ⟨HilbertBasis.mk (b.orthonormal.comp _ e.symm.injective) ?_⟩
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  exact b.dense_span.ge

/-- Basis-free Hilbert-space acceptability criterion: on any separable infinite-dimensional real
Hilbert space `H`, a positive sequence `a` is `(w^*, H^*)`-acceptable iff `∑ n, (a n)⁻²`
diverges. -/
theorem isWeakStarAcceptable_hilbert_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (hH : ¬ FiniteDimensional ℝ H) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    IsWeakStarAcceptable H a ↔ ¬ Summable (fun n : ℕ ↦ ((a n) ^ 2)⁻¹) := by
  obtain ⟨e⟩ := exists_real_hilbertBasis_nat hH
  exact (isWeakStarAcceptable_hilbert_tfae e a ha).out 1 3

private lemma exists_strictMono_block_sum_ge {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hdiv : ¬ Summable f) :
    ∃ N : ℕ → ℕ, N 0 = 0 ∧ StrictMono N ∧
      ∀ k : ℕ, ((k : ℝ) + 1) ≤ ∑ n ∈ Finset.Ico (N k) (N (k + 1)), f n := by
  have hstep : ∀ (N₀ : ℕ) (M : ℝ), ∃ N₁ > N₀, M ≤ ∑ n ∈ Finset.Ico N₀ N₁, f n := by
    intro N₀ M
    by_contra hlt
    push Not at hlt
    apply hdiv
    refine summable_of_sum_range_le hf_nn (c := (∑ n ∈ Finset.range N₀, f n) + max M 0) fun k ↦ ?_
    rcases le_total k N₀ with hk | hk
    · calc ∑ n ∈ Finset.range k, f n
          ≤ ∑ n ∈ Finset.range N₀, f n :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ hf_nn _
        _ ≤ (∑ n ∈ Finset.range N₀, f n) + max M 0 := le_add_of_nonneg_right (le_max_right _ _)
    · rcases eq_or_lt_of_le hk with rfl | hlt_k
      · exact le_add_of_nonneg_right (le_max_right _ _)
      · rw [← Finset.sum_range_add_sum_Ico f hk]
        exact add_le_add_right ((hlt k hlt_k).le.trans (le_max_left _ _)) _
  choose next hnext_gt hnext_sum using fun (k m : ℕ) ↦ hstep m ((k : ℝ) + 1)
  let N : ℕ → ℕ := Nat.rec 0 fun k mk ↦ next k mk
  refine ⟨N, rfl, strictMono_nat_of_lt_succ fun k ↦ hnext_gt k (N k), fun k ↦ hnext_sum k (N k)⟩

private lemma exists_lt_block (N : ℕ → ℕ) (hN_mono : StrictMono N) (n : ℕ) :
    ∃ k, n < N (k + 1) :=
  ⟨n, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hN_mono.id_le (n + 1))⟩

private def blockOf (N : ℕ → ℕ) (hN_mono : StrictMono N) (n : ℕ) : ℕ :=
  Nat.find (exists_lt_block N hN_mono n)

private lemma blockOf_spec {N : ℕ → ℕ} (hN0 : N 0 = 0) (hN_mono : StrictMono N) (n : ℕ) :
    N (blockOf N hN_mono n) ≤ n ∧ n < N (blockOf N hN_mono n + 1) := by
  refine ⟨?_, Nat.find_spec (exists_lt_block N hN_mono n)⟩
  cases h : blockOf N hN_mono n with
  | zero => simp [hN0]
  | succ k' =>
    have hlt : k' < blockOf N hN_mono n := by
      rw [h]
      exact Nat.lt_succ_self k'
    have hmin := Nat.find_min (exists_lt_block N hN_mono n) hlt
    exact le_of_not_gt hmin

private lemma blockOf_eq_of_mem_Ico {N : ℕ → ℕ} (hN0 : N 0 = 0) (hN_mono : StrictMono N)
    {k n : ℕ} (hk_le : N k ≤ n) (hn_lt : n < N (k + 1)) :
    blockOf N hN_mono n = k := by
  refine le_antisymm (Nat.find_min' (exists_lt_block N hN_mono n) hn_lt) ?_
  by_contra hlt
  push Not at hlt
  have hle : N (blockOf N hN_mono n + 1) ≤ N k := hN_mono.monotone hlt
  exact not_lt_of_ge (hle.trans hk_le) (blockOf_spec hN0 hN_mono n).2

private lemma not_finiteDimensional_strongDual {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hX : ¬ FiniteDimensional ℝ X) : ¬ FiniteDimensional ℝ (StrongDual ℝ X) := by
  intro hfin
  let b := Module.finBasis ℝ (StrongDual ℝ X)
  let evalB : StrongDual ℝ (StrongDual ℝ X) →ₗ[ℝ]
      (Fin (Module.finrank ℝ (StrongDual ℝ X)) → ℝ) :=
    { toFun := fun Φ i ↦ Φ (b i)
      map_add' := fun Φ Ψ ↦ by ext i; simp
      map_smul' := fun c Φ ↦ by ext i; simp }
  have hinj_eval : Function.Injective evalB := fun Φ Ψ h ↦ by
    have hi : ∀ i, Φ (b i) = Ψ (b i) := congrFun h
    ext φ
    rw [← b.sum_repr φ]
    simp only [map_sum, map_smul, smul_eq_mul, hi]
  have hinj : Function.Injective
      (evalB.comp (NormedSpace.inclusionInDoubleDual ℝ X).toLinearMap) :=
    hinj_eval.comp (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).injective
  exact hX (Module.Finite.of_injective _ hinj)

/-- In any infinite-dimensional real normed space `X`, every positive sequence `a` with
`∑ n, (a n)⁻² = ∞` is `X`-acceptable (via Dvoretzky's theorem on `X`). -/
theorem isAcceptable_of_not_summable_sq_inv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hdiv : ¬ Summable (fun n ↦ ((a n) ^ 2)⁻¹)) :
    IsAcceptable X a := by
  classical
  obtain ⟨N, hN0, hN_mono, hN_sum⟩ :=
    exists_strictMono_block_sum_ge (fun n ↦ inv_nonneg.mpr (sq_nonneg (a n))) hdiv
  have hdv : ∀ k : ℕ, ∃ T : EuclideanSpace ℝ (Fin (N (k + 1) - N k)) →L[ℝ] X,
      ∀ u : EuclideanSpace ℝ (Fin (N (k + 1) - N k)),
        (1 / 2 : ℝ) * ‖u‖ ≤ ‖T u‖ ∧ ‖T u‖ ≤ (3 / 2 : ℝ) * ‖u‖ := fun k ↦ by
    obtain ⟨T, hT⟩ := TauCeti.exists_almost_euclidean_embedding_of_not_finiteDimensional hX
      (N (k + 1) - N k) (ε := 1 / 2) (by norm_num)
    exact ⟨T, fun u ↦ ⟨by linarith [(hT u).1], by linarith [(hT u).2]⟩⟩
  choose T hT using hdv
  let e : ℕ → ℕ → X := fun k m ↦
    if hm : m < N (k + 1) - N k then T k (EuclideanSpace.single ⟨m, hm⟩ 1) else 0
  have he_low : ∀ (k : ℕ) (j : Fin (N (k + 1) - N k)), (1 / 2 : ℝ) ≤ ‖e k j.1‖ := fun k j ↦ by
    have h1 := (hT k (EuclideanSpace.single j 1)).1
    simpa [e, j.2, PiLp.norm_single] using h1
  let x : ℕ → X := fun n ↦
    let k := blockOf N hN_mono n
    (a n / ‖e k (n - N k)‖) • e k (n - N k)
  refine isAcceptable_iff.mpr ⟨ha, x, fun n ↦ ?_, ?_⟩
  · dsimp only [x]
    set k := blockOf N hN_mono n
    have hspec := blockOf_spec hN0 hN_mono n
    let j : Fin (N (k + 1) - N k) := ⟨n - N k, Nat.sub_lt_sub_right hspec.1 hspec.2⟩
    have he_pos : 0 < ‖e k (n - N k)‖ := lt_of_lt_of_le (by norm_num) (he_low k j)
    rw [norm_smul, Real.norm_of_nonneg (div_pos (ha n) he_pos).le, div_mul_cancel₀ _ he_pos.ne']
  · rw [weakSpaceClusterPt_zero_iff_forall_finset_lt]
    intro s ε hε N₀
    have hφ_sum : ∀ (k : ℕ) (φ : StrongDual ℝ X),
        ∑ j : Fin (N (k + 1) - N k), φ (e k j.1) ^ 2 ≤ (9 / 4 : ℝ) * ‖φ‖ ^ 2 := fun k φ ↦ by
      let u : EuclideanSpace ℝ (Fin (N (k + 1) - N k)) := WithLp.toLp 2 (fun j ↦ φ (e k j.1))
      have hu_eq : u = ∑ j : Fin (N (k + 1) - N k),
          φ (e k j.1) • EuclideanSpace.single j (1 : ℝ) := by
        ext j
        simp [u, Finset.sum_apply, Pi.single_apply]
      have hTu : T k u = ∑ j : Fin (N (k + 1) - N k), φ (e k j.1) • e k j.1 := by
        rw [hu_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        simp [e, j.2]
      have hval : φ (T k u) = ∑ j : Fin (N (k + 1) - N k), φ (e k j.1) ^ 2 := by
        rw [hTu, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, sq]
      have hbd : ∑ j : Fin (N (k + 1) - N k), φ (e k j.1) ^ 2 ≤
          (3 / 2 : ℝ) * ‖φ‖ * √(∑ j : Fin (N (k + 1) - N k), φ (e k j.1) ^ 2) := by
        conv_lhs => rw [← hval]
        calc φ (T k u) ≤ |φ (T k u)| := le_abs_self _
          _ ≤ ‖φ‖ * ‖T k u‖ := φ.le_opNorm _
          _ ≤ ‖φ‖ * ((3 / 2 : ℝ) * ‖u‖) :=
              mul_le_mul_of_nonneg_left (hT k u).2 (norm_nonneg φ)
          _ = (3 / 2 : ℝ) * ‖φ‖ * ‖u‖ := by ring
          _ = (3 / 2 : ℝ) * ‖φ‖ * √(∑ j : Fin (N (k + 1) - N k), φ (e k j.1) ^ 2) := by
              congr 1
              rw [← Real.sqrt_sq (norm_nonneg u), EuclideanSpace.norm_sq_eq]
              simp [u]
      set S : ℝ := ∑ j : Fin (N (k + 1) - N k), φ (e k j.1) ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hsq_bd : S ^ 2 ≤ ((3 / 2 : ℝ) * ‖φ‖) ^ 2 * S := by
        have h1 : S ^ 2 ≤ ((3 / 2 : ℝ) * ‖φ‖ * √S) ^ 2 := pow_le_pow_left₀ hS_nn hbd 2
        rwa [mul_pow, Real.sq_sqrt hS_nn] at h1
      rcases hS_nn.eq_or_lt with hS0 | hSpos
      · rw [← hS0]; positivity
      · have hle : S ≤ ((3 / 2 : ℝ) * ‖φ‖) ^ 2 := by nlinarith
        linarith [show ((3 / 2 : ℝ) * ‖φ‖) ^ 2 = (9 / 4 : ℝ) * ‖φ‖ ^ 2 by ring]
    let C : ℝ := 9 * ∑ φ ∈ s, ‖φ‖ ^ 2
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (C / ε ^ 2)
    let k : ℕ := max N₀ k₀
    have hk_le : N₀ ≤ k := le_max_left _ _
    have hk_gt : C < ε ^ 2 * (k + 1 : ℝ) := by
      have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have h1 : C / ε ^ 2 < (k + 1 : ℝ) := hk₀.trans (by linarith)
      rwa [div_lt_iff₀ (sq_pos_of_pos hε), mul_comm] at h1
    have hblock_le : ∑ j : Fin (N (k + 1) - N k), ((a (N k + j.1)) ^ 2)⁻¹ *
        ∑ φ ∈ s, φ (x (N k + j.1)) ^ 2 ≤ C := by
      have hx_term : ∀ (j : Fin (N (k + 1) - N k)) (φ : StrongDual ℝ X),
          ((a (N k + j.1)) ^ 2)⁻¹ * φ (x (N k + j.1)) ^ 2 ≤ 4 * φ (e k j.1) ^ 2 := by
        intro j φ
        have hmem_le : N k ≤ N k + j.1 := Nat.le_add_right _ _
        have hmem_lt : N k + j.1 < N (k + 1) := by have := j.2; omega
        have hbk : blockOf N hN_mono (N k + j.1) = k :=
          blockOf_eq_of_mem_Ico hN0 hN_mono hmem_le hmem_lt
        have hxj : x (N k + j.1) = (a (N k + j.1) / ‖e k j.1‖) • e k j.1 := by
          simp only [x, hbk, Nat.add_sub_cancel_left]
        rw [hxj, map_smul, smul_eq_mul, mul_pow, div_pow]
        have ha_ne : a (N k + j.1) ≠ 0 := (ha _).ne'
        have he_pos : 0 < ‖e k j.1‖ := lt_of_lt_of_le (by norm_num) (he_low k j)
        have hinv_e2 : (‖e k j.1‖ ^ 2)⁻¹ ≤ 4 := by
          have he2 : (1 / 4 : ℝ) ≤ ‖e k j.1‖ ^ 2 := by nlinarith [he_low k j]
          rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
        calc ((a (N k + j.1)) ^ 2)⁻¹ * (a (N k + j.1) ^ 2 / ‖e k j.1‖ ^ 2 * φ (e k j.1) ^ 2)
            = (‖e k j.1‖ ^ 2)⁻¹ * φ (e k j.1) ^ 2 := by field_simp [ha_ne, he_pos.ne']
          _ ≤ 4 * φ (e k j.1) ^ 2 := mul_le_mul_of_nonneg_right hinv_e2 (sq_nonneg _)
      calc ∑ j : Fin (N (k + 1) - N k), ((a (N k + j.1)) ^ 2)⁻¹ * ∑ φ ∈ s, φ (x (N k + j.1)) ^ 2
          = ∑ j : Fin (N (k + 1) - N k), ∑ φ ∈ s,
              ((a (N k + j.1)) ^ 2)⁻¹ * φ (x (N k + j.1)) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin (N (k + 1) - N k), ∑ φ ∈ s, 4 * φ (e k j.1) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun φ _ ↦ hx_term j φ
        _ = 4 * ∑ φ ∈ s, ∑ j : Fin (N (k + 1) - N k), φ (e k j.1) ^ 2 := by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun φ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ 4 * ∑ φ ∈ s, (9 / 4 : ℝ) * ‖φ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun φ _ ↦ hφ_sum k φ) (by norm_num)
        _ = C := by rw [← Finset.mul_sum]; dsimp only [C]; ring
    have hex_j : ∃ j : Fin (N (k + 1) - N k), ∑ φ ∈ s, φ (x (N k + j.1)) ^ 2 < ε ^ 2 := by
      by_contra hge
      push Not at hge
      have hsum_ico : (k + 1 : ℝ) ≤
          ∑ j : Fin (N (k + 1) - N k), ((a (N k + j.1)) ^ 2)⁻¹ := by
        refine (hN_sum k).trans_eq ?_
        rw [Finset.sum_Ico_eq_sum_range]
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ ((a (N k + j)) ^ 2)⁻¹) (N (k + 1) - N k)).symm
      have hcontr : ε ^ 2 * (k + 1 : ℝ) ≤ C := calc
        ε ^ 2 * (k + 1 : ℝ)
            ≤ ε ^ 2 * ∑ j : Fin (N (k + 1) - N k), ((a (N k + j.1)) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_left hsum_ico (sq_nonneg ε)
        _ = ∑ j : Fin (N (k + 1) - N k), ((a (N k + j.1)) ^ 2)⁻¹ * ε ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ ≤ ∑ j : Fin (N (k + 1) - N k), ((a (N k + j.1)) ^ 2)⁻¹ *
              ∑ φ ∈ s, φ (x (N k + j.1)) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hge j)
              (inv_nonneg.mpr (sq_nonneg _))
        _ ≤ C := hblock_le
      linarith
    obtain ⟨j, hj_lt⟩ := hex_j
    refine ⟨N k + j.1, hk_le.trans ((hN_mono.id_le k).trans (Nat.le_add_right _ _)), fun φ hφ ↦ ?_⟩
    have hsq_lt : φ (x (N k + j.1)) ^ 2 < ε ^ 2 :=
      (Finset.single_le_sum (fun ψ _ ↦ sq_nonneg (ψ (x (N k + j.1)))) hφ).trans_lt hj_lt
    rwa [← sq_lt_sq₀ (abs_nonneg _) hε.le, sq_abs]

/-- **Dvoretzky dual acceptability**: for every infinite-dimensional
real normed space `X`, any positive sequence `a` with `∑ n, (a n)⁻² = ∞` is `X^*`-acceptable. -/
theorem isAcceptable_strongDual_of_not_summable_sq_inv {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) (a : ℕ → ℝ)
    (ha : ∀ n, 0 < a n) (hdiv : ¬ Summable (fun n ↦ ((a n) ^ 2)⁻¹)) :
    IsAcceptable (StrongDual ℝ X) a :=
  isAcceptable_of_not_summable_sq_inv (not_finiteDimensional_strongDual hX) a ha hdiv

/-- **Dvoretzky weak-star acceptability**: for every infinite-dimensional
real normed space `X`, any positive sequence `a` with `∑ n, (a n)⁻² = ∞` is
`(w^*, X^*)`-acceptable. -/
theorem isWeakStarAcceptable_of_not_summable_sq_inv {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (hX : ¬ FiniteDimensional ℝ X) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hdiv : ¬ Summable (fun n ↦ ((a n) ^ 2)⁻¹)) :
    IsWeakStarAcceptable X a :=
  isWeakStarAcceptable_of_isAcceptable_strongDual
    (isAcceptable_strongDual_of_not_summable_sq_inv hX a ha hdiv)

end HilbertAndDvoretzky

/-! ### 3. Ball's Plank, `ℓ_∞`, Lemma 2.7, and `ℓ₁^* = ℓ_∞` -/

section PlankAndLInf

/-- **Keith Ball's real Banach plank obstruction**: every
`(w^*, X^*)`-acceptable sequence `a` on a real Banach space `X` satisfies `∑ n, (a n)⁻¹ = ∞`. -/
theorem not_summable_inv_of_isWeakStarAcceptable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {a : ℕ → ℝ} (h : IsWeakStarAcceptable X a) :
    ¬ Summable (fun n ↦ (a n)⁻¹) := by
  intro hsum
  obtain ⟨ha, x, hx_norm, hx_cl⟩ := isWeakStarAcceptable_iff.mp h
  let φ : ℕ → StrongDual ℝ X := fun n ↦ (a n)⁻¹ • x n
  have hφ : ∀ n, ‖φ n‖ = 1 := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (ha n)).le, hx_norm n,
      inv_mul_cancel₀ (ha n).ne']
  set R : ℝ := ∑' n, (a n)⁻¹
  have hR_nn : 0 ≤ R := tsum_nonneg fun n ↦ (inv_pos.mpr (ha n)).le
  have hR1_pos : 0 < R + 1 := by linarith
  let w : ℕ → ℝ := fun n ↦ (a n)⁻¹ / (R + 1)
  have hw : ∀ n, 0 ≤ w n := fun n ↦ div_nonneg (inv_pos.mpr (ha n)).le hR1_pos.le
  have hw_sum : Summable w := hsum.div_const (R + 1)
  have hlt : ∑' n, w n < 1 := by
    rw [show ∑' n, w n = R / (R + 1) from tsum_div_const, div_lt_one hR1_pos]
    linarith
  obtain ⟨z, _, hz⟩ := NormedSpace.exists_mem_closedBall_abs_sub_gt_of_countable
    φ hφ (fun _ ↦ 0) w hw hw_sum hlt
  let v : X := (R + 1) • z
  have hv_gt : ∀ n, 1 < |x n v| := fun n ↦ by
    have hn := hz n
    simp only [sub_zero, φ, smul_apply, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr (ha n)), w] at hn
    have hmul := mul_lt_mul_of_pos_left hn (mul_pos (ha n) hR1_pos)
    have ha_ne : a n ≠ 0 := (ha n).ne'
    have hR1_ne : R + 1 ≠ 0 := hR1_pos.ne'
    calc (1 : ℝ) = a n * (R + 1) * ((a n)⁻¹ / (R + 1)) := by field_simp [ha_ne, hR1_ne]
      _ < a n * (R + 1) * ((a n)⁻¹ * |x n z|) := hmul
      _ = |x n v| := by
        simp only [v, map_smul, smul_eq_mul, abs_mul, abs_of_pos hR1_pos]
        field_simp [ha_ne]
  rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hx_cl
  obtain ⟨n, _, hn⟩ := hx_cl {v} 1 zero_lt_one 0
  have hlt1 : |x n v| < 1 := by simpa using hn v (Finset.mem_singleton_self v)
  linarith [hv_gt n]

/-- **Weak acceptability obstruction**: every `X`-acceptable sequence `a`
on a real normed space `X` satisfies `∑ n, (a n)⁻¹ = ∞` (via `inclusionInDoubleDual`). -/
theorem not_summable_inv_of_isAcceptable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {a : ℕ → ℝ} (h : IsAcceptable X a) :
    ¬ Summable (fun n ↦ (a n)⁻¹) := by
  obtain ⟨ha, x, hx_norm, hx_cl⟩ := isAcceptable_iff.mp h
  refine not_summable_inv_of_isWeakStarAcceptable (X := StrongDual ℝ X) ?_
  refine isWeakStarAcceptable_iff.mpr
    ⟨ha, fun n ↦ NormedSpace.inclusionInDoubleDual ℝ X (x n), fun n ↦ ?_, ?_⟩
  · have hnorm : ‖(NormedSpace.inclusionInDoubleDualLi ℝ (E := X)) (x n)‖ = ‖x n‖ :=
      (NormedSpace.inclusionInDoubleDualLi ℝ (E := X)).norm_map (x n)
    change ‖NormedSpace.inclusionInDoubleDual ℝ X (x n)‖ = ‖x n‖ at hnorm
    rw [hnorm, hx_norm n]
  · rw [weakDualClusterPt_zero_iff_forall_finset_lt]
    rw [weakSpaceClusterPt_zero_iff_forall_finset_lt] at hx_cl
    intro s ε hε N
    obtain ⟨n, hnN, hn_lt⟩ := hx_cl s ε hε N
    refine ⟨n, hnN, fun φ hφ ↦ ?_⟩
    simpa only [StrongDual.toWeakDual_apply, NormedSpace.dual_def] using hn_lt φ hφ

/-- **Characterization of acceptability when `ℓ_∞` is finitely representable**: if
`lp (fun _ : ℕ ↦ ℝ) ∞` is finitely representable in `X`, then a positive sequence `a` is
`X`-acceptable iff `∑ n, (a n)⁻¹` diverges. -/
theorem isAcceptable_iff_not_summable_inv_of_finitelyRepresentable_lp_top
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hFR : TauCeti.FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) X)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    IsAcceptable X a ↔ ¬ Summable (fun n ↦ (a n)⁻¹) := by
  classical
  refine ⟨not_summable_inv_of_isAcceptable, fun hdiv ↦ ?_⟩
  obtain ⟨N, hN0, hN_mono, hN_sum⟩ :=
    exists_strictMono_block_sum_ge (fun n ↦ inv_nonneg.mpr (ha n).le) hdiv
  have hpi : ∀ k : ℕ, ∃ T : PiLp ∞ (fun _ : Fin (N (k + 1) - N k) ↦ ℝ) →L[ℝ] X,
      ∀ u, (1 / 2 : ℝ) * ‖u‖ ≤ ‖T u‖ ∧ ‖T u‖ ≤ (3 / 2 : ℝ) * ‖u‖ := fun k ↦ by
    obtain ⟨T, hT⟩ := (TauCeti.finitelyRepresentable_lp_iff.mp hFR) (N (k + 1) - N k)
      (ε := 1 / 2) (by norm_num)
    exact ⟨T, fun u ↦ ⟨by linarith [(hT u).1], by linarith [(hT u).2]⟩⟩
  choose T hT using hpi
  let e : ℕ → ℕ → X := fun k m ↦
    if hm : m < N (k + 1) - N k then T k (PiLp.single ∞ ⟨m, hm⟩ (1 : ℝ)) else 0
  have he_low : ∀ (k : ℕ) (j : Fin (N (k + 1) - N k)), (1 / 2 : ℝ) ≤ ‖e k j.1‖ := fun k j ↦ by
    have h1 := (hT k (PiLp.single ∞ j (1 : ℝ))).1
    simpa [e, j.2, PiLp.norm_single] using h1
  let x : ℕ → X := fun n ↦
    let k := blockOf N hN_mono n
    (a n / ‖e k (n - N k)‖) • e k (n - N k)
  refine isAcceptable_iff.mpr ⟨ha, x, fun n ↦ ?_, ?_⟩
  · dsimp only [x]
    set k := blockOf N hN_mono n
    have hspec := blockOf_spec hN0 hN_mono n
    let j : Fin (N (k + 1) - N k) := ⟨n - N k, Nat.sub_lt_sub_right hspec.1 hspec.2⟩
    have he_pos : 0 < ‖e k (n - N k)‖ := lt_of_lt_of_le (by norm_num) (he_low k j)
    rw [norm_smul, Real.norm_of_nonneg (div_pos (ha n) he_pos).le, div_mul_cancel₀ _ he_pos.ne']
  · rw [weakSpaceClusterPt_zero_iff_forall_finset_lt]
    intro s ε hε N₀
    have hφ_sum : ∀ (k : ℕ) (φ : StrongDual ℝ X),
        ∑ j : Fin (N (k + 1) - N k), |φ (e k j.1)| ≤ (3 / 2 : ℝ) * ‖φ‖ := fun k φ ↦ by
      let θ : Fin (N (k + 1) - N k) → ℝ := fun j ↦ if 0 ≤ φ (e k j.1) then 1 else -1
      let u : PiLp ∞ (fun _ : Fin (N (k + 1) - N k) ↦ ℝ) := WithLp.toLp ∞ θ
      have hne_fin : Nonempty (Fin (N (k + 1) - N k)) :=
        ⟨⟨0, Nat.sub_pos_of_lt (hN_mono.lt_iff_lt.mpr (Nat.lt_succ_self k))⟩⟩
      have hu_norm : ‖u‖ ≤ 1 := by
        rw [PiLp.norm_eq_ciSup]
        refine ciSup_le fun j ↦ ?_
        change |θ j| ≤ 1
        dsimp only [θ]
        split_ifs <;> norm_num
      have hu_eq : u = ∑ j : Fin (N (k + 1) - N k), θ j • PiLp.single ∞ j (1 : ℝ) := by
        ext j
        simp [u, Finset.sum_apply, Pi.single_apply]
      have hTu : T k u = ∑ j : Fin (N (k + 1) - N k), θ j • e k j.1 := by
        rw [hu_eq, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        simp [e, j.2]
      have hval : φ (T k u) = ∑ j : Fin (N (k + 1) - N k), |φ (e k j.1)| := by
        rw [hTu, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
        dsimp only [θ]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]
      calc ∑ j : Fin (N (k + 1) - N k), |φ (e k j.1)| = φ (T k u) := hval.symm
        _ ≤ |φ (T k u)| := le_abs_self _
        _ ≤ ‖φ‖ * ‖T k u‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * ((3 / 2 : ℝ) * ‖u‖) :=
            mul_le_mul_of_nonneg_left (hT k u).2 (norm_nonneg φ)
        _ ≤ ‖φ‖ * ((3 / 2 : ℝ) * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_norm (by norm_num))
              (norm_nonneg φ)
        _ = (3 / 2 : ℝ) * ‖φ‖ := by ring
    let C : ℝ := 3 * ∑ φ ∈ s, ‖φ‖
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (C / ε)
    let k : ℕ := max N₀ k₀
    have hk_le : N₀ ≤ k := le_max_left _ _
    have hk_gt : C < ε * (k + 1 : ℝ) := by
      have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have h1 : C / ε < (k + 1 : ℝ) := hk₀.trans (by linarith)
      rwa [div_lt_iff₀ hε, mul_comm] at h1
    have hblock_le : ∑ j : Fin (N (k + 1) - N k), (a (N k + j.1))⁻¹ *
        ∑ φ ∈ s, |φ (x (N k + j.1))| ≤ C := by
      have hx_term : ∀ (j : Fin (N (k + 1) - N k)) (φ : StrongDual ℝ X),
          (a (N k + j.1))⁻¹ * |φ (x (N k + j.1))| ≤ 2 * |φ (e k j.1)| := by
        intro j φ
        have hmem_le : N k ≤ N k + j.1 := Nat.le_add_right _ _
        have hmem_lt : N k + j.1 < N (k + 1) := by have := j.2; omega
        have hbk : blockOf N hN_mono (N k + j.1) = k :=
          blockOf_eq_of_mem_Ico hN0 hN_mono hmem_le hmem_lt
        have hxj : x (N k + j.1) = (a (N k + j.1) / ‖e k j.1‖) • e k j.1 := by
          simp only [x, hbk, Nat.add_sub_cancel_left]
        have he_pos : 0 < ‖e k j.1‖ := lt_of_lt_of_le (by norm_num) (he_low k j)
        rw [hxj, map_smul, smul_eq_mul, abs_mul,
          abs_of_pos (div_pos (ha (N k + j.1)) he_pos)]
        have ha_ne : a (N k + j.1) ≠ 0 := (ha _).ne'
        have hinv_e : ‖e k j.1‖⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ he_pos]; linarith [he_low k j]
        calc (a (N k + j.1))⁻¹ * (a (N k + j.1) / ‖e k j.1‖ * |φ (e k j.1)|)
            = ‖e k j.1‖⁻¹ * |φ (e k j.1)| := by field_simp [ha_ne]
          _ ≤ 2 * |φ (e k j.1)| := mul_le_mul_of_nonneg_right hinv_e (abs_nonneg _)
      calc ∑ j : Fin (N (k + 1) - N k), (a (N k + j.1))⁻¹ * ∑ φ ∈ s, |φ (x (N k + j.1))|
          = ∑ j : Fin (N (k + 1) - N k), ∑ φ ∈ s,
              (a (N k + j.1))⁻¹ * |φ (x (N k + j.1))| :=
            Finset.sum_congr rfl fun j _ ↦ Finset.mul_sum _ _ _
        _ ≤ ∑ j : Fin (N (k + 1) - N k), ∑ φ ∈ s, 2 * |φ (e k j.1)| :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun φ _ ↦ hx_term j φ
        _ = 2 * ∑ φ ∈ s, ∑ j : Fin (N (k + 1) - N k), |φ (e k j.1)| := by
            rw [Finset.sum_comm, Finset.mul_sum]
            exact Finset.sum_congr rfl fun φ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ φ ∈ s, (3 / 2 : ℝ) * ‖φ‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun φ _ ↦ hφ_sum k φ) (by norm_num)
        _ = C := by rw [← Finset.mul_sum]; dsimp only [C]; ring
    have hex_j : ∃ j : Fin (N (k + 1) - N k), ∑ φ ∈ s, |φ (x (N k + j.1))| < ε := by
      by_contra hge
      push Not at hge
      have hsum_ico : (k + 1 : ℝ) ≤
          ∑ j : Fin (N (k + 1) - N k), (a (N k + j.1))⁻¹ := by
        refine (hN_sum k).trans_eq ?_
        rw [Finset.sum_Ico_eq_sum_range]
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ (a (N k + j))⁻¹) (N (k + 1) - N k)).symm
      have hcontr : ε * (k + 1 : ℝ) ≤ C := calc
        ε * (k + 1 : ℝ)
            ≤ ε * ∑ j : Fin (N (k + 1) - N k), (a (N k + j.1))⁻¹ :=
              mul_le_mul_of_nonneg_left hsum_ico hε.le
        _ = ∑ j : Fin (N (k + 1) - N k), (a (N k + j.1))⁻¹ * ε := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        _ ≤ ∑ j : Fin (N (k + 1) - N k), (a (N k + j.1))⁻¹ * ∑ φ ∈ s, |φ (x (N k + j.1))| :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hge j)
              (inv_nonneg.mpr (ha _).le)
        _ ≤ C := hblock_le
      linarith
    obtain ⟨j, hj_lt⟩ := hex_j
    refine ⟨N k + j.1, hk_le.trans ((hN_mono.id_le k).trans (Nat.le_add_right _ _)), fun φ hφ ↦ ?_⟩
    exact (Finset.single_le_sum (fun ψ _ ↦ abs_nonneg (ψ (x (N k + j.1)))) hφ).trans_lt hj_lt

/-- **Weak-star cluster criterion under weak-star absolute summability**: if
`g : ℕ → StrongDual ℝ X` satisfies `∑' m, |g m x| ≤ C * ‖x‖` for all `x : X`, and `a : ℕ → ℝ`
is positive with `∑ n, (a n)⁻¹ = ∞`, then `0` is a weak-star cluster point of `(a n • g n)`. -/
theorem clusterPt_zero_smul_of_tsum_abs_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (g : ℕ → StrongDual ℝ X)
    (hA : ∃ C : ℝ, 0 < C ∧ ∀ x : X, Summable (fun m ↦ |g m x|) ∧ ∑' m, |g m x| ≤ C * ‖x‖)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hdiv : ¬ Summable (fun n ↦ (a n)⁻¹)) :
    ClusterPt (0 : WeakDual ℝ X)
      (Filter.map (fun n ↦ StrongDual.toWeakDual (a n • g n)) Filter.atTop) := by
  obtain ⟨C, hC_pos, hC⟩ := hA
  rw [weakDualClusterPt_zero_iff_forall_finset_lt]
  intro s ε hε N
  have hnot_ge : ¬ ∀ n ≥ N, ε ≤ ∑ v ∈ s, |a n * g n v| := by
    intro hge
    have htail_div : ¬ Summable (fun m : ℕ ↦ (a (m + N))⁻¹) :=
      (summable_nat_add_iff (f := fun m ↦ (a m)⁻¹) N).not.mpr hdiv
    have htail_tend := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun m ↦ (inv_pos.mpr (ha (m + N))).le)).mp htail_div
    let M : ℝ := C * ∑ v ∈ s, ‖v‖
    obtain ⟨K, hK⟩ := (htail_tend.eventually (Filter.eventually_gt_atTop (M / ε))).exists
    have hK_pos : 0 < ∑ j ∈ Finset.range K, (a (j + N))⁻¹ := by
      rcases eq_or_ne K 0 with rfl | hK0
      · simp only [Finset.range_zero, Finset.sum_empty] at hK
        have hM_nn : 0 ≤ M / ε := div_nonneg
          (mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) hε.le
        linarith
      · exact Finset.sum_pos (fun j _ ↦ inv_pos.mpr (ha (j + N)))
          ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hK0)⟩
    have hlow : ε * ∑ j ∈ Finset.range K, (a (j + N))⁻¹ ≤
        ∑ j ∈ Finset.range K, (a (j + N))⁻¹ * ∑ v ∈ s, |a (j + N) * g (j + N) v| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm ε _]
      exact mul_le_mul_of_nonneg_left (hge (j + N) (Nat.le_add_left N j))
        (inv_pos.mpr (ha (j + N))).le
    have hup : ∑ j ∈ Finset.range K, (a (j + N))⁻¹ * ∑ v ∈ s, |a (j + N) * g (j + N) v| ≤
        M := calc
      ∑ j ∈ Finset.range K, (a (j + N))⁻¹ * ∑ v ∈ s, |a (j + N) * g (j + N) v|
          = ∑ j ∈ Finset.range K, ∑ v ∈ s, |g (j + N) v| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [abs_mul, abs_of_pos (ha (j + N)), inv_mul_cancel_left₀ (ha (j + N)).ne']
        _ = ∑ v ∈ s, ∑ j ∈ Finset.range K, |g (j + N) v| := Finset.sum_comm
        _ ≤ ∑ v ∈ s, ∑' m, |g m v| := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            have hico : ∑ j ∈ Finset.range K, |g (j + N) v| =
                ∑ m ∈ Finset.Ico N (N + K), |g m v| := by
              simpa only [Nat.add_sub_cancel_left, add_comm] using
                (Finset.sum_Ico_eq_sum_range (fun m ↦ |g m v|) N (N + K)).symm
            rw [hico]
            exact (hC v).1.sum_le_tsum _ fun _ _ ↦ abs_nonneg _
        _ ≤ ∑ v ∈ s, C * ‖v‖ := Finset.sum_le_sum fun v _ ↦ (hC v).2
        _ = M := (Finset.mul_sum _ _ _).symm
    have hlt_M : M < ε * ∑ j ∈ Finset.range K, (a (j + N))⁻¹ := by
      rwa [← div_lt_iff₀' hε]
    linarith
  push Not at hnot_ge
  obtain ⟨n, hnN, hn_lt⟩ := hnot_ge
  refine ⟨n, hnN, fun v hv ↦ ?_⟩
  simp only [StrongDual.toWeakDual_apply, smul_apply, smul_eq_mul]
  exact (Finset.single_le_sum (fun u _ ↦ abs_nonneg (a n * g n u)) hv).trans_lt hn_lt

/-- **Uniform boundedness equivalence for weak-star absolute convergence**:
in a real Banach space `X`, pointwise absolute summability `∀ x, Summable (fun m ↦ |g m x|)` is
equivalent to the uniform operator bound `∃ C > 0, ∀ x, ... ∧ ∑' m, |g m x| ≤ C * ‖x‖`. -/
theorem forall_summable_abs_iff_exists_tsum_abs_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (g : ℕ → StrongDual ℝ X) :
    (∀ x : X, Summable (fun m ↦ |g m x|)) ↔
      ∃ C : ℝ, 0 < C ∧ ∀ x : X, Summable (fun m ↦ |g m x|) ∧ ∑' m, |g m x| ≤ C * ‖x‖ := by
  refine ⟨fun hsum ↦ ?_, fun ⟨_, _, hC⟩ x ↦ (hC x).1⟩
  let T : ℕ → X →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 := fun N ↦
    ∑ m ∈ Finset.range N, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ ↦ ℝ) 1 m).comp (g m)
  have hT_norm : ∀ (N : ℕ) (x : X), ‖T N x‖ = ∑ m ∈ Finset.range N, |g m x| := fun N x ↦ by
    simpa [T, Real.norm_eq_abs] using
      lp.norm_sum_single (p := 1) (by simp) (fun m ↦ g m x) (Finset.range N)
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus (g := T) fun x ↦ ⟨∑' m, |g m x|, fun N ↦
    (hT_norm N x).trans_le ((hsum x).sum_le_tsum _ fun _ _ ↦ abs_nonneg _)⟩
  refine ⟨max C₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x ↦ ⟨hsum x, ?_⟩⟩
  refine le_of_tendsto (hsum x).hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun N ↦ ?_)
  rw [← hT_norm N x]
  exact ((T N).le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((hC₀ N).trans (le_max_left _ _)) (norm_nonneg x))

/-- Concrete finite representability of `ℓ_∞(ℕ, ℝ)` in `(ℓ₁(ℕ, ℝ))^*` via the canonical
isometric duality `lp.dualEquiv`. -/
theorem finitelyRepresentable_lp_top_strongDual_lp_one :
    TauCeti.FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)
      (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)) :=
  (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).toLinearIsometry.finitelyRepresentable

/-- **Dual `ℓ_∞` weak-star acceptability characterization**:
if `lp (fun _ : ℕ ↦ ℝ) ∞` is finitely representable in `StrongDual ℝ E` (with `E` complete), then
for any positive sequence `a : ℕ → ℝ`, the following are equivalent:
1. `a` is `(w^*, E^*)`-acceptable;
2. `0` is a weak-star cluster point of `lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (a n • e n)` in
   `WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1)`;
3. `∑ n, (a n)⁻¹` diverges. -/
theorem isWeakStarAcceptable_of_finitelyRepresentable_lp_top_tfae {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hFR : TauCeti.FinitelyRepresentable ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) (StrongDual ℝ E))
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    List.TFAE
      [IsWeakStarAcceptable E a,
       ClusterPt (0 : WeakDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1))
         (Filter.map (fun n ↦ StrongDual.toWeakDual
           (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (a n • lp.single ∞ n (1 : ℝ)))) Filter.atTop),
       ¬ Summable (fun n ↦ (a n)⁻¹)] := by
  let g : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 1) := fun n ↦
    lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top (lp.single ∞ n (1 : ℝ))
  tfae_have 1 → 3 := not_summable_inv_of_isWeakStarAcceptable
  tfae_have 3 → 1 := fun hdiv ↦
    isWeakStarAcceptable_of_isAcceptable_strongDual
      ((isAcceptable_iff_not_summable_inv_of_finitelyRepresentable_lp_top
        hFR a ha).mpr hdiv)
  tfae_have 2 → 3 := fun hcl ↦ by
    refine not_summable_inv_of_isWeakStarAcceptable
      (X := lp (fun _ : ℕ ↦ ℝ) 1) ?_
    refine isWeakStarAcceptable_iff.mpr ⟨ha, fun n ↦ a n • g n, fun n ↦ ?_, ?_⟩
    · dsimp only [g]
      rw [← map_smul, (lp.dualEquiv ℝ ℕ ∞ 1 ENNReal.one_ne_top).norm_map, norm_smul,
        Real.norm_of_nonneg (ha n).le, lp.norm_single (by simp : (0 : ℝ≥0∞) < ∞),
        norm_one, mul_one]
    · simpa only [g, map_smul] using hcl
  tfae_have 3 → 2 := fun hdiv ↦ by
    have hA : ∃ C : ℝ, 0 < C ∧ ∀ x : lp (fun _ : ℕ ↦ ℝ) 1,
        Summable (fun m ↦ |g m x|) ∧ ∑' m, |g m x| ≤ C * ‖x‖ := by
      refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
      have hgm : ∀ m, g m x = x m := fun m ↦ by
        simp only [g, lp.dualEquiv_apply, lp.single_apply, Pi.single_apply, ite_mul, one_mul,
          zero_mul, tsum_ite_eq]
      have hhas := lp.hasSum_norm_one x
      simp_rw [hgm, ← Real.norm_eq_abs]
      exact ⟨hhas.summable, by rw [hhas.tsum_eq, one_mul]⟩
    simpa only [g, map_smul] using clusterPt_zero_smul_of_tsum_abs_le g hA a ha hdiv
  tfae_finish

end PlankAndLInf

/-! ### 4. Concrete infinite-dimensional non-vacuity and separation witnesses -/

section Witnesses

private lemma not_summable_nat_succ_inv : ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  have h :=
    mt (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 1).mp Real.not_summable_natCast_inv
  simpa only [Nat.cast_add, Nat.cast_one] using h

private lemma summable_nat_succ_sq_inv : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
  have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by norm_num)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

/-- Positive witness on `ℓ₁(ℕ, ℝ)`: `a n = n + 1` is `(w^*, ℓ₁^*)`-acceptable. -/
theorem isWeakStarAcceptable_lp_one_nat_succ :
    IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) 1) (fun n : ℕ ↦ (n : ℝ) + 1) :=
  ((isWeakStarAcceptable_of_finitelyRepresentable_lp_top_tfae
    finitelyRepresentable_lp_top_strongDual_lp_one
    (fun n : ℕ ↦ (n : ℝ) + 1) (fun _ ↦ by positivity)).out 1 3).mpr
    not_summable_nat_succ_inv

/-- Negative separation witness on `ℓ₂(ℕ, ℝ)`: `a n = n + 1` is NOT `(w^*, ℓ₂^*)`-acceptable,
separating `ℓ₁` from `ℓ₂` acceptability. -/
theorem not_isWeakStarAcceptable_lp_two_nat_succ :
    ¬ IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) 2) (fun n : ℕ ↦ (n : ℝ) + 1) := by
  let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hiff := (isWeakStarAcceptable_hilbert_tfae e (fun n : ℕ ↦ (n : ℝ) + 1)
    (fun _ ↦ by positivity)).out 1 3
  exact fun h ↦ hiff.mp h summable_nat_succ_sq_inv

/-- Positive witness on `ℓ₂(ℕ, ℝ)`: `a n = √(n + 1)` is `(w^*, ℓ₂^*)`-acceptable. -/
theorem isWeakStarAcceptable_lp_two_sqrt_nat_succ :
    IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) 2)
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) := by
  let e : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ _)
  have hiff := (isWeakStarAcceptable_hilbert_tfae e
    (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1))
    (fun _ ↦ Real.sqrt_pos.mpr (by positivity))).out 1 3
  refine hiff.mpr ?_
  simpa only [Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) zero_le_one)] using
    not_summable_nat_succ_inv

/-- Positive witness on `ℓ₂(ℕ, ℝ)`: `a n = √(n + 1)` is `ℓ₂`-acceptable. -/
theorem isAcceptable_lp_two_sqrt_nat_succ :
    IsAcceptable (lp (fun _ : ℕ ↦ ℝ) 2)
      (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)) := by
  classical
  obtain ⟨ha, f, hf_norm, hf_cl⟩ :=
    isWeakStarAcceptable_iff.mp isWeakStarAcceptable_lp_two_sqrt_nat_succ
  let Φ := InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
  refine isAcceptable_iff.mpr ⟨ha, fun n ↦ Φ.symm (f n), fun n ↦ ?_, ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hf_norm n]
  · rw [weakSpaceClusterPt_zero_iff_forall_finset_lt]
    rw [weakDualClusterPt_zero_iff_forall_finset_lt] at hf_cl
    intro s ε hε N
    obtain ⟨n, hnN, hn_lt⟩ := hf_cl (s.image Φ.symm) ε hε N
    refine ⟨n, hnN, fun φ hφ ↦ ?_⟩
    have h1 := hn_lt (Φ.symm φ) (Finset.mem_image_of_mem _ hφ)
    have heq : φ (Φ.symm (f n)) = f n (Φ.symm φ) := by
      calc φ (Φ.symm (f n))
          = ⟪Φ.symm φ, Φ.symm (f n)⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
        _ = ⟪Φ.symm (f n), Φ.symm φ⟫_ℝ := real_inner_comm _ _
        _ = f n (Φ.symm φ) := InnerProductSpace.toDual_symm_apply
    simpa only [StrongDual.toWeakDual_apply, heq] using h1

/-- Negative refutation witness on `ℓ₁(ℕ, ℝ)`: `a n = 2 ^ n` is NOT `(w^*, ℓ₁^*)`-acceptable. -/
theorem not_isWeakStarAcceptable_lp_one_two_pow :
    ¬ IsWeakStarAcceptable (lp (fun _ : ℕ ↦ ℝ) 1) (fun n : ℕ ↦ (2 : ℝ) ^ n) := by
  intro h
  exact not_summable_inv_of_isWeakStarAcceptable h (by
    simpa only [← inv_pow, one_div] using summable_geometric_two)

end Witnesses

end Papers.arxiv_2509_20002
