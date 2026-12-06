module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_03390.ApproachingCurves
public import Papers.arxiv_2503_03390.Defs
public import Papers.arxiv_2503_03390.ParamCurve
public import Papers.arxiv_2503_03390.TriangularMethod

import Mathlib.GroupTheory.OrderOfElement
import Papers.arxiv_2503_03390.PuiseuxCovering
import Papers.arxiv_2503_03390.PuiseuxEval
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Degree Bounds, Perfect Curves, and Generalized Asymptotes of Space Curves

This module develops the degree theory of infinity branches, perfect curves, and the explicit
construction of generalized asymptotes (g-asymptotes) for Sonia Pérez-Díaz, Li-Yong Shen,
Xin-Yu Wang, and R. Magdalena-Benedicto (*Infinity Branches and Asymptotic Analysis of Algebraic
Space Curves: New Techniques and Applications*, `arXiv:2503.03390`), and upgrades Theorem
Theorem 3 to produce a full `IsGAsymptote` with exact degree `branchDegree B`. All results
are proved under standard Lean axioms.

## Main results

* `branchRamificationIndex_le_curveDegree`, `branchDegree_le_curveDegree`,
  `branchDegree_le_curveDegree_of_approachesAt`: degree inequalities
  `deg(B) ≤ ν(B) ≤ deg(C)` and `deg(B) ≤ deg(C̄)` for approaching curves.
* `remark_R_minimal_degree`: Remark 3, minimality of the degree of a
  g-asymptote among all algebraic space curves approaching `V(I)` at `B`.
* `isPerfectCurve_line`: every affine line in `ℂ³` is a perfect curve.
* `asymptotePolyX2`, `asymptotePolyX3`, `asymptoteParam`, `asymptoteIdeal`, `asymptoteBranch`:
  explicit polynomial parametrization and vanishing ideal of the truncated branch curve `C̃`
  (equations (3.2) and (3.3)).
* `isProperParam_asymptoteParam`, `branchesConverge_asymptoteBranch`,
  `isSpaceInfinityBranchOf_asymptoteIdeal`, `approachesAt_asymptoteIdeal`,
  `branchDegree_eq_of_isSpaceInfinityBranchOf_asymptoteIdeal`, `curveDegree_asymptoteIdeal_eq`,
  `isPerfectCurve_asymptoteIdeal`, `isGAsymptote_asymptoteIdeal`, `exists_gAsymptote`:
  properness, exact degree `deg(C̃) = deg(B)`, perfection, and g-asymptote existence.
* `paramCurveIdeal_truncBranchPoly_eq_asymptoteIdeal`, `theorem_T_final_isGAsymptote`:
  full `IsGAsymptote` upgrade of Theorem 3 via `paramCurveIdeal_comp_pow`.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Section 3: `isPerfectCurve_line`, `remark_R_minimal_degree`,
  `branchRamificationIndex_le_curveDegree`, `branchDegree_le_curveDegree`,
  `branchDegree_le_curveDegree_of_approachesAt`.
* Subsection 3.1 (equations (3.2), (3.3)): `asymptotePolyX2`, `asymptotePolyX3`, `asymptoteParam`,
  `asymptoteIdeal`, `asymptoteBranch`, `isProperParam_asymptoteParam`,
  `curveDegree_asymptoteIdeal_eq`, `isPerfectCurve_asymptoteIdeal`,
  `isGAsymptote_asymptoteIdeal`, `exists_gAsymptote`.
* Theorem 3: `theorem_T_final_isGAsymptote`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries ENNReal

namespace Papers.arxiv_2503_03390

/-! ### Section 1: Degree Inequalities for Infinity Branches -/

private lemma norm_invRoot_lt_of_gt_as (N : ℕ+) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r⁻¹ ^ (N : ℕ) < ‖z‖) : ‖invRoot N z‖ < r := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hr) (N : ℕ)).trans hz)
  have hpow : ‖invRoot N z‖ ^ (N : ℕ) < r ^ (N : ℕ) := by
    rw [norm_invRoot_pow N hz_ne]
    have hlt := inv_strictAnti₀ (pow_pos (inv_pos.mpr hr) (N : ℕ)) hz
    rwa [inv_pow, inv_inv] at hlt
  exact lt_of_pow_lt_pow_left₀ (N : ℕ) hr.le hpow

private lemma evalAt_pow_X_as (k : ℕ) (w : ℂ) :
    PowerSeries.evalAt (A := ℂ) ((PowerSeries.X : PowerSeries ℂ) ^ k) w = w ^ k := by
  induction k with
  | zero => simp [PowerSeries.evalAt_one]
  | succ k ih =>
    have hX : (PowerSeries.X : PowerSeries ℂ).OnOpenDisc (‖w‖ + 1) := PowerSeries.onOpenDisc_X
    rw [pow_succ, PowerSeries.OnOpenDisc.evalAt_mul (hX.pow k) hX (lt_add_one ‖w‖), ih,
      PowerSeries.evalAt_X, pow_succ]

private lemma powerSeries_shift_as {h : PowerSeries ℂ} {R : ℝ} (hh : h.OnOpenDisc R)
    {m : ℕ} (hm : ∀ j < m, PowerSeries.coeff j h = 0) :
    ∃ s : PowerSeries ℂ, s.OnOpenDisc R ∧ PowerSeries.coeff 0 s = PowerSeries.coeff m h ∧
      h = PowerSeries.X ^ m * s := by
  let s : PowerSeries ℂ := PowerSeries.mk (fun j ↦ PowerSeries.coeff (j + m) h)
  refine ⟨s, ?_, by simp [s], ?_⟩
  · rw [PowerSeries.onOpenDisc_iff]
    intro r hr hrR
    have hres := (PowerSeries.onOpenDisc_iff.mp hh) r hr hrR
    rw [PowerSeries.isRestricted_iff'] at hres ⊢
    have hsc := (hres.comp (Filter.tendsto_add_atTop_nat m)).mul_const (r ^ m)⁻¹
    rw [zero_mul] at hsc
    refine hsc.congr fun j ↦ ?_
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    simp only [s, PowerSeries.coeff_mk, Function.comp_apply, pow_add]; field_simp [hrm]
  · ext k; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · simp [s, Nat.sub_add_cancel hk]
    · exact hm k (not_le.mp hk)

private lemma eventually_branchEval_ne_of_ne {φ₁ φ₂ : TauCeti.puiseuxField ℂ}
    (h₁ : IsConvergentAtZero φ₁) (h₂ : IsConvergentAtZero φ₂) (hne : φ₁ ≠ φ₂) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → branchEval φ₁ z ≠ branchEval φ₂ z := by
  classical
  obtain ⟨N, g₁, g₂, R, hR, hd₁, hd₂, hEq₁, hEq₂⟩ := isConvergentAtZero_of_common_level h₁ h₂
  have hsub_ne : g₁ - g₂ ≠ 0 := fun h0 ↦ hne (by rw [← hEq₁, ← hEq₂, sub_eq_zero.mp h0])
  have hex : ∃ m : ℕ, PowerSeries.coeff m (g₁ - g₂) ≠ 0 := by
    by_contra h; push Not at h; exact hsub_ne (PowerSeries.ext fun m ↦ by simpa using h m)
  let m₀ : ℕ := Nat.find hex
  have hm₀_ne : PowerSeries.coeff m₀ (g₁ - g₂) ≠ 0 := Nat.find_spec hex
  have hm₀_min : ∀ j < m₀, PowerSeries.coeff j (g₁ - g₂) = 0 := fun j hj ↦ by
    by_contra hjne; exact Nat.find_min hex hj hjne
  obtain ⟨s, hs_disc, hs0, hfac⟩ := powerSeries_shift_as (hd₁.sub hd₂) hm₀_min
  have hs_cont : ContinuousAt (PowerSeries.evalAt (A := ℂ) s) 0 :=
    ((evalAt_analyticOnNhd hR hs_disc) 0 (Metric.mem_ball_self hR)).continuousAt
  have hs_eval0 : PowerSeries.evalAt (A := ℂ) s 0 ≠ 0 := by
    rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hs0]; exact hm₀_ne
  obtain ⟨δ, hδ, hδ_ne⟩ := Metric.eventually_nhds_iff.mp (hs_cont.eventually_ne hs_eval0)
  let r : ℝ := min δ R
  have hr : 0 < r := lt_min hδ hR
  refine ⟨r⁻¹ ^ (N : ℕ), pow_pos (inv_pos.mpr hr) (N : ℕ), fun z hz heq ↦ ?_⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hr) (N : ℕ)).trans hz)
  let w : ℂ := invRoot N z
  have hw_lt_r : ‖w‖ < r := norm_invRoot_lt_of_gt_as N hr hz
  have hw_lt_R : ‖w‖ < R := lt_of_lt_of_le hw_lt_r (min_le_right δ R)
  have hdiff0 : PowerSeries.evalAt (A := ℂ) (g₁ - g₂) w = 0 := by
    have hmul : z * (PowerSeries.evalAt (A := ℂ) g₁ w - PowerSeries.evalAt (A := ℂ) g₂ w) = 0 := by
      rw [mul_sub, ← evalAtInv_eq_evalAt h₁ hEq₁ z, ← evalAtInv_eq_evalAt h₂ hEq₂ z,
        ← branchEval_def, ← branchEval_def, heq, sub_self]
    rw [sub_eq_add_neg, PowerSeries.OnOpenDisc.evalAt_add hd₁ hd₂.neg hw_lt_R,
      PowerSeries.evalAt_neg, ← sub_eq_add_neg]
    exact (mul_eq_zero.mp hmul).resolve_left hz_ne
  rw [hfac, PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow m₀) hs_disc hw_lt_R,
    evalAt_pow_X_as] at hdiff0
  exact hδ_ne (by simpa [dist_zero_right] using lt_of_lt_of_le hw_lt_r (min_le_left δ R))
    ((mul_eq_zero.mp hdiff0).resolve_left (pow_ne_zero m₀ (invRoot_ne_zero N z)))

private lemma eventually_spaceBranchCoords_ne_of_ne {B₁ B₂ : SpaceInfinityBranch} (hne : B₁ ≠ B₂) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords B₁ z ≠ spaceBranchCoords B₂ z := by
  have hdisj : B₁.φ₂ ≠ B₂.φ₂ ∨ B₁.φ₃ ≠ B₂.φ₃ := by
    by_contra h; push Not at h; exact hne (SpaceInfinityBranch.ext h.1 h.2)
  rcases hdisj with h₂ | h₃
  · obtain ⟨M, hM, hneM⟩ := eventually_branchEval_ne_of_ne B₁.hconv₂ B₂.hconv₂ h₂
    exact ⟨M, hM, fun z hz heq ↦ hneM z hz (by simpa using congrFun heq 1)⟩
  · obtain ⟨M, hM, hneM⟩ := eventually_branchEval_ne_of_ne B₁.hconv₃ B₂.hconv₃ h₃
    exact ⟨M, hM, fun z hz heq ↦ hneM z hz (by simpa using congrFun heq 2)⟩

private lemma natDegree_mvPolyToPolyX2_pos_as {f : MvPolynomial (Fin 2) ℂ}
    (hf : 0 < MvPolynomial.degreeOf 1 f) : 0 < (mvPolyToPolyX2 f).natDegree := by
  have hf_ne : f ≠ 0 := by rintro rfl; simp at hf
  rw [MvPolynomial.degreeOf_eq_sup] at hf
  obtain ⟨m, hm_supp, hm_eq⟩ :=
    Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.mpr hf_ne)
      (fun m : Fin 2 →₀ ℕ ↦ m 1)
  have hcoeff_ne : (mvPolyToPolyX2 f).coeff (m 1) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (m 0)) h0
    rw [coeff_mvPolyToPolyX2, ← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero,
      Finset.sum_eq_single m] at hc
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hm_supp) hc
    · intro m' hm' hne
      rw [Finset.mem_filter] at hm'
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      have hm'0 : m' 0 ≠ m 0 := fun heq ↦ hne (by ext k; fin_cases k <;> [exact heq; exact hm'.2])
      simp [Ne.symm hm'0]
    · intro hnot
      have hmem : m ∈ f.support.filter (fun m' : Fin 2 →₀ ℕ ↦ m' 1 = m 1) :=
        Finset.mem_filter.mpr ⟨hm_supp, rfl⟩
      exact absurd hmem hnot
  exact lt_of_lt_of_le (hm_eq ▸ hf) (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)

private lemma exists_poly_eval_ne_zero_as {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, B < ‖z‖ → p.eval z ≠ 0 := by
  refine ⟨(∑ r ∈ p.roots.toFinset, ‖r‖) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos,
    fun z hz h0 ↦ ?_⟩
  have hmem : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0)
  have hle : ‖z‖ ≤ ∑ r ∈ p.roots.toFinset, ‖r‖ :=
    Finset.single_le_sum (f := fun r ↦ ‖r‖) (fun _ _ ↦ norm_nonneg _) hmem
  linarith

private lemma eventually_inter_coordZero_finite {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    (hI : IsAlgebraicSpaceCurve I) :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ →
      (spaceCurveLocus I ∩ {x : Fin 3 → ℂ | x 0 = z}).Finite := by
  classical
  obtain ⟨-, -, ⟨p₁, hp₁_mem, hp₁_deg⟩, ⟨p₂, hp₂_mem, hp₂_deg⟩⟩ :=
    (isAlgebraicSpaceCurve_iff I).mp hI
  have hlc₁ : (mvPolyToPolyX2 p₁).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (natDegree_mvPolyToPolyX2_pos_as hp₁_deg))
  have hlc₂ : (mvPolyToPolyX2 p₂).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr
      (Polynomial.ne_zero_of_natDegree_gt (natDegree_mvPolyToPolyX2_pos_as hp₂_deg))
  obtain ⟨B₁, hB₁, hne₁⟩ := exists_poly_eval_ne_zero_as hlc₁
  obtain ⟨B₂, hB₂, hne₂⟩ := exists_poly_eval_ne_zero_as hlc₂
  refine ⟨max B₁ B₂, lt_of_lt_of_le hB₁ (le_max_left _ _), fun z hz ↦ ?_⟩
  let q₁ : Polynomial ℂ := (mvPolyToPolyX2 p₁).map (Polynomial.evalRingHom z)
  let q₂ : Polynomial ℂ := (mvPolyToPolyX2 p₂).map (Polynomial.evalRingHom z)
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff (mvPolyToPolyX2 p₁).natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hne₁ z (lt_of_le_of_lt (le_max_left _ _) hz) hc
  have hq₂_ne : q₂ ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun q : Polynomial ℂ ↦ q.coeff (mvPolyToPolyX2 p₂).natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact hne₂ z (lt_of_le_of_lt (le_max_right _ _) hz) hc
  let S : Finset (ℂ × ℂ) := q₁.roots.toFinset ×ˢ q₂.roots.toFinset
  have hsub : spaceCurveLocus I ∩ {x : Fin 3 → ℂ | x 0 = z} ⊆
      (fun y : ℂ × ℂ ↦ (![z, y.1, y.2] : Fin 3 → ℂ)) '' (S : Set (ℂ × ℂ)) := by
    rintro x ⟨hxI, hx0⟩
    have hx0' : x 0 = z := hx0
    have hev₁ : q₁.eval (x 1) = 0 := by
      rw [eval_mvPolyToPolyX2]
      have h := mem_spaceCurveLocus.mp hxI _ hp₁_mem
      rw [MvPolynomial.eval_rename] at h
      have hcomp : (x ∘ (![0, 1] : Fin 2 → Fin 3)) = ![z, x 1] := by
        ext i; fin_cases i <;> [simpa using hx0'; rfl]
      rwa [hcomp] at h
    have hev₂ : q₂.eval (x 2) = 0 := by
      rw [eval_mvPolyToPolyX2]
      have h := mem_spaceCurveLocus.mp hxI _ hp₂_mem
      rw [MvPolynomial.eval_rename] at h
      have hcomp : (x ∘ (![0, 2] : Fin 2 → Fin 3)) = ![z, x 2] := by
        ext i; fin_cases i <;> [simpa using hx0'; rfl]
      rwa [hcomp] at h
    refine ⟨(x 1, x 2), ?_, by ext i; fin_cases i <;> [exact hx0'.symm; rfl; rfl]⟩
    simp only [Finset.mem_coe, S, Finset.mem_product, Multiset.mem_toFinset,
      Polynomial.mem_roots hq₁_ne, Polynomial.mem_roots hq₂_ne, Polynomial.IsRoot.def]
    exact ⟨hev₁, hev₂⟩
  exact (S.finite_toSet.image _).subset hsub

/-- The ramification index `ν(B)` of any infinity branch `B` of an algebraic space curve `V(I)` is
at most the curve degree `deg(V(I))`. -/
theorem branchRamificationIndex_le_curveDegree
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hI : IsAlgebraicSpaceCurve I) (hB : IsSpaceInfinityBranchOf I B) :
    (branchRamificationIndex B : ℕ∞) ≤ curveDegree (spaceCurveLocus I) := by
  classical
  let N : ℕ+ := branchRamificationIndex B
  have hmem_ex : ∀ j : Fin (N : ℕ), ∃ M : ℝ, 0 < M ∧
      ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords (spaceBranchConjugate B j.1) z ∈ spaceCurveLocus I :=
    fun j ↦ (isSpaceInfinityBranchOf_iff I _).mp (isSpaceInfinityBranchOf_conjugate hB j.1)
  choose M_mem hM_mem_pos hM_mem using hmem_ex
  have hsep_ex : ∀ p : Fin (N : ℕ) × Fin (N : ℕ), ∃ M : ℝ, 0 < M ∧
      (p.1 ≠ p.2 → ∀ z : ℂ, M < ‖z‖ →
        spaceBranchCoords (spaceBranchConjugate B p.1.1) z ≠
          spaceBranchCoords (spaceBranchConjugate B p.2.1) z) := fun p ↦ by
    by_cases hne : p.1 ≠ p.2
    · obtain ⟨M, hM, hsep⟩ := eventually_spaceBranchCoords_ne_of_ne
        (fun h ↦ hne (spaceBranchConjugate_injective B h))
      exact ⟨M, hM, fun _ ↦ hsep⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hne⟩
  choose M_sep hM_sep_pos hM_sep using hsep_ex
  obtain ⟨M_fin, hM_fin_pos, hfin_at⟩ := eventually_inter_coordZero_finite hI
  have hsum1 : 0 ≤ ∑ j : Fin (N : ℕ), M_mem j := Finset.sum_nonneg fun j _ ↦ (hM_mem_pos j).le
  have hsum2 : 0 ≤ ∑ p : Fin (N : ℕ) × Fin (N : ℕ), M_sep p :=
    Finset.sum_nonneg fun p _ ↦ (hM_sep_pos p).le
  let R : ℝ := M_fin + (∑ j : Fin (N : ℕ), M_mem j) +
      (∑ p : Fin (N : ℕ) × Fin (N : ℕ), M_sep p) + 1
  let z : ℂ := (R : ℂ)
  have hz_norm : ‖z‖ = R := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp only [R]; linarith)]
  have hz_gt_mem : ∀ j : Fin (N : ℕ), M_mem j < ‖z‖ := fun j ↦ by
    have hle := Finset.single_le_sum (fun i _ ↦ (hM_mem_pos i).le) (Finset.mem_univ j)
    rw [hz_norm]; dsimp only [R]; linarith
  have hz_gt_sep : ∀ p : Fin (N : ℕ) × Fin (N : ℕ), M_sep p < ‖z‖ := fun p ↦ by
    have hle := Finset.single_le_sum (fun q _ ↦ (hM_sep_pos q).le) (Finset.mem_univ p)
    rw [hz_norm]; dsimp only [R]; linarith
  let f : Fin (N : ℕ) → Fin 3 → ℂ := fun j ↦ spaceBranchCoords (spaceBranchConjugate B j.1) z
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦ by
    by_contra hne; exact hM_sep (j₁, j₂) hne z (hz_gt_sep (j₁, j₂)) heq
  have hf_sub : Set.range f ⊆ spaceCurveLocus I ∩ {x : Fin 3 → ℂ | x 0 = z} := by
    rintro _ ⟨j, rfl⟩; exact ⟨hM_mem j z (hz_gt_mem j), spaceBranchCoords_zero _ z⟩
  have hcard : (N : ℕ∞) = (Set.range f).encard := by
    rw [hf_inj.encard_range, ENat.card_eq_coe_natCard, Nat.card_fin]
  calc (N : ℕ∞)
      = (Set.range f).encard := hcard
    _ ≤ (spaceCurveLocus I ∩ {x : Fin 3 → ℂ | x 0 = z}).encard := Set.encard_le_encard hf_sub
    _ ≤ curveDegree (spaceCurveLocus I) :=
        le_curveDegree_of_inter_finite (isAffineHyperplane_coordZero z)
          (hfin_at z (by rw [hz_norm]; dsimp only [R]; linarith))

/-- The degree `deg(B)` of an infinity branch `B` of an algebraic space curve `V(I)` satisfies
`deg(B) ≤ deg(V(I))`. -/
theorem branchDegree_le_curveDegree
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hI : IsAlgebraicSpaceCurve I) (hB : IsSpaceInfinityBranchOf I B) :
    (branchDegree B : ℕ∞) ≤ curveDegree (spaceCurveLocus I) :=
  (Nat.cast_le.mpr (branchDegree_le_ramificationIndex B)).trans
    (branchRamificationIndex_le_curveDegree hI hB)

/-- Every algebraic space curve `V(J)` approaching an infinity branch `B` has degree at least
`deg(B)`. -/
theorem branchDegree_le_curveDegree_of_approachesAt
    {J : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hJ : IsAlgebraicSpaceCurve J) (happ : ApproachesAt J B) :
    (branchDegree B : ℕ∞) ≤ curveDegree (spaceCurveLocus J) := by
  obtain ⟨Bbar, hBbar, hconv⟩ := exists_convergent_branch_of_approachesAt hJ happ
  rw [branchDegree_eq_of_branchesConverge hconv]
  exact branchDegree_le_curveDegree hJ hBbar

/-! ### Section 2: Remark 3 and Perfection of Affine Lines -/

/-- **Remark 3**: a g-asymptote `V(J)` of `V(I)` at `B` has minimal degree
among all algebraic space curves approaching `B`, and in particular `deg(V(J)) ≤ deg(V(I))`. -/
theorem remark_R_minimal_degree
    {I J : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hA : IsGAsymptote I J B) :
    (∀ K : Ideal (MvPolynomial (Fin 3) ℂ),
      IsAlgebraicSpaceCurve K → ApproachesAt K B →
        curveDegree (spaceCurveLocus J) ≤ curveDegree (spaceCurveLocus K)) ∧
    (IsAlgebraicSpaceCurve I →
      curveDegree (spaceCurveLocus J) ≤ curveDegree (spaceCurveLocus I)) := by
  obtain ⟨hBI, hPerfJ, hAppJ⟩ := (isGAsymptote_iff I J B).mp hA
  obtain ⟨hAlgJ, hMinJ⟩ := (isPerfectCurve_iff J).mp hPerfJ
  have hmin : ∀ K : Ideal (MvPolynomial (Fin 3) ℂ),
      IsAlgebraicSpaceCurve K → ApproachesAt K B →
        curveDegree (spaceCurveLocus J) ≤ curveDegree (spaceCurveLocus K) := by
    intro K hK hAppK
    obtain ⟨_, _, _, _, _, _, _, hJK, _⟩ := corollary_C_approaching_curves hAlgJ hK hAppJ hAppK
    exact hMinJ K hK hJK
  exact ⟨hmin, fun hI ↦
    hmin I hI (approachesAt_of_exists_convergent_branch hBI (branchesConverge_refl B))⟩

/-- Every affine line `t ↦ (t, m₂ t + c₂, m₃ t + c₃)` in `ℂ³` is a perfect curve. -/
theorem isPerfectCurve_line (m₂ c₂ m₃ c₃ : ℂ) :
    IsPerfectCurve (paramCurveIdeal 1
      (Polynomial.C m₂ * Polynomial.X + Polynomial.C c₂)
      (Polynomial.C m₃ * Polynomial.X + Polynomial.C c₃)) := by
  rw [isPerfectCurve_iff]
  refine ⟨isAlgebraicSpaceCurve_paramCurveIdeal 1 _ _, fun J hJ hApp ↦ ?_⟩
  rw [curveDegree_line]
  obtain ⟨B', -, hAppJ⟩ := (curvesApproach_iff _ J).mp hApp
  have h1 : (1 : ℕ∞) ≤ (branchDegree B' : ℕ∞) := by exact_mod_cast (branchDegree B').pos
  exact h1.trans (branchDegree_le_curveDegree_of_approachesAt hJ hAppJ)

/-! ### Section 3: Explicit Construction of the g-Asymptote `C̃` -/

/-- The `x₂`-coordinate polynomial `q₂(t)` of the explicit g-asymptote parametrization
`\widetilde{Q}` (equation (3.3)). -/
@[nolint defsWithUnderscore]
noncomputable def asymptotePolyX2 (B : SpaceInfinityBranch) : Polynomial ℂ :=
  truncBranchPoly (branchDegree B) (fun j ↦ puiseuxCoeff B.φ₂ ((j : ℚ) / (branchDegree B : ℕ)))

theorem asymptotePolyX2_def (B : SpaceInfinityBranch) :
    asymptotePolyX2 B =
      truncBranchPoly (branchDegree B)
        (fun j ↦ puiseuxCoeff B.φ₂ ((j : ℚ) / (branchDegree B : ℕ))) := by
  rw [asymptotePolyX2]

/-- The `x₃`-coordinate polynomial `q₃(t)` of the explicit g-asymptote parametrization
`\widetilde{Q}` (equation (3.3)). -/
@[nolint defsWithUnderscore]
noncomputable def asymptotePolyX3 (B : SpaceInfinityBranch) : Polynomial ℂ :=
  truncBranchPoly (branchDegree B) (fun j ↦ puiseuxCoeff B.φ₃ ((j : ℚ) / (branchDegree B : ℕ)))

theorem asymptotePolyX3_def (B : SpaceInfinityBranch) :
    asymptotePolyX3 B =
      truncBranchPoly (branchDegree B)
        (fun j ↦ puiseuxCoeff B.φ₃ ((j : ℚ) / (branchDegree B : ℕ))) := by
  rw [asymptotePolyX3]

/-- Explicit polynomial parametrization `\widetilde{Q}(t) = (t^n, q₂(t), q₃(t))` of the
g-asymptote associated with `B`, where `n = branchDegree B` (equation (3.3)).
-/
@[nolint defsWithUnderscore]
noncomputable def asymptoteParam (B : SpaceInfinityBranch) (t : ℂ) : Fin 3 → ℂ :=
  paramMap (branchDegree B) (asymptotePolyX2 B) (asymptotePolyX3 B) t

theorem asymptoteParam_def (B : SpaceInfinityBranch) (t : ℂ) :
    asymptoteParam B t = paramMap (branchDegree B) (asymptotePolyX2 B) (asymptotePolyX3 B) t := by
  rw [asymptoteParam]

/-- Vanishing ideal of the explicit g-asymptote `C̃` associated with a space infinity branch `B`. -/
@[nolint defsWithUnderscore]
noncomputable def asymptoteIdeal (B : SpaceInfinityBranch) : Ideal (MvPolynomial (Fin 3) ℂ) :=
  paramCurveIdeal (branchDegree B) (asymptotePolyX2 B) (asymptotePolyX3 B)

theorem asymptoteIdeal_def (B : SpaceInfinityBranch) :
    asymptoteIdeal B =
      paramCurveIdeal (branchDegree B) (asymptotePolyX2 B) (asymptotePolyX3 B) := by
  rw [asymptoteIdeal]

/-- The truncated infinity branch `B̃ = (z, r̃₂(z), r̃₃(z))` obtained from `B` by discarding all
negative-exponent terms (equation (3.2)). -/
@[nolint defsWithUnderscore]
noncomputable def asymptoteBranch (B : SpaceInfinityBranch) : SpaceInfinityBranch where
  φ₂ := truncNonneg B.φ₂
  φ₃ := truncNonneg B.φ₃
  hconv₂ := isConvergentAtZero_truncNonneg B.hconv₂
  hconv₃ := isConvergentAtZero_truncNonneg B.hconv₃

@[simp]
theorem asymptoteBranch_φ₂ (B : SpaceInfinityBranch) :
    (asymptoteBranch B).φ₂ = truncNonneg B.φ₂ := by
  rw [asymptoteBranch]

@[simp]
theorem asymptoteBranch_φ₃ (B : SpaceInfinityBranch) :
    (asymptoteBranch B).φ₃ = truncNonneg B.φ₃ := by
  rw [asymptoteBranch]

theorem natDegree_asymptotePolyX2_le (B : SpaceInfinityBranch) :
    (asymptotePolyX2 B).natDegree ≤ (branchDegree B : ℕ) := by
  rw [asymptotePolyX2_def]; exact natDegree_truncBranchPoly_le _ _

theorem natDegree_asymptotePolyX3_le (B : SpaceInfinityBranch) :
    (asymptotePolyX3 B).natDegree ≤ (branchDegree B : ℕ) := by
  rw [asymptotePolyX3_def]; exact natDegree_truncBranchPoly_le _ _

private lemma nat_eq_rat_div_as {q : ℚ} {N : ℕ+} (hq0 : 0 ≤ q) (hd : q.den ∣ (N : ℕ)) :
    ∃ j : ℕ, q = (j : ℚ) / (N : ℕ) := by
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  refine ⟨q.num.toNat * ((N : ℕ) / q.den), ?_⟩
  have hN : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.den : ℕ) * ((N : ℕ) / q.den) = (N : ℕ) := Nat.mul_div_cancel' hd
  have hqnum : (q.num.toNat : ℚ) = q * (q.den : ℚ) := by
    have h1 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum0
    have h2 : (q.num : ℚ) = q * (q.den : ℚ) := by
      rw [eq_comm, ← eq_div_iff hden]; exact (Rat.num_div_den q).symm
    exact_mod_cast h1.symm ▸ h2
  rw [eq_div_iff hN, Nat.cast_mul, hqnum]
  calc q * (N : ℕ) = q * (((q.den : ℕ) * ((N : ℕ) / q.den) : ℕ) : ℚ) := by rw [hmul]
    _ = q * (q.den : ℚ) * ((N : ℕ) / q.den : ℕ) := by rw [Nat.cast_mul]; ring

private lemma nat_le_of_div_le_one {j : ℕ} {N : ℕ+} (h : (j : ℚ) / (N : ℕ) ≤ 1) : j ≤ (N : ℕ) := by
  rw [div_le_one (Nat.cast_pos.mpr N.pos)] at h; exact_mod_cast h

private lemma truncNonneg_eq_levelEmbedding_mk {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) {n : ℕ+} (hn : ramificationIndex (truncNonneg φ) ∣ n) :
    TauCeti.puiseuxField.levelEmbedding ℂ n
      (HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.mk fun j ↦ if j ≤ (n : ℕ) then puiseuxCoeff φ ((j : ℚ) / (n : ℕ)) else 0)) =
      truncNonneg φ := by
  apply puiseuxField_ext; intro q
  rw [puiseuxCoeff_truncNonneg]
  by_cases hq0 : q < 0
  · have hlhs : puiseuxCoeff (TauCeti.puiseuxField.levelEmbedding ℂ n
        (HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.mk fun j ↦
            if j ≤ (n : ℕ) then puiseuxCoeff φ ((j : ℚ) / (n : ℕ)) else 0))) q = 0 := by
      by_cases hd : q.den ∣ (n : ℕ)
      · obtain ⟨j, hj⟩ := nat_eq_rat_div_as (q := -q) (by linarith) (by simpa using hd)
        let m : ℤ := -(j : ℤ)
        have hqeq : q = (m : ℚ) / (n : ℕ) := by
          simp only [m, Int.cast_neg, Int.cast_natCast, neg_div, ← hj, neg_neg]
        rw [hqeq, puiseuxCoeff_levelEmbedding_intCast_div]
        have hmneg : m < 0 := by
          have : (m : ℚ) < 0 := by
            have hn_pos : (0 : ℚ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
            rw [hqeq, div_lt_iff₀ hn_pos, zero_mul] at hq0; exact hq0
          exact_mod_cast this
        exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨_, rfl⟩ m hmneg
      · exact puiseuxCoeff_levelEmbedding_of_not_dvd n _ hd
    rw [hlhs, puiseuxCoeff_eq_zero_of_lt_zero hφ hq0]; split_ifs <;> rfl
  · by_cases hd : q.den ∣ (n : ℕ)
    · obtain ⟨j, hj_eq⟩ := nat_eq_rat_div_as (not_lt.mp hq0) hd
      rw [hj_eq, ← Int.cast_natCast j, puiseuxCoeff_levelEmbedding_intCast_div,
        HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]
      have hiff : j ≤ (n : ℕ) ↔ (j : ℚ) / (n : ℕ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr n.pos)]; exact_mod_cast Iff.rfl
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (hiff.mp h1) h2
      · exact absurd (hiff.mpr h2) h1
      · rfl
    · rw [puiseuxCoeff_levelEmbedding_of_not_dvd n _ hd]
      split_ifs with hq1
      · symm; by_contra hne
        exact hd ((den_dvd_ramificationIndex (by
          simpa [puiseuxCoeff_truncNonneg, hq1] using hne)).trans (PNat.dvd_iff.mp hn))
      · rfl

private lemma evalAt_truncPoly_eq_sum (k : ℕ+) (c : ℕ → ℂ) (w : ℂ) :
    PowerSeries.evalAt (A := ℂ)
        (PowerSeries.mk fun j ↦ if j ≤ (k : ℕ) then c j else 0) w =
      ∑ j ∈ Finset.range ((k : ℕ) + 1), c j * w ^ j := by
  rw [PowerSeries.evalAt_def, tsum_eq_sum (s := Finset.range ((k : ℕ) + 1))]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]
  · intro j hj; rw [Finset.mem_range] at hj; simp [show ¬ j ≤ (k : ℕ) by omega]

/-- The explicit polynomial parametrization `asymptoteParam B` is proper (generically injective). -/
theorem isProperParam_asymptoteParam (B : SpaceInfinityBranch) :
    IsProperParam (asymptoteParam B) := by
  have hfun : asymptoteParam B =
      paramMap (branchDegree B) (asymptotePolyX2 B) (asymptotePolyX3 B) :=
    funext (asymptoteParam_def B)
  rw [hfun]
  apply isProperParam_paramMap_of_exponent_roots
  intro ζ hζ ha_root hb_root
  set nB := branchDegree B
  set e : ℕ := orderOf ζ
  have he_pos : 0 < e := (isOfFinOrder_iff_pow_eq_one.mpr ⟨(nB : ℕ), nB.pos, hζ⟩).orderOf_pos
  have he_dvd : e ∣ (nB : ℕ) := orderOf_dvd_of_pow_eq_one hζ
  let N' : ℕ+ := ⟨(nB : ℕ) / e, Nat.div_pos (Nat.le_of_dvd nB.pos he_dvd) he_pos⟩
  have heN' : e * (N' : ℕ) = (nB : ℕ) := Nat.mul_div_cancel' he_dvd
  have hram_dvd : ∀ {φ : TauCeti.puiseuxField ℂ}, IsConvergentAtZero φ →
      ramificationIndex (truncNonneg φ) ∣ nB →
      (∀ m : ℕ, (truncBranchPoly nB (fun i ↦ puiseuxCoeff φ ((i : ℚ) / (nB : ℕ)))).coeff m ≠ 0 →
        ζ ^ m = 1) → ramificationIndex (truncNonneg φ) ∣ N' := by
    intro φ hφ hφ_dvd hroot
    rw [← mem_range_levelEmbedding_iff_ramificationIndex_dvd,
      TauCeti.puiseuxField.mem_range_levelEmbedding_iff,
      LaurentSeries.mem_range_ramifiedEmbedding_iff]
    intro q hq
    have hq' : puiseuxCoeff (truncNonneg φ) q ≠ 0 := by
      rwa [puiseuxCoeff_def, ← HahnSeries.mem_support]
    have hq1 : q ≤ 1 := by
      by_contra h
      rw [puiseuxCoeff_truncNonneg, ite_eq_right_iff.mpr fun h' ↦ absurd h' h] at hq'
      exact hq' rfl
    have hq_orig : puiseuxCoeff φ q ≠ 0 := by simpa [puiseuxCoeff_truncNonneg, hq1] using hq'
    have hq0 : 0 ≤ q := by
      by_contra h; exact hq_orig (puiseuxCoeff_eq_zero_of_lt_zero hφ (not_le.mp h))
    obtain ⟨i, hqi⟩ := nat_eq_rat_div_as hq0
      ((den_dvd_ramificationIndex hq').trans (PNat.dvd_iff.mp hφ_dvd))
    have hi_le : i ≤ (nB : ℕ) := nat_le_of_div_le_one (hqi ▸ hq1)
    have hζ_sub : ζ ^ ((nB : ℕ) - i) = 1 := hroot ((nB : ℕ) - i) (by
      rw [coeff_truncBranchPoly, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.sub_le _ _) h,
        Nat.sub_sub_self hi_le, ← hqi]; exact hq_orig)
    have hζ_i : ζ ^ i = 1 := by
      have h1 : ζ ^ ((nB : ℕ) - i) * ζ ^ i = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hi_le, hζ]
      simpa [hζ_sub] using h1
    obtain ⟨i', hi'⟩ := orderOf_dvd_of_pow_eq_one hζ_i
    have hq_red : q = (i' : ℚ) / (N' : ℕ) := by
      rw [hqi, show i = e * i' from hi', ← heN']
      have he_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
      push_cast; field_simp [he_ne]
    have hmul : (q.num : ℚ) * (N' : ℕ) = (i' : ℚ) * (q.den : ℕ) := by
      have h1 : q * (N' : ℕ) * (q.den : ℕ) = (i' : ℚ) * (q.den : ℕ) := by
        rw [hq_red, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr N'.ne_zero)]
      have h2 : q * (q.den : ℚ) = (q.num : ℚ) := by
        rw [← eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)]; exact (Rat.num_div_den q).symm
      linarith [show (q.num : ℚ) * (N' : ℕ) = q * (N' : ℕ) * (q.den : ℕ) by rw [← h2]; ring]
    have hdvdZ : (q.den : ℤ) ∣ q.num * (N' : ℤ) :=
      ⟨(i' : ℤ), by
        have h : q.num * (N' : ℤ) = (i' : ℤ) * (q.den : ℤ) := by exact_mod_cast hmul
        linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_left (by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvdZ)
  have h₂_dvd := hram_dvd B.hconv₂
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_left _ _))
    (by simpa only [asymptotePolyX2_def] using ha_root)
  have h₃_dvd := hram_dvd B.hconv₃
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_right _ _))
    (by simpa only [asymptotePolyX3_def] using hb_root)
  have hnB_le : (nB : ℕ) ≤ (N' : ℕ) := Nat.le_of_dvd N'.pos (by
    rw [branchDegree_def]; exact Nat.lcm_dvd (PNat.dvd_iff.mp h₂_dvd) (PNat.dvd_iff.mp h₃_dvd))
  exact orderOf_eq_one_iff.mp (show e = 1 by nlinarith [N'.pos])

/-- The original branch `B` and its non-negative-exponent truncation `asymptoteBranch B` converge.
-/
theorem branchesConverge_asymptoteBranch (B : SpaceInfinityBranch) :
    BranchesConverge B (asymptoteBranch B) := by
  rw [remark_R_distance0_iff, asymptoteBranch_φ₂, asymptoteBranch_φ₃]
  have hidem : ∀ φ : TauCeti.puiseuxField ℂ, truncNonneg (truncNonneg φ) = truncNonneg φ :=
    fun φ ↦ puiseuxField_ext fun q ↦ by
      rw [puiseuxCoeff_truncNonneg, puiseuxCoeff_truncNonneg]; split_ifs <;> rfl
  exact ⟨(hidem B.φ₂).symm, (hidem B.φ₃).symm⟩

/-- The truncated branch `asymptoteBranch B` is an infinity branch of `V(asymptoteIdeal B)`. -/
theorem isSpaceInfinityBranchOf_asymptoteIdeal (B : SpaceInfinityBranch) :
    IsSpaceInfinityBranchOf (asymptoteIdeal B) (asymptoteBranch B) := by
  rw [isSpaceInfinityBranchOf_iff]
  refine ⟨1, one_pos, fun z hz ↦ ?_⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hz)
  rw [asymptoteIdeal_def, spaceCurveLocus_paramCurveIdeal]
  let t : ℂ := (invRoot (branchDegree B) z)⁻¹
  have ht_ne : t ≠ 0 := inv_ne_zero (invRoot_ne_zero (branchDegree B) z)
  have ht_pow : t ^ (branchDegree B : ℕ) = z := by
    simp only [t, inv_pow, invRoot_pow (branchDegree B) hz_ne, inv_inv]
  have h₂_eq := truncNonneg_eq_levelEmbedding_mk B.hconv₂
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_left _ _))
  have h₃_eq := truncNonneg_eq_levelEmbedding_mk B.hconv₃
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_right _ _))
  refine ⟨t, funext fun i ↦ ?_⟩
  fin_cases i
  · simp [ht_pow]
  · simp only [Fin.mk_one, Fin.isValue, paramMap_one, spaceBranchCoords_one, asymptotePolyX2_def,
      asymptoteBranch_φ₂, eval_truncBranchPoly_eq (branchDegree B) _ ht_ne, ht_pow, branchEval_def,
      evalAtInv_eq_evalAt (isConvergentAtZero_truncNonneg B.hconv₂) h₂_eq z,
      evalAt_truncPoly_eq_sum, t, inv_inv]
  · simp only [Fin.reduceFinMk, paramMap_two, spaceBranchCoords_two, asymptotePolyX3_def,
      asymptoteBranch_φ₃, eval_truncBranchPoly_eq (branchDegree B) _ ht_ne, ht_pow, branchEval_def,
      evalAtInv_eq_evalAt (isConvergentAtZero_truncNonneg B.hconv₃) h₃_eq z,
      evalAt_truncPoly_eq_sum, t, inv_inv]

/-- The explicit curve `V(asymptoteIdeal B)` approaches the branch `B`. -/
theorem approachesAt_asymptoteIdeal (B : SpaceInfinityBranch) :
    ApproachesAt (asymptoteIdeal B) B :=
  approachesAt_of_exists_convergent_branch (isSpaceInfinityBranchOf_asymptoteIdeal B)
    (branchesConverge_asymptoteBranch B)

private lemma branchRamificationIndex_asymptoteBranch (B : SpaceInfinityBranch) :
    branchRamificationIndex (asymptoteBranch B) = branchDegree B := by
  apply PNat.eq
  rw [branchRamificationIndex_def, branchDegree_def, asymptoteBranch_φ₂, asymptoteBranch_φ₃]

private lemma exists_rootOfUnity_exp {n : ℕ+} {ζ : ℂ} (hζ : ζ ^ (n : ℕ) = 1) :
    ∃ j : Fin (n : ℕ),
      ζ = Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) := by
  classical
  let ε : Fin (n : ℕ) → ℂ := fun j ↦
    Complex.exp (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ))
  have hε_pow : ∀ j : Fin (n : ℕ), ε j ^ (n : ℕ) = 1 := fun j ↦ by
    dsimp only [ε]; rw [← Complex.exp_nat_mul]
    have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hrew : ((n : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (j.1 : ℂ) / (n : ℂ)) =
        ((j.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn_ne]; push_cast; ring
    rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
  have hε_inj : Function.Injective ε := fun j₁ j₂ heq ↦ by
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (j₁.1 : ℂ) / (n : ℂ) -
        2 * Real.pi * Complex.I * (j₂.1 : ℂ) / (n : ℂ)) = 1 := by
      rw [Complex.exp_sub]; change ε j₁ / ε j₂ = 1; rw [heq, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hrew : 2 * Real.pi * Complex.I * (j₁.1 : ℂ) / (n : ℂ) -
        2 * Real.pi * Complex.I * (j₂.1 : ℂ) / (n : ℂ) =
        ((((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℂ) / (n : ℂ)) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hn_ne]
    rw [hrew] at hm
    have hdiv : (((j₁.1 : ℤ) - (j₂.1 : ℤ) : ℤ) : ℂ) / (n : ℂ) = (m : ℂ) :=
      mul_right_cancel₀ h2pi hm
    rw [div_eq_iff hn_ne] at hdiv
    have hZ : (j₁.1 : ℤ) - (j₂.1 : ℤ) = m * (n : ℤ) :=
      Int.cast_injective (α := ℂ) (by rw [hdiv, Int.cast_mul, Int.cast_natCast])
    have hdvd : (n : ℕ) ∣ ((j₁.1 : ℤ) - (j₂.1 : ℤ)).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr (⟨m, by linarith⟩ : (n : ℤ) ∣ (j₁.1 : ℤ) - (j₂.1 : ℤ))
    have h0 := Nat.eq_zero_of_dvd_of_lt hdvd (by have h1 := j₁.2; have h2 := j₂.2; omega)
    exact Fin.ext (by omega)
  let P : Polynomial ℂ := Polynomial.X ^ (n : ℕ) - 1
  have hP_monic : P.Monic := by
    apply Polynomial.Monic.sub_of_left (Polynomial.monic_X_pow (n : ℕ))
    rw [Polynomial.degree_X_pow, Polynomial.degree_one]; exact Nat.cast_pos.mpr n.pos
  have hP_deg : P.natDegree = (n : ℕ) := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [n.pos]
  have hsub : Finset.univ.image ε ⊆ P.roots.toFinset := fun x hx ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hP_monic.ne_zero,
      Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
    exact hε_pow j
  have hcard_le : P.roots.toFinset.card ≤ (Finset.univ.image ε).card := by
    rw [Finset.card_image_of_injective _ hε_inj, Finset.card_fin]
    exact (Multiset.toFinset_card_le _).trans (hP_deg ▸ Polynomial.card_roots' P)
  have hζ_mem : ζ ∈ Finset.univ.image ε := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard_le]
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hP_monic.ne_zero,
      Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
    exact hζ
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hζ_mem
  exact ⟨j, hj.symm⟩

private lemma asymptoteParam_eq_conjugate_coords (B : SpaceInfinityBranch) {z t : ℂ} (hz : z ≠ 0)
    (ht : t ^ (branchDegree B : ℕ) = z) :
    ∃ j : Fin (branchDegree B : ℕ),
      asymptoteParam B t = spaceBranchCoords (spaceBranchConjugate (asymptoteBranch B) j.1) z := by
  let nB : ℕ+ := branchDegree B
  have ht_ne : t ≠ 0 := fun h0 ↦ hz (by rw [← ht, h0, zero_pow nB.ne_zero])
  let w : ℂ := invRoot nB z
  let ζ : ℂ := t⁻¹ / w
  have hζ_pow : ζ ^ (nB : ℕ) = 1 := by
    rw [div_pow, inv_pow, ht, invRoot_pow nB hz, div_self (inv_ne_zero hz)]
  obtain ⟨j, hζ_eq⟩ := exists_rootOfUnity_exp hζ_pow
  refine ⟨j, ?_⟩
  have hram : branchRamificationIndex (asymptoteBranch B) = nB :=
    branchRamificationIndex_asymptoteBranch B
  have h₂_eq := truncNonneg_eq_levelEmbedding_mk B.hconv₂
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_left _ _))
  have h₃_eq := truncNonneg_eq_levelEmbedding_mk B.hconv₃
    (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_right _ _))
  have hcoord : ∀ (φ : TauCeti.puiseuxField ℂ),
      (hφ : IsConvergentAtZero φ) →
      (heq : TauCeti.puiseuxField.levelEmbedding ℂ nB
        (HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.mk fun i ↦
            if i ≤ (nB : ℕ) then puiseuxCoeff φ ((i : ℚ) / (nB : ℕ)) else 0)) =
        truncNonneg φ) →
      (hconv : IsConvergentAtZero (puiseuxConjugate nB ζ (truncNonneg φ))) →
      (truncBranchPoly nB (fun i ↦ puiseuxCoeff φ ((i : ℚ) / (nB : ℕ)))).eval t =
        branchEval (puiseuxConjugate nB ζ (truncNonneg φ)) z := fun φ _ heq hconv ↦ by
    have hconj : TauCeti.puiseuxField.levelEmbedding ℂ nB
        (HahnSeries.ofPowerSeries ℤ ℂ
          (PowerSeries.rescale ζ
            (PowerSeries.mk fun i ↦
              if i ≤ (nB : ℕ) then puiseuxCoeff φ ((i : ℚ) / (nB : ℕ)) else 0))) =
        puiseuxConjugate nB ζ (truncNonneg φ) := by
      rw [← heq, puiseuxConjugate_levelEmbedding_ofPowerSeries]
    rw [eval_truncBranchPoly_eq nB _ ht_ne, ht, branchEval_def,
      evalAtInv_eq_evalAt hconv hconj z, PowerSeries.evalAt_rescale, evalAt_truncPoly_eq_sum]
    have hζw : ζ • invRoot nB z = t⁻¹ := by
      rw [smul_eq_mul]; exact div_mul_cancel₀ t⁻¹ (invRoot_ne_zero nB z)
    rw [hζw]
  ext i
  fin_cases i
  · simp [asymptoteParam_def, ht]
  · simp only [Fin.mk_one, Fin.isValue, asymptoteParam_def, paramMap_one, spaceBranchCoords_one,
      spaceBranchConjugate_φ₂, asymptotePolyX2_def, asymptoteBranch_φ₂, hram, ← hζ_eq]
    exact hcoord B.φ₂ B.hconv₂ h₂_eq (by
      have h := (spaceBranchConjugate (asymptoteBranch B) j.1).hconv₂
      rw [spaceBranchConjugate_φ₂, asymptoteBranch_φ₂, hram, ← hζ_eq] at h; exact h)
  · simp only [Fin.reduceFinMk, asymptoteParam_def, paramMap_two, spaceBranchCoords_two,
      spaceBranchConjugate_φ₃, asymptotePolyX3_def, asymptoteBranch_φ₃, hram, ← hζ_eq]
    exact hcoord B.φ₃ B.hconv₃ h₃_eq (by
      have h := (spaceBranchConjugate (asymptoteBranch B) j.1).hconv₃
      rw [spaceBranchConjugate_φ₃, asymptoteBranch_φ₃, hram, ← hζ_eq] at h; exact h)

/-- Every infinity branch `B'` of the explicit asymptote curve `V(asymptoteIdeal B)` has the same
branch degree as `B`. -/
theorem branchDegree_eq_of_isSpaceInfinityBranchOf_asymptoteIdeal
    {B B' : SpaceInfinityBranch} (hB' : IsSpaceInfinityBranchOf (asymptoteIdeal B) B') :
    branchDegree B' = branchDegree B := by
  classical
  obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff _ B').mp hB'
  let z : ℕ → ℂ := fun m ↦ ((Nat.ceil M + m + 1 : ℕ) : ℂ)
  have hz_gt : ∀ m : ℕ, M < ‖z m‖ := fun m ↦ by
    rw [Complex.norm_natCast]
    have h1 : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have h2 : (Nat.ceil M : ℝ) < (Nat.ceil M + m + 1 : ℕ) := by push_cast; linarith
    exact lt_of_le_of_lt h1 h2
  have hex_j : ∀ m : ℕ, ∃ j : Fin (branchDegree B : ℕ),
      spaceBranchCoords B' (z m) =
        spaceBranchCoords (spaceBranchConjugate (asymptoteBranch B) j.1) (z m) := fun m ↦ by
    have hloc := hmem (z m) (hz_gt m)
    rw [asymptoteIdeal_def, spaceCurveLocus_paramCurveIdeal] at hloc
    obtain ⟨t, ht⟩ := hloc
    have ht0 : t ^ (branchDegree B : ℕ) = z m := by simpa using congrFun ht 0
    obtain ⟨j, hj⟩ :=
      asymptoteParam_eq_conjugate_coords B (norm_pos_iff.mp (hM.trans (hz_gt m))) ht0
    exact ⟨j, by rw [← hj, asymptoteParam_def, ht]⟩
  choose idx hidx using hex_j
  obtain ⟨j, hinf_type⟩ := Finite.exists_infinite_fiber idx
  have hinf : (idx ⁻¹' {j}).Infinite := Set.infinite_coe_iff.mp hinf_type
  let τ : ℕ → ℕ := Nat.rec (Classical.choose hinf.nonempty)
    (fun _ prev ↦ Classical.choose (hinf.exists_gt prev))
  have hτ_mem : ∀ k : ℕ, idx (τ k) = j := fun k ↦ by
    cases k with
    | zero => exact Classical.choose_spec hinf.nonempty
    | succ k => exact (Classical.choose_spec (hinf.exists_gt (τ k))).1
  have hτ_mono : StrictMono τ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hinf.exists_gt (τ k))).2
  have hz_norm : Tendsto (fun k : ℕ ↦ ‖z (τ k)‖) atTop atTop := by
    have hbase : Tendsto (fun m : ℕ ↦ ‖z m‖) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)).congr
          fun m ↦ (Complex.norm_natCast _).symm
    exact hbase.comp hτ_mono.tendsto_atTop
  let Bj := spaceBranchConjugate (asymptoteBranch B) j.1
  have hdiff₂ : Tendsto (fun k : ℕ ↦ branchEval B'.φ₂ (z (τ k)) - branchEval Bj.φ₂ (z (τ k)))
      atTop (𝓝 0) := by
    have h0 : ∀ k : ℕ, branchEval B'.φ₂ (z (τ k)) - branchEval Bj.φ₂ (z (τ k)) = 0 := fun k ↦ by
      have h := congrFun (hidx (τ k)) 1; rw [hτ_mem k] at h
      simp only [spaceBranchCoords_one] at h; exact sub_eq_zero.mpr h
    simp [h0]
  have hdiff₃ : Tendsto (fun k : ℕ ↦ branchEval B'.φ₃ (z (τ k)) - branchEval Bj.φ₃ (z (τ k)))
      atTop (𝓝 0) := by
    have h0 : ∀ k : ℕ, branchEval B'.φ₃ (z (τ k)) - branchEval Bj.φ₃ (z (τ k)) = 0 := fun k ↦ by
      have h := congrFun (hidx (τ k)) 2; rw [hτ_mem k] at h
      simp only [spaceBranchCoords_two] at h; exact sub_eq_zero.mpr h
    simp [h0]
  have hconv : BranchesConverge B' Bj :=
    (remark_R_distance0_iff B' Bj).mpr
      ⟨tendsto_branchEval_sub_zero_of_seq B'.hconv₂ Bj.hconv₂ hz_norm hdiff₂,
       tendsto_branchEval_sub_zero_of_seq B'.hconv₃ Bj.hconv₃ hz_norm hdiff₃⟩
  calc branchDegree B'
      = branchDegree Bj := branchDegree_eq_of_branchesConverge hconv
    _ = branchDegree (asymptoteBranch B) := branchDegree_spaceBranchConjugate _ j.1
    _ = branchDegree B :=
        branchDegree_eq_of_branchesConverge
          (branchesConverge_symm (branchesConverge_asymptoteBranch B))

/-- The geometric hyperplane degree of `V(asymptoteIdeal B)` is exactly `deg(B)`. -/
theorem curveDegree_asymptoteIdeal_eq (B : SpaceInfinityBranch) :
    curveDegree (spaceCurveLocus (asymptoteIdeal B)) = (branchDegree B : ℕ∞) := by
  apply le_antisymm
  · rw [asymptoteIdeal_def]
    exact curveDegree_paramCurveIdeal_le (natDegree_asymptotePolyX2_le B)
      (natDegree_asymptotePolyX3_le B)
  · have hAlg : IsAlgebraicSpaceCurve (asymptoteIdeal B) := by
      rw [asymptoteIdeal_def]; exact isAlgebraicSpaceCurve_paramCurveIdeal _ _ _
    rw [branchDegree_eq_of_branchesConverge (branchesConverge_asymptoteBranch B)]
    exact branchDegree_le_curveDegree hAlg (isSpaceInfinityBranchOf_asymptoteIdeal B)

/-- The explicit curve `V(asymptoteIdeal B)` is a perfect curve. -/
theorem isPerfectCurve_asymptoteIdeal (B : SpaceInfinityBranch) :
    IsPerfectCurve (asymptoteIdeal B) := by
  rw [isPerfectCurve_iff]
  refine ⟨by rw [asymptoteIdeal_def]; exact isAlgebraicSpaceCurve_paramCurveIdeal _ _ _,
    fun J hJ hApp ↦ ?_⟩
  obtain ⟨B', hB', hAppJ⟩ := (curvesApproach_iff _ J).mp hApp
  rw [curveDegree_asymptoteIdeal_eq B,
    ← branchDegree_eq_of_isSpaceInfinityBranchOf_asymptoteIdeal hB']
  exact branchDegree_le_curveDegree_of_approachesAt hJ hAppJ

/-- For every infinity branch `B` of `V(I)`, `V(asymptoteIdeal B)` is a g-asymptote of `V(I)` at
`B`. -/
theorem isGAsymptote_asymptoteIdeal
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hB : IsSpaceInfinityBranchOf I B) :
    IsGAsymptote I (asymptoteIdeal B) B :=
  (isGAsymptote_iff I (asymptoteIdeal B) B).mpr
    ⟨hB, isPerfectCurve_asymptoteIdeal B, approachesAt_asymptoteIdeal B⟩

/-- Existence of a g-asymptote of exact degree `deg(B)` at every infinity branch `B` of `V(I)`. -/
theorem exists_gAsymptote
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hB : IsSpaceInfinityBranchOf I B) :
    ∃ J : Ideal (MvPolynomial (Fin 3) ℂ),
      IsGAsymptote I J B ∧ curveDegree (spaceCurveLocus J) = (branchDegree B : ℕ∞) :=
  ⟨asymptoteIdeal B, isGAsymptote_asymptoteIdeal hB, curveDegree_asymptoteIdeal_eq B⟩

/-! ### Section 4: Full `IsGAsymptote` Upgrade for Theorem 3 -/

private lemma coeff_comp_X_pow_as (p : Polynomial ℂ) (d : ℕ+) (m : ℕ) :
    (p.comp (Polynomial.X ^ (d : ℕ))).coeff m =
      if (d : ℕ) ∣ m then p.coeff (m / (d : ℕ)) else 0 := by
  induction p using Polynomial.induction_on' with
  | add q r hq hr =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hq, hr, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← pow_mul, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases hd : (d : ℕ) ∣ m
    · obtain ⟨k, rfl⟩ := hd
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left k d.pos]
      by_cases hnk : n = k
      · subst hnk; simp
      · have hne : (d : ℕ) * k ≠ (d : ℕ) * n :=
          fun h ↦ hnk (Nat.eq_of_mul_eq_mul_left d.pos h.symm)
        simp [hnk, hne]
    · have hne : m ≠ (d : ℕ) * n := fun h ↦ hd ⟨n, h⟩
      simp [hd, hne]

private lemma truncBranchPoly_comp_pow_as {φ : TauCeti.puiseuxField ℂ}
    {nB d k : ℕ+} (hk : nB * d = k) (hdvd : ramificationIndex (truncNonneg φ) ∣ nB)
    {c : ℕ → ℂ} (hc : ∀ j ≤ (k : ℕ), c j = puiseuxCoeff φ ((j : ℚ) / (k : ℕ))) :
    (truncBranchPoly nB (fun i ↦ puiseuxCoeff φ ((i : ℚ) / (nB : ℕ)))).comp
        (Polynomial.X ^ (d : ℕ)) = truncBranchPoly k c := by
  have hk_nat : (nB : ℕ) * (d : ℕ) = (k : ℕ) := congrArg PNat.val hk
  ext m
  rw [coeff_comp_X_pow_as, coeff_truncBranchPoly, coeff_truncBranchPoly]
  split_ifs with hd hdiv hm hm' hm''
  · obtain ⟨r, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left r d.pos, hc ((k : ℕ) - (d : ℕ) * r) (Nat.sub_le _ _)]
    congr 1
    have hsub : (k : ℕ) - (d : ℕ) * r = (d : ℕ) * ((nB : ℕ) - r) := by
      rw [Nat.mul_sub_left_distrib, ← hk_nat, mul_comm (nB : ℕ) (d : ℕ)]
    rw [hsub, ← hk_nat]
    have hd_ne : ((d : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
    push_cast; field_simp [hd_ne]
  · exfalso; apply hm
    have h1 : (d : ℕ) * (m / (d : ℕ)) ≤ (d : ℕ) * (nB : ℕ) := Nat.mul_le_mul_left _ hdiv
    rwa [Nat.mul_div_cancel' hd, mul_comm (d : ℕ) (nB : ℕ), hk_nat] at h1
  · exfalso; apply hdiv
    obtain ⟨r, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left r d.pos]
    have h1 : (d : ℕ) * r ≤ (d : ℕ) * (nB : ℕ) := by
      rwa [← hk_nat, mul_comm (nB : ℕ) (d : ℕ)] at hm'
    exact Nat.le_of_mul_le_mul_left h1 d.pos
  · rfl
  · rw [hc ((k : ℕ) - m) (Nat.sub_le _ _)]; symm
    by_contra hne
    have hq1 : (((k : ℕ) - m : ℕ) : ℚ) / (k : ℕ) ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr k.pos)]; exact_mod_cast Nat.sub_le _ _
    have htr_ne : puiseuxCoeff (truncNonneg φ) ((((k : ℕ) - m : ℕ) : ℚ) / (k : ℕ)) ≠ 0 := by
      simpa [puiseuxCoeff_truncNonneg, hq1] using hne
    obtain ⟨i, hi⟩ := nat_eq_rat_div_as (by positivity)
      ((den_dvd_ramificationIndex htr_ne).trans (PNat.dvd_iff.mp hdvd))
    have hmul : (((k : ℕ) - m : ℕ) : ℚ) * (nB : ℕ) = (i : ℚ) * ((nB : ℕ) * (d : ℕ)) := by
      rw [(div_eq_div_iff (Nat.cast_ne_zero.mpr k.ne_zero)
        (Nat.cast_ne_zero.mpr nB.ne_zero)).mp hi, ← hk_nat, Nat.cast_mul]
    have hmul_nat : ((k : ℕ) - m) * (nB : ℕ) = ((d : ℕ) * i) * (nB : ℕ) := by
      have : ((k : ℕ) - m) * (nB : ℕ) = i * ((nB : ℕ) * (d : ℕ)) := by exact_mod_cast hmul
      linarith
    have hdvd_sub : (d : ℕ) ∣ (k : ℕ) - m := ⟨i, Nat.eq_of_mul_eq_mul_right nB.pos hmul_nat⟩
    have hdvd_k : (d : ℕ) ∣ (k : ℕ) := ⟨(nB : ℕ), by rw [← hk_nat, mul_comm]⟩
    exact hd ((Nat.dvd_sub_iff_right hm'' hdvd_k).mp hdvd_sub)
  · rfl

/-- Any level-`k` polynomial truncation of `B` with `branchDegree B ∣ k` defines the exact same
vanishing ideal `asymptoteIdeal B`. -/
theorem paramCurveIdeal_truncBranchPoly_eq_asymptoteIdeal
    {B : SpaceInfinityBranch} {k : ℕ+} (hk : branchDegree B ∣ k) {a b : ℕ → ℂ}
    (ha : ∀ j ≤ (k : ℕ), a j = puiseuxCoeff B.φ₂ ((j : ℚ) / (k : ℕ)))
    (hb : ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ))) :
    paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k b) = asymptoteIdeal B := by
  let nB : ℕ+ := branchDegree B
  let d : ℕ+ := ⟨(k : ℕ) / (nB : ℕ),
    Nat.div_pos (Nat.le_of_dvd k.pos (PNat.dvd_iff.mp hk)) nB.pos⟩
  have hmul : nB * d = k := PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp hk))
  have hq₂ : (asymptotePolyX2 B).comp (Polynomial.X ^ (d : ℕ)) = truncBranchPoly k a := by
    rw [asymptotePolyX2_def]
    exact truncBranchPoly_comp_pow_as hmul
      (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_left _ _)) ha
  have hq₃ : (asymptotePolyX3 B).comp (Polynomial.X ^ (d : ℕ)) = truncBranchPoly k b := by
    rw [asymptotePolyX3_def]
    exact truncBranchPoly_comp_pow_as hmul
      (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_right _ _)) hb
  rw [asymptoteIdeal_def, ← hq₂, ← hq₃, ← hmul]
  exact paramCurveIdeal_comp_pow nB d (asymptotePolyX2 B) (asymptotePolyX3 B)

/-- **Theorem 3 (full `IsGAsymptote` version)**: under the hypotheses of
`theorem_T_final`, every solution `b` of the triangular system `Λ_j = 0` (`j = 0, ..., k`) produces
the exact g-asymptote `paramCurveIdeal k q₂ q₃ = asymptoteIdeal B` of `V(I)` at `B`, with exact
degree `branchDegree B` and proper reduced parametrization `asymptoteParam B`. -/
theorem theorem_T_final_isGAsymptote
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂) (hstd : HasAllInfinityPointsStandard I)
    {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hdeh₁ : TauCeti.dehomogenize 2 H₁ = h₁) (hdeh₂ : TauCeti.dehomogenize 2 H₂ = h₂)
    {Bp : PlaneInfinityBranch} (hBp : IsPlaneInfinityBranchOf fp Bp)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0)
    {k : ℕ+} (hk : ramificationIndex Bp.φ₂ ∣ k) :
    let a : ℕ → ℂ := fun j ↦ puiseuxCoeff Bp.φ₂ ((j : ℚ) / (k : ℕ))
    ∃ (j₀ : ℕ) (B : SpaceInfinityBranch),
      IsSpaceInfinityBranchOf I B ∧ B.toPlane = Bp ∧ rhoLead H₂ k j₀ a ≠ 0 ∧
      (∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0) ∧
      (∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0) ∧
      (∀ n ≥ j₀, ∀ b : ℕ → ℂ, ((∀ j ≤ (k : ℕ), lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j = 0) ↔
        ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ)))) ∧
      (∀ n ≥ j₀, ∀ b : ℕ → ℂ, (∀ j ≤ (k : ℕ), lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j = 0) →
        let q₂ := truncBranchPoly k a; let q₃ := truncBranchPoly k b
        paramCurveIdeal k q₂ q₃ = asymptoteIdeal B ∧
          IsGAsymptote I (paramCurveIdeal k q₂ q₃) B ∧
          curveDegree (spaceCurveLocus (paramCurveIdeal k q₂ q₃)) = (branchDegree B : ℕ∞) ∧
          branchDegree B ∣ k ∧
          IsProperParam (asymptoteParam B) ∧
          ∀ t : ℂ,
            paramMap k q₂ q₃ t = asymptoteParam B (t ^ ((k : ℕ) / (branchDegree B : ℕ)))) := by
  intro a
  obtain ⟨j₀, B, hSpace, htoPlane, hlead, hh2, hh1, hiff, hsol_all⟩ :=
    theorem_T_final hproj hstd hH₁ hH₂ hdeh₁ hdeh₂ hBp hden hk
  refine ⟨j₀, B, hSpace, htoPlane, hlead, hh2, hh1, hiff, fun n hn b hsol ↦ ?_⟩
  obtain ⟨-, -, -, -, hnB_dvd, -⟩ := hsol_all n hn b hsol
  have ha : ∀ j ≤ (k : ℕ), a j = puiseuxCoeff B.φ₂ ((j : ℚ) / (k : ℕ)) := fun j _ ↦ by
    have hφ₂ : B.φ₂ = Bp.φ₂ := by
      simpa using congrArg (fun b : PlaneInfinityBranch ↦ b.φ₂) htoPlane
    simp [a, hφ₂]
  have hb : ∀ j ≤ (k : ℕ), b j = puiseuxCoeff B.φ₃ ((j : ℚ) / (k : ℕ)) := (hiff n hn b).mp hsol
  have hideal : paramCurveIdeal k (truncBranchPoly k a) (truncBranchPoly k b) =
      asymptoteIdeal B :=
    paramCurveIdeal_truncBranchPoly_eq_asymptoteIdeal hnB_dvd ha hb
  let nB : ℕ+ := branchDegree B
  let d : ℕ+ := ⟨(k : ℕ) / (nB : ℕ),
    Nat.div_pos (Nat.le_of_dvd k.pos (PNat.dvd_iff.mp hnB_dvd)) nB.pos⟩
  have hmul : nB * d = k := PNat.eq (Nat.mul_div_cancel' (PNat.dvd_iff.mp hnB_dvd))
  have hq₂ : (asymptotePolyX2 B).comp (Polynomial.X ^ (d : ℕ)) = truncBranchPoly k a := by
    rw [asymptotePolyX2_def]
    exact truncBranchPoly_comp_pow_as hmul
      (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_left _ _)) ha
  have hq₃ : (asymptotePolyX3 B).comp (Polynomial.X ^ (d : ℕ)) = truncBranchPoly k b := by
    rw [asymptotePolyX3_def]
    exact truncBranchPoly_comp_pow_as hmul
      (PNat.dvd_iff.mpr (by rw [branchDegree_def]; exact Nat.dvd_lcm_right _ _)) hb
  refine ⟨hideal, hideal ▸ isGAsymptote_asymptoteIdeal hSpace,
    hideal ▸ curveDegree_asymptoteIdeal_eq B, hnB_dvd, isProperParam_asymptoteParam B, fun t ↦ ?_⟩
  rw [show (k : ℕ) / (branchDegree B : ℕ) = (d : ℕ) from rfl, asymptoteParam_def,
    ← hq₂, ← hq₃, ← hmul]
  exact paramMap_comp_pow nB d (asymptotePolyX2 B) (asymptotePolyX3 B) t

end Papers.arxiv_2503_03390
