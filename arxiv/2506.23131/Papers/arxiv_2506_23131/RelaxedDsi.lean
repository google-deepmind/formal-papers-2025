module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_23131.DinkelbachTwoStep
public import Papers.arxiv_2506_23131.MedianSubdifferential

/-!
# Relaxed Three-Step DSI Iteration and Monotone Ratio Descent

Relaxed linear-minorant subproblem `min_{‖x‖_p = 1} (‖x‖_∞ - ⟨x, s⟩)` (`L(s)`), dual `ℓ^1`-norm
sign characterization for all `p ∈ [1, ∞]`, subgradient `ℓ^1` norm lower bound and strict descent
criterion (Lemma 3.3 and Remark A.1), and monotone ratio descent of the three-step and Algorithm
3.1 accepted DSI sequences (Theorem 3.2) in Sihong Shao, Chuan Yang, and Xinyang Ye, *Conductance
Estimation in Digraphs: Submodular Transformation, Lovász Extension, and Dinkelbach Iteration*
(`arXiv:2506.23131v1`, `article.tex`, Section 3 and Appendix A),
developed in `namespace Papers.arxiv_2506_23131` on top of
`Papers.arxiv_2506_23131.DinkelbachTwoStep` and
`Papers.arxiv_2506_23131.MedianSubdifferential`.

## Main declarations

- **Relaxed subproblem (`p ∈ [1, ∞]`)**: `dsiSubproblemObj`, `dsiSubproblemVal`,
  `exists_isMinOn_dsiSubproblemObj`, `isLeast_dsiSubproblemVal`,
  `IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal`, `dsiSubproblemObj_ge_mul_one_sub_sum_abs`,
  `dsiSubproblemVal_neg_iff`, `dsiSubproblemVal_nonneg_iff`.
- **Subgradient bounds, Remark A.1, Lemma 3.3, Theorem 3.2, and Algorithm 3.1**:
  `dotProduct_self_eq_norm_of_mem_vecSubdiff_dinkelbachQ`,
  `one_le_sum_abs_of_mem_vecSubdiff_dinkelbachQ`,
  `sum_abs_eq_one_iff_forall_div_norm_mem_setSgn`,
  `one_lt_sum_abs_iff_exists_div_norm_notMem_setSgn`, `dinkelbachQ_const`,
  `dsiSubproblemObj_const_nonneg`, `isNonconstantVec_of_isMinOn_of_dsiSubproblemVal_neg`,
  `isNonconstantVec_of_isMinOn_of_one_lt_sum_abs`,
  `dsiRatio_lt_of_isMinOn_of_dsiSubproblemVal_neg`, `dsiRatio_lt_of_isMinOn_of_one_lt_sum_abs`,
  `dsiRatio_le_of_le_zero`, `dsiSubproblemVal_nonpos_of_mem_vecSubdiff`,
  `dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one`, `dsiRatio_le_of_isMinOn`, `IsThreeStepDsiSeq`,
  `IsThreeStepDsiSeq.antitone`, `IsThreeStepDsiSeq.tendsto`, `IsDsiAcceptedSeq`,
  `IsDsiAcceptedSeq.isNonconstantVec`, `IsDsiAcceptedSeq.antitone`, `IsDsiAcceptedSeq.tendsto`,
  `exists_isDsiAcceptedSeq`, `exists_const_isMinOn_lpUnitSphere_one_singleArc2`,
  `dsiSeq_singleArc2_witnesses`.

## Source correspondence

- `article.tex`:
  - Section 3, eq. (3.5), Algorithm 3.1, and
    Theorem 3.2 (`\label{them:monotonicity}`, lines 618–693): `dsiSubproblemObj`,
    `IsThreeStepDsiSeq`, `IsDsiAcceptedSeq`, `dsiRatio_le_of_isMinOn`,
    `IsThreeStepDsiSeq.antitone`, and `IsDsiAcceptedSeq.antitone`.
  - Section 3.1, Lemma 3.3 (`\label{lem:realation rsL and decrease}`,
    lines 704–723): `dsiSubproblemVal`, `dsiSubproblemVal_neg_iff`,
    `sum_abs_eq_one_iff_forall_div_norm_mem_setSgn`, and
    `dsiRatio_lt_of_isMinOn_of_one_lt_sum_abs`.
  - Appendix A, Remark A.1 (`\label{remark: nonconstant}`,
    lines 1250–1270): `isNonconstantVec_of_isMinOn_of_dsiSubproblemVal_neg` and
    `exists_const_isMinOn_lpUnitSphere_one_singleArc2`.

## Formalization Notes

- `article.tex`, Section 3, Theorem 3.2 (line 666) and Appendix A,
  Remark A.1 (line 1252) (`arXiv:2506.23131v1`): when `L(s^k) = 0` (`∑_i |s_i^k| = 1`), `p = 1`
  minimizers on `lpUnitSphere 1 V` need not be nonconstant
  (`exists_const_isMinOn_lpUnitSphere_one_singleArc2`). `IsThreeStepDsiSeq` records
  `IsNonconstantVec (x (k + 1))` and `IsDsiAcceptedSeq` enforces `L(s^k) < 0`.
-/

public section

open Filter Set Matrix Optimization
open scoped BigOperators Topology

namespace Papers.arxiv_2506_23131

/-! ### 1. Relaxed subproblem objective `dsiSubproblemObj` and value `dsiSubproblemVal` -/

section SubproblemObjective

section Basic
variable {V : Type*} [Fintype V]

/-- Relaxed DSI subproblem objective `L(x, s) = ‖x‖_∞ - x ⬝ᵥ s` on `V → ℝ`. -/
noncomputable def dsiSubproblemObj (s x : V → ℝ) : ℝ := ‖x‖ - x ⬝ᵥ s

theorem dsiSubproblemObj_def (s : V → ℝ) : dsiSubproblemObj s = fun x ↦ ‖x‖ - x ⬝ᵥ s := by rfl
@[simp, grind =] theorem dsiSubproblemObj_apply (s x : V → ℝ) :
    dsiSubproblemObj s x = ‖x‖ - x ⬝ᵥ s := by rfl

/-- `dsiSubproblemObj s` vanishes at `0`. -/
theorem dsiSubproblemObj_zero (s : V → ℝ) : dsiSubproblemObj s 0 = 0 := by simp

/-- Positive `1`-homogeneity of `dsiSubproblemObj s` under nonnegative scalar multiplication. -/
theorem dsiSubproblemObj_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (s x : V → ℝ) :
    dsiSubproblemObj s (t • x) = t * dsiSubproblemObj s x := by
  rw [dsiSubproblemObj_apply, dsiSubproblemObj_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht, smul_dotProduct, smul_eq_mul]; ring

/-- Continuity of `dsiSubproblemObj s` on `V → ℝ`. -/
theorem continuous_dsiSubproblemObj (s : V → ℝ) : Continuous (dsiSubproblemObj s) := by
  rw [dsiSubproblemObj_def]; change Continuous fun x : V → ℝ ↦ ‖x‖ - ∑ i, x i * s i; fun_prop

/-- Optimal value `L(s) = inf_{‖x‖_p = 1} (‖x‖_∞ - x ⬝ᵥ s)` of the relaxed DSI subproblem over
`lpUnitSphere p V`. -/
noncomputable def dsiSubproblemVal (p : ENNReal) (s : V → ℝ) : ℝ :=
  sInf (dsiSubproblemObj s '' lpUnitSphere p V)

theorem dsiSubproblemVal_def (p : ENNReal) (s : V → ℝ) :
    dsiSubproblemVal p s = sInf (dsiSubproblemObj s '' lpUnitSphere p V) := by rfl

/-- If `x ∈ lpUnitSphere p V` minimizes `dsiSubproblemObj s` on `lpUnitSphere p V`, then
`dsiSubproblemObj s x = dsiSubproblemVal p s`. -/
theorem IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal {p : ENNReal} {s x : V → ℝ}
    (hmin : IsMinOn (dsiSubproblemObj s) (lpUnitSphere p V) x) (hx : x ∈ lpUnitSphere p V) :
    dsiSubproblemObj s x = dsiSubproblemVal p s := by
  rw [dsiSubproblemVal_def]
  exact le_antisymm
    (le_csInf ⟨dsiSubproblemObj s x, ⟨x, hx, rfl⟩⟩ fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmin hy)
    (csInf_le hmin.bddBelow ⟨x, hx, rfl⟩)

private lemma dotProduct_le_norm_mul_sum_abs (x s : V → ℝ) :
    x ⬝ᵥ s ≤ ‖x‖ * ∑ i, |s i| := by
  rw [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ (mul_le_abs_mul_abs (x i) (s i)).trans
    (mul_le_mul_of_nonneg_right
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) (abs_nonneg (s i)))

/-- Hölder lower bound `‖x‖_∞ * (1 - ∑ i, |s i|) ≤ dsiSubproblemObj s x` for all `s, x : V → ℝ`. -/
theorem dsiSubproblemObj_ge_mul_one_sub_sum_abs (s x : V → ℝ) :
    ‖x‖ * (1 - ∑ i, |s i|) ≤ dsiSubproblemObj s x := by
  rw [dsiSubproblemObj_apply]; linarith [dotProduct_le_norm_mul_sum_abs x s]

end Basic

section NormedSphere
variable {p : ENNReal} {V : Type*} [Fintype V]

/-- Boundedness below of `dsiSubproblemObj s` on `lpUnitSphere p V` for `1 ≤ p`. -/
theorem bddBelow_image_dsiSubproblemObj (p : ENNReal) [Fact (1 ≤ p)] (s : V → ℝ) :
    BddBelow (dsiSubproblemObj s '' lpUnitSphere p V) :=
  isCompact_lpUnitSphere.bddBelow_image (continuous_dsiSubproblemObj s).continuousOn

/-- Pointwise lower bound `dsiSubproblemVal p s ≤ dsiSubproblemObj s x` for any
`x ∈ lpUnitSphere p V` (`1 ≤ p`). -/
theorem dsiSubproblemVal_le_of_mem_lpUnitSphere [Fact (1 ≤ p)] {s x : V → ℝ}
    (hx : x ∈ lpUnitSphere p V) : dsiSubproblemVal p s ≤ dsiSubproblemObj s x :=
  csInf_le (bddBelow_image_dsiSubproblemObj p s) ⟨x, hx, rfl⟩

end NormedSphere

section AttainmentAndSign
variable {p : ENNReal} {V : Type*} [Fintype V] [Nonempty V]

/-- Existence of a global minimizer of `dsiSubproblemObj s` on `lpUnitSphere p V` for `1 ≤ p` and
nonempty `V`. -/
theorem exists_isMinOn_dsiSubproblemObj (p : ENNReal) [Fact (1 ≤ p)] (s : V → ℝ) :
    ∃ x ∈ lpUnitSphere p V, IsMinOn (dsiSubproblemObj s) (lpUnitSphere p V) x :=
  isCompact_lpUnitSphere.exists_isMinOn lpUnitSphere_nonempty
    (continuous_dsiSubproblemObj s).continuousOn

/-- Attainment (`IsLeast`) of `dsiSubproblemVal p s` on `dsiSubproblemObj s '' lpUnitSphere p V`
for `1 ≤ p` and nonempty `V`. -/
theorem isLeast_dsiSubproblemVal (p : ENNReal) [Fact (1 ≤ p)] (s : V → ℝ) :
    IsLeast (dsiSubproblemObj s '' lpUnitSphere p V) (dsiSubproblemVal p s) := by
  obtain ⟨x, hx, hmin⟩ := exists_isMinOn_dsiSubproblemObj p s
  rw [← IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal hmin hx]
  exact ⟨⟨x, hx, rfl⟩, fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hmin hy⟩

/-- When `∑ i, |s i| ≤ 1`, `dsiSubproblemVal p s` is nonnegative (`1 ≤ p`, nonempty `V`). -/
theorem dsiSubproblemVal_nonneg_of_sum_abs_le_one [Fact (1 ≤ p)] {s : V → ℝ}
    (hs : ∑ i, |s i| ≤ 1) : 0 ≤ dsiSubproblemVal p s := by
  rw [dsiSubproblemVal_def]
  refine le_csInf (lpUnitSphere_nonempty.image _) fun _ ⟨x, _, hxEq⟩ ↦ hxEq ▸ ?_
  exact (mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hs)).trans
    (dsiSubproblemObj_ge_mul_one_sub_sum_abs s x)

private lemma norm_posSign_comp (s : V → ℝ) : ‖fun i ↦ posSign (s i)‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_posSign]
  · simpa only [Real.norm_eq_abs, abs_posSign] using norm_le_pi_norm (fun i ↦ posSign (s i)) i₀

/-- Upper bound on `dsiSubproblemVal p s` via radial projection of `fun i ↦ posSign (s i)` onto
`lpUnitSphere p V` (`1 ≤ p`, nonempty `V`). -/
theorem dsiSubproblemVal_le_one_sub_sum_abs_div (p : ENNReal) [Fact (1 ≤ p)] (s : V → ℝ) :
    dsiSubproblemVal p s ≤
      (1 - ∑ i, |s i|) / ‖WithLp.toLp p (fun i ↦ posSign (s i))‖ := by
  let u : V → ℝ := fun i ↦ posSign (s i)
  have hu_norm : ‖u‖ = 1 := norm_posSign_comp s
  have hu_ne : u ≠ 0 := norm_pos_iff.mp (hu_norm.symm ▸ zero_lt_one)
  have hpos : 0 < ‖WithLp.toLp p u‖ := norm_toLp_pos_of_ne_zero hu_ne
  have hmem : (‖WithLp.toLp p u‖)⁻¹ • u ∈ lpUnitSphere p V :=
    inv_norm_toLp_smul_mem_lpUnitSphere hu_ne
  have hu_dot : u ⬝ᵥ s = ∑ i, |s i| := by simp only [u, dotProduct, posSign_mul_self]
  refine (dsiSubproblemVal_le_of_mem_lpUnitSphere hmem).trans_eq ?_
  rw [dsiSubproblemObj_smul_of_nonneg (inv_nonneg.mpr hpos.le), dsiSubproblemObj_apply,
    hu_norm, hu_dot, div_eq_inv_mul]

/-- Dual `ℓ^1`-norm characterization of strict negativity: for every `1 ≤ p` on a nonempty finite
vertex set `V`, `dsiSubproblemVal p s < 0 ↔ 1 < ∑ i, |s i|`. -/
theorem dsiSubproblemVal_neg_iff (p : ENNReal) [Fact (1 ≤ p)] (s : V → ℝ) :
    dsiSubproblemVal p s < 0 ↔ 1 < ∑ i, |s i| := by
  refine ⟨fun hneg ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra hle
    exact (not_lt_of_ge (dsiSubproblemVal_nonneg_of_sum_abs_le_one (not_lt.mp hle))) hneg
  · have hu_ne : (fun i ↦ posSign (s i)) ≠ 0 :=
      norm_pos_iff.mp ((norm_posSign_comp s).symm ▸ zero_lt_one)
    have hpos : 0 < ‖WithLp.toLp p (fun i ↦ posSign (s i))‖ := norm_toLp_pos_of_ne_zero hu_ne
    exact (dsiSubproblemVal_le_one_sub_sum_abs_div p s).trans_lt
      (div_neg_of_neg_of_pos (sub_neg.mpr hgt) hpos)

/-- Dual `ℓ^1`-norm characterization of nonnegativity: for every `1 ≤ p` on a nonempty finite
vertex set `V`, `0 ≤ dsiSubproblemVal p s ↔ ∑ i, |s i| ≤ 1`. -/
theorem dsiSubproblemVal_nonneg_iff (p : ENNReal) [Fact (1 ≤ p)] (s : V → ℝ) :
    0 ≤ dsiSubproblemVal p s ↔ ∑ i, |s i| ≤ 1 := by
  rw [← not_lt, dsiSubproblemVal_neg_iff, not_lt]

end AttainmentAndSign

end SubproblemObjective

/-! ### 2. Subgradient `ℓ^1` lower bound, Remark A.1, Lemma 3.3, Theorem 3.2, and Algorithm 3.1 -/

section SubgradientDescentAndMonotonicity

section SubgradientNormLowerBound
variable {V : Type*} [Fintype V]

/-- Euler identity at the current iterate: for any nonconstant `x` and any subgradient
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` (`IsNonnegWeightMatrix`, `HasPosTotalDegree`),
`x ⬝ᵥ s = ‖x‖`. -/
theorem dotProduct_self_eq_norm_of_mem_vecSubdiff_dinkelbachQ {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) :
    x ⬝ᵥ s = ‖x‖ := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hx; exact ⟨i⟩
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  have hN : 0 < weightedMedianDev W x := weightedMedianDev_pos_of_isNonconstantVec hW hpos hx
  exact (dinkelbachQ_dotProduct_eq hs).trans (dinkelbachQ_dsiRatio hvol.ne' hN.ne')

/-- Every subgradient `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` at a nonconstant `x` has
`ℓ^1` norm `1 ≤ ∑ i, |s i|`. -/
theorem one_le_sum_abs_of_mem_vecSubdiff_dinkelbachQ {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) :
    1 ≤ ∑ i, |s i| := by
  have hdot := dotProduct_self_eq_norm_of_mem_vecSubdiff_dinkelbachQ hW hpos hx hs
  have hge := dsiSubproblemObj_ge_mul_one_sub_sum_abs s x
  rw [dsiSubproblemObj_apply, hdot, sub_self] at hge
  linarith [nonpos_of_mul_nonpos_right hge hx.norm_pos]

/-- Equality case `∑ i, |s i| = 1` for `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` at
nonconstant `x`: holds if and only if `∀ i, x i / ‖x‖ ∈ setSgn (s i)`. -/
theorem sum_abs_eq_one_iff_forall_div_norm_mem_setSgn {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) :
    (∑ i, |s i|) = 1 ↔ ∀ i, x i / ‖x‖ ∈ setSgn (s i) := by
  have hnx : 0 < ‖x‖ := hx.norm_pos
  have hdot := dotProduct_self_eq_norm_of_mem_vecSubdiff_dinkelbachQ hW hpos hx hs
  have hIcc : ∀ i, x i / ‖x‖ ∈ Set.Icc (-1) 1 := fun i ↦ by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hnx, div_le_one hnx]
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hterm_nn : ∀ i, 0 ≤ |s i| - (x i / ‖x‖) * s i := fun i ↦ by
    have hmul : (x i / ‖x‖) * s i ≤ |s i| :=
      (mul_le_abs_mul_abs _ _).trans
        ((mul_le_mul_of_nonneg_right (abs_le.mpr (hIcc i)) (abs_nonneg _)).trans_eq (one_mul _))
    linarith
  have hsum_div : (∑ i, (x i / ‖x‖) * s i) = 1 := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    change (x ⬝ᵥ s) / ‖x‖ = 1
    rw [hdot, div_self hnx.ne']
  have hdiff : (∑ i, (|s i| - (x i / ‖x‖) * s i)) = (∑ i, |s i|) - 1 := by
    rw [Finset.sum_sub_distrib, hsum_div]
  refine ⟨fun h1 i ↦ mem_setSgn_iff.mpr ⟨hIcc i, ?_⟩, fun hall ↦ ?_⟩
  · have hzero : (∑ k, (|s k| - (x k / ‖x‖) * s k)) = 0 := by linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hterm_nn k).mp hzero i
      (Finset.mem_univ i)
    linarith
  · have hzero : (∑ k, (|s k| - (x k / ‖x‖) * s k)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by linarith [mul_eq_abs_of_mem_setSgn (hall k)]
    linarith

/-- Strict inequality `1 < ∑ i, |s i|` for `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` at
nonconstant `x` holds if and only if `∃ i, x i / ‖x‖ ∉ setSgn (s i)`. -/
theorem one_lt_sum_abs_iff_exists_div_norm_notMem_setSgn {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) :
    1 < ∑ i, |s i| ↔ ∃ i, x i / ‖x‖ ∉ setSgn (s i) := by
  have hle := one_le_sum_abs_of_mem_vecSubdiff_dinkelbachQ hW hpos hx hs
  have hlt_iff : 1 < ∑ i, |s i| ↔ (∑ i, |s i|) ≠ 1 :=
    ⟨fun h ↦ h.ne', fun hne ↦ lt_of_le_of_ne hle hne.symm⟩
  rw [hlt_iff, ne_eq, sum_abs_eq_one_iff_forall_div_norm_mem_setSgn hW hpos hx hs, not_forall]

end SubgradientNormLowerBound

section RemarkA1AndDescent
variable {V : Type*} [Fintype V]

/-- Evaluating `dinkelbachQ W r` on any constant vector `fun _ ↦ c` yields `|c|` whenever
`digraphVol W Finset.univ ≠ 0`. -/
theorem dinkelbachQ_const {W : Matrix V V ℝ} (hvol : digraphVol W Finset.univ ≠ 0) (r c : ℝ) :
    dinkelbachQ W r (fun _ ↦ c) = |c| := by
  rw [dinkelbachQ_def, edgeSumAbs_const, absNetImbalance_const, weightedMedianDev_const]
  field_simp [hvol]; ring

private lemma nonempty_of_digraphVol_univ_ne_zero {W : Matrix V V ℝ}
    (hvol : digraphVol W Finset.univ ≠ 0) : Nonempty V := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  exact hvol (by simp [digraphVol_def])

/-- Constant-vector nonnegativity: for any subgradient `s ∈ vecSubdiff (dinkelbachQ W r) x` and
scalar `c : ℝ`, `0 ≤ dsiSubproblemObj s (fun _ ↦ c)` whenever `digraphVol W Finset.univ ≠ 0`. -/
theorem dsiSubproblemObj_const_nonneg {W : Matrix V V ℝ} (hvol : digraphVol W Finset.univ ≠ 0)
    {r : ℝ} {x s : V → ℝ} (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (c : ℝ) :
    0 ≤ dsiSubproblemObj s (fun _ ↦ c) := by
  have : Nonempty V := nonempty_of_digraphVol_univ_ne_zero hvol
  have hle := dotProduct_le_dinkelbachQ hs (fun _ ↦ c)
  rw [dinkelbachQ_const hvol r c] at hle
  rw [dsiSubproblemObj_apply, pi_norm_const, Real.norm_eq_abs]
  linarith

/-- Nonconstancy of strict-descent minimizers: whenever `digraphVol W Finset.univ ≠ 0`,
`s ∈ vecSubdiff (dinkelbachQ W r) x`, and `dsiSubproblemVal p s < 0`, every global minimizer
`xNext ∈ lpUnitSphere p V` of `dsiSubproblemObj s` is automatically nonconstant. -/
theorem isNonconstantVec_of_isMinOn_of_dsiSubproblemVal_neg {W : Matrix V V ℝ} {p : ENNReal}
    (hvol : digraphVol W Finset.univ ≠ 0) {r : ℝ} {x s xNext : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (hL : dsiSubproblemVal p s < 0)
    (hxNext : xNext ∈ lpUnitSphere p V)
    (hmin : IsMinOn (dsiSubproblemObj s) (lpUnitSphere p V) xNext) :
    IsNonconstantVec xNext := by
  have : Nonempty V := nonempty_of_digraphVol_univ_ne_zero hvol
  by_contra hconst
  rw [not_isNonconstantVec_iff] at hconst
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hfun : xNext = fun _ ↦ xNext i₀ := funext fun i ↦ hconst i i₀
  have hnn : 0 ≤ dsiSubproblemObj s xNext :=
    hfun ▸ dsiSubproblemObj_const_nonneg hvol hs (xNext i₀)
  linarith [IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal hmin hxNext]

/-- Nonconstancy of minimizers under `1 < ∑ i, |s i|` (`1 ≤ p`,
`digraphVol W Finset.univ ≠ 0`). -/
theorem isNonconstantVec_of_isMinOn_of_one_lt_sum_abs {W : Matrix V V ℝ} {p : ENNReal}
    [Fact (1 ≤ p)] (hvol : digraphVol W Finset.univ ≠ 0) {r : ℝ} {x s xNext : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (hs1 : 1 < ∑ i, |s i|)
    (hxNext : xNext ∈ lpUnitSphere p V)
    (hmin : IsMinOn (dsiSubproblemObj s) (lpUnitSphere p V) xNext) :
    IsNonconstantVec xNext := by
  have : Nonempty V := nonempty_of_digraphVol_univ_ne_zero hvol
  exact isNonconstantVec_of_isMinOn_of_dsiSubproblemVal_neg hvol hs
    ((dsiSubproblemVal_neg_iff p s).mpr hs1) hxNext hmin

private lemma mul_dsiRatio_sub_le_dsiSubproblemObj_mul_vol {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {r : ℝ} {x s y : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (hy : IsNonconstantVec y) :
    2 * weightedMedianDev W y * (dsiRatio W y - r) ≤
      dsiSubproblemObj s y * digraphVol W Finset.univ := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hy; exact ⟨i⟩
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  have hNy : 0 < weightedMedianDev W y := weightedMedianDev_pos_of_isNonconstantVec hW hpos hy
  have hminor : ‖y‖ - dinkelbachQ W r y ≤ dsiSubproblemObj s y := by
    rw [dsiSubproblemObj_apply]; linarith [dotProduct_le_dinkelbachQ hs y]
  have hid := norm_sub_dinkelbachQ_mul_digraphVol hvol.ne' r y
  have hnum : dsiRatio W y * weightedMedianDev W y = dsiNumerator W y := by
    rw [dsiRatio_def, div_mul_cancel₀ _ hNy.ne']
  linarith [mul_le_mul_of_nonneg_right hminor hvol.le]

/-- Strict descent under `dsiSubproblemVal p s < 0`: for any `s ∈ vecSubdiff (dinkelbachQ W r) x`
with `dsiSubproblemVal p s < 0` and any minimizer `xNext ∈ lpUnitSphere p V` of
`dsiSubproblemObj s`, `xNext` is nonconstant and `dsiRatio W xNext < r`. -/
theorem dsiRatio_lt_of_isMinOn_of_dsiSubproblemVal_neg {W : Matrix V V ℝ} {p : ENNReal}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {r : ℝ} {x s xNext : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (hL : dsiSubproblemVal p s < 0)
    (hxNext : xNext ∈ lpUnitSphere p V)
    (hmin : IsMinOn (dsiSubproblemObj s) (lpUnitSphere p V) xNext) :
    IsNonconstantVec xNext ∧ dsiRatio W xNext < r := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp (ne_zero_of_mem_lpUnitSphere hxNext)
  have : Nonempty V := ⟨i₀⟩
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  have hnc : IsNonconstantVec xNext :=
    isNonconstantVec_of_isMinOn_of_dsiSubproblemVal_neg hvol.ne' hs hL hxNext hmin
  have hN : 0 < weightedMedianDev W xNext :=
    weightedMedianDev_pos_of_isNonconstantVec hW hpos hnc
  have hle := mul_dsiRatio_sub_le_dsiSubproblemObj_mul_vol hW hpos hs hnc
  rw [IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal hmin hxNext] at hle
  have hprod_neg : 2 * weightedMedianDev W xNext * (dsiRatio W xNext - r) < 0 :=
    hle.trans_lt (mul_neg_of_neg_of_pos hL hvol)
  exact ⟨hnc, sub_neg.mp (neg_of_mul_neg_right hprod_neg (by positivity))⟩

/-- Strict descent under `1 < ∑ i, |s i|` (`1 ≤ p`): for any `s ∈ vecSubdiff (dinkelbachQ W r) x`
with `1 < ∑ i, |s i|` and any minimizer `xNext ∈ lpUnitSphere p V` of `dsiSubproblemObj s`, `xNext`
is nonconstant and `dsiRatio W xNext < r`. -/
theorem dsiRatio_lt_of_isMinOn_of_one_lt_sum_abs {W : Matrix V V ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {r : ℝ} {x s xNext : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (hs1 : 1 < ∑ i, |s i|)
    (hxNext : xNext ∈ lpUnitSphere p V)
    (hmin : IsMinOn (dsiSubproblemObj s) (lpUnitSphere p V) xNext) :
    IsNonconstantVec xNext ∧ dsiRatio W xNext < r := by
  obtain ⟨i₀, _⟩ := Function.ne_iff.mp (ne_zero_of_mem_lpUnitSphere hxNext)
  have : Nonempty V := ⟨i₀⟩
  exact dsiRatio_lt_of_isMinOn_of_dsiSubproblemVal_neg hW hpos hs
    ((dsiSubproblemVal_neg_iff p s).mpr hs1) hxNext hmin

/-- One-step ratio monotonicity: for any `s ∈ vecSubdiff (dinkelbachQ W r) x` and any nonconstant
`xNext` satisfying `dsiSubproblemObj s xNext ≤ 0`, `dsiRatio W xNext ≤ r`. -/
theorem dsiRatio_le_of_le_zero {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {r : ℝ} {x s xNext : V → ℝ}
    (hs : s ∈ vecSubdiff (dinkelbachQ W r) x) (hxNext : IsNonconstantVec xNext)
    (hobj : dsiSubproblemObj s xNext ≤ 0) : dsiRatio W xNext ≤ r := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hxNext; exact ⟨i⟩
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  have hN : 0 < weightedMedianDev W xNext :=
    weightedMedianDev_pos_of_isNonconstantVec hW hpos hxNext
  have hle := (mul_dsiRatio_sub_le_dsiSubproblemObj_mul_vol hW hpos hs hxNext).trans
    (mul_nonpos_of_nonpos_of_nonneg hobj hvol.le)
  linarith [nonpos_of_mul_nonpos_right hle (by positivity : 0 < 2 * weightedMedianDev W xNext)]

/-- For any nonconstant `x` and `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` (`1 ≤ p`),
`dsiSubproblemVal p s ≤ 0`. -/
theorem dsiSubproblemVal_nonpos_of_mem_vecSubdiff {W : Matrix V V ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) :
    dsiSubproblemVal p s ≤ 0 := by
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx.norm_pos
  have hpos_lp : 0 < ‖WithLp.toLp p x‖ := norm_toLp_pos_of_ne_zero hx_ne
  have hmem : (‖WithLp.toLp p x‖)⁻¹ • x ∈ lpUnitSphere p V :=
    inv_norm_toLp_smul_mem_lpUnitSphere hx_ne
  have hdot := dotProduct_self_eq_norm_of_mem_vecSubdiff_dinkelbachQ hW hpos hx hs
  refine (dsiSubproblemVal_le_of_mem_lpUnitSphere hmem).trans_eq ?_
  rw [dsiSubproblemObj_smul_of_nonneg (inv_nonneg.mpr hpos_lp.le), dsiSubproblemObj_apply,
    hdot, sub_self, mul_zero]

/-- For any nonconstant `x` and `s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` (`1 ≤ p`),
`dsiSubproblemVal p s = 0 ↔ ∑ i, |s i| = 1`. -/
theorem dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one {W : Matrix V V ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) :
    dsiSubproblemVal p s = 0 ↔ (∑ i, |s i|) = 1 := by
  have : Nonempty V := by obtain ⟨i, _, _⟩ := hx; exact ⟨i⟩
  have hnp := dsiSubproblemVal_nonpos_of_mem_vecSubdiff (p := p) hW hpos hx hs
  have hge1 := one_le_sum_abs_of_mem_vecSubdiff_dinkelbachQ hW hpos hx hs
  have h0_iff : dsiSubproblemVal p s = 0 ↔ 0 ≤ dsiSubproblemVal p s :=
    ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm hnp h⟩
  rw [h0_iff, dsiSubproblemVal_nonneg_iff]
  exact ⟨fun hle ↦ le_antisymm hle hge1, fun heq ↦ heq.le⟩

/-- One-step monotonicity for nonconstant subproblem minimizers (`1 ≤ p`): if `x` is nonconstant,
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x`, and `xNext ∈ lpUnitSphere p V` is a nonconstant
minimizer of `dsiSubproblemObj s` on `lpUnitSphere p V`, then
`dsiRatio W xNext ≤ dsiRatio W x`. -/
theorem dsiRatio_le_of_isMinOn {W : Matrix V V ℝ} {p : ENNReal} [Fact (1 ≤ p)]
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s xNext : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x)
    (hxNext_mem : xNext ∈ lpUnitSphere p V)
    (hmin : IsMinOn (dsiSubproblemObj s) (lpUnitSphere p V) xNext)
    (hxNext : IsNonconstantVec xNext) : dsiRatio W xNext ≤ dsiRatio W x :=
  dsiRatio_le_of_le_zero hW hpos hs hxNext <|
    (IsMinOn.dsiSubproblemObj_eq_dsiSubproblemVal hmin hxNext_mem).trans_le
      (dsiSubproblemVal_nonpos_of_mem_vecSubdiff hW hpos hx hs)

end RemarkA1AndDescent

section Sequences
variable {V : Type*} [Fintype V]

/-- Three-step relaxed DSI iteration sequence `(x, s, r)` for `W` on `lpUnitSphere p V`:
`x 0` is nonconstant with `r 0 = dsiRatio W (x 0)`, and at each step `k`,
`s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k)`, `x (k + 1) ∈ lpUnitSphere p V` is a nonconstant
global minimizer of `dsiSubproblemObj (s k)` on `lpUnitSphere p V`, and
`r (k + 1) = dsiRatio W (x (k + 1))`. -/
def IsThreeStepDsiSeq (W : Matrix V V ℝ) (p : ENNReal) (x s : ℕ → V → ℝ) (r : ℕ → ℝ) : Prop :=
  IsNonconstantVec (x 0) ∧ r 0 = dsiRatio W (x 0) ∧
    ∀ k, s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k) ∧ x (k + 1) ∈ lpUnitSphere p V ∧
      IsMinOn (dsiSubproblemObj (s k)) (lpUnitSphere p V) (x (k + 1)) ∧
      IsNonconstantVec (x (k + 1)) ∧ r (k + 1) = dsiRatio W (x (k + 1))

theorem isThreeStepDsiSeq_def (W : Matrix V V ℝ) (p : ENNReal) (x s : ℕ → V → ℝ) (r : ℕ → ℝ) :
    IsThreeStepDsiSeq W p x s r =
      (IsNonconstantVec (x 0) ∧ r 0 = dsiRatio W (x 0) ∧
        ∀ k, s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k) ∧ x (k + 1) ∈ lpUnitSphere p V ∧
          IsMinOn (dsiSubproblemObj (s k)) (lpUnitSphere p V) (x (k + 1)) ∧
          IsNonconstantVec (x (k + 1)) ∧ r (k + 1) = dsiRatio W (x (k + 1))) := by rfl

@[grind =] theorem isThreeStepDsiSeq_iff {W : Matrix V V ℝ} {p : ENNReal}
    {x s : ℕ → V → ℝ} {r : ℕ → ℝ} :
    IsThreeStepDsiSeq W p x s r ↔
      IsNonconstantVec (x 0) ∧ r 0 = dsiRatio W (x 0) ∧
        ∀ k, s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k) ∧ x (k + 1) ∈ lpUnitSphere p V ∧
          IsMinOn (dsiSubproblemObj (s k)) (lpUnitSphere p V) (x (k + 1)) ∧
          IsNonconstantVec (x (k + 1)) ∧ r (k + 1) = dsiRatio W (x (k + 1)) := by rfl

namespace IsThreeStepDsiSeq
variable {W : Matrix V V ℝ} {p : ENNReal} {x s : ℕ → V → ℝ} {r : ℕ → ℝ}

/-- Every iterate `x k` of a three-step DSI sequence is nonconstant. -/
theorem isNonconstantVec (hseq : IsThreeStepDsiSeq W p x s r) : ∀ k, IsNonconstantVec (x k) := by
  intro k
  cases k with
  | zero => exact hseq.1
  | succ k => exact (hseq.2.2 k).2.2.2.1

/-- Every ratio iterate `r k` equals `dsiRatio W (x k)`. -/
theorem ratio_eq (hseq : IsThreeStepDsiSeq W p x s r) : ∀ k, r k = dsiRatio W (x k) := by
  intro k
  cases k with
  | zero => exact hseq.2.1
  | succ k => exact (hseq.2.2 k).2.2.2.2

/-- Subgradient membership `s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k)` at step `k`. -/
theorem subgrad_mem (hseq : IsThreeStepDsiSeq W p x s r) (k : ℕ) :
    s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k) := by exact (hseq.2.2 k).1

/-- Sphere feasibility `x (k + 1) ∈ lpUnitSphere p V` at step `k`. -/
theorem mem_succ (hseq : IsThreeStepDsiSeq W p x s r) (k : ℕ) :
    x (k + 1) ∈ lpUnitSphere p V := by exact (hseq.2.2 k).2.1

/-- Global subproblem optimality of `x (k + 1)` on `lpUnitSphere p V` at step `k`. -/
theorem isMinOn_succ (hseq : IsThreeStepDsiSeq W p x s r) (k : ℕ) :
    IsMinOn (dsiSubproblemObj (s k)) (lpUnitSphere p V) (x (k + 1)) := by exact (hseq.2.2 k).2.2.1

/-- Monotone ratio descent `Antitone r` for any three-step DSI sequence (`1 ≤ p`). -/
theorem antitone [Fact (1 ≤ p)] (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    (hseq : IsThreeStepDsiSeq W p x s r) : Antitone r :=
  antitone_nat_of_succ_le fun k ↦ by
    have hs := hseq.ratio_eq k ▸ hseq.subgrad_mem k
    rw [hseq.ratio_eq (k + 1), hseq.ratio_eq k]
    exact dsiRatio_le_of_isMinOn hW hpos (hseq.isNonconstantVec k) hs (hseq.mem_succ k)
      (hseq.isMinOn_succ k) (hseq.isNonconstantVec (k + 1))

/-- Global lower bound by `minDirConductance W` and convergence of `r` to `sInf (Set.range r)` for
any three-step DSI sequence (`1 ≤ p`). -/
theorem tendsto [Fact (1 ≤ p)] (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    (hseq : IsThreeStepDsiSeq W p x s r) :
    (∀ k, minDirConductance W ≤ r k) ∧ Tendsto r atTop (𝓝 (sInf (Set.range r))) := by
  obtain ⟨i, j, hij⟩ := hseq.isNonconstantVec 0
  have : Nontrivial V := ⟨⟨i, j, fun h ↦ hij (congrArg (x 0) h)⟩⟩
  have hlb : ∀ k, minDirConductance W ≤ r k := fun k ↦
    hseq.ratio_eq k ▸ (isLeast_dsiRatio hW hpos).2 ⟨x k, hseq.isNonconstantVec k, rfl⟩
  rw [sInf_range]
  exact ⟨hlb, tendsto_atTop_ciInf (hseq.antitone hW hpos)
    ⟨minDirConductance W, by rintro _ ⟨k, rfl⟩; exact hlb k⟩⟩

end IsThreeStepDsiSeq

/-- Accepted DSI iteration sequence modeling the strict-descent acceptance / termination rule:
`x 0` is nonconstant with `r 0 = dsiRatio W (x 0)`, and at each step `k` with
`s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k)`, either `dsiSubproblemVal p (s k) < 0` and
`x (k + 1) ∈ lpUnitSphere p V` minimizes `dsiSubproblemObj (s k)` with
`r (k + 1) = dsiRatio W (x (k + 1))`, or `0 ≤ dsiSubproblemVal p (s k)` and the sequence halts at
`(x k, r k)` without assuming `IsNonconstantVec (x (k + 1))` a priori. -/
def IsDsiAcceptedSeq (W : Matrix V V ℝ) (p : ENNReal) (x s : ℕ → V → ℝ) (r : ℕ → ℝ) : Prop :=
  IsNonconstantVec (x 0) ∧ r 0 = dsiRatio W (x 0) ∧
    ∀ k, s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k) ∧
      ((dsiSubproblemVal p (s k) < 0 ∧ x (k + 1) ∈ lpUnitSphere p V ∧
          IsMinOn (dsiSubproblemObj (s k)) (lpUnitSphere p V) (x (k + 1)) ∧
          r (k + 1) = dsiRatio W (x (k + 1))) ∨
        (0 ≤ dsiSubproblemVal p (s k) ∧ x (k + 1) = x k ∧ r (k + 1) = r k))

theorem isDsiAcceptedSeq_def (W : Matrix V V ℝ) (p : ENNReal) (x s : ℕ → V → ℝ) (r : ℕ → ℝ) :
    IsDsiAcceptedSeq W p x s r =
      (IsNonconstantVec (x 0) ∧ r 0 = dsiRatio W (x 0) ∧
        ∀ k, s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k) ∧
          ((dsiSubproblemVal p (s k) < 0 ∧ x (k + 1) ∈ lpUnitSphere p V ∧
              IsMinOn (dsiSubproblemObj (s k)) (lpUnitSphere p V) (x (k + 1)) ∧
              r (k + 1) = dsiRatio W (x (k + 1))) ∨
            (0 ≤ dsiSubproblemVal p (s k) ∧ x (k + 1) = x k ∧ r (k + 1) = r k))) := by rfl

@[grind =] theorem isDsiAcceptedSeq_iff {W : Matrix V V ℝ} {p : ENNReal}
    {x s : ℕ → V → ℝ} {r : ℕ → ℝ} :
    IsDsiAcceptedSeq W p x s r ↔
      IsNonconstantVec (x 0) ∧ r 0 = dsiRatio W (x 0) ∧
        ∀ k, s k ∈ vecSubdiff (dinkelbachQ W (r k)) (x k) ∧
          ((dsiSubproblemVal p (s k) < 0 ∧ x (k + 1) ∈ lpUnitSphere p V ∧
              IsMinOn (dsiSubproblemObj (s k)) (lpUnitSphere p V) (x (k + 1)) ∧
              r (k + 1) = dsiRatio W (x (k + 1))) ∨
            (0 ≤ dsiSubproblemVal p (s k) ∧ x (k + 1) = x k ∧ r (k + 1) = r k)) := by rfl

namespace IsDsiAcceptedSeq
variable {W : Matrix V V ℝ} {p : ENNReal} {x s : ℕ → V → ℝ} {r : ℕ → ℝ}

/-- Every iterate `x k` of an accepted DSI sequence is automatically nonconstant whenever
`digraphVol W Finset.univ ≠ 0`. -/
theorem isNonconstantVec (hvol : digraphVol W Finset.univ ≠ 0)
    (hseq : IsDsiAcceptedSeq W p x s r) : ∀ k, IsNonconstantVec (x k) := by
  intro k
  induction k with
  | zero => exact hseq.1
  | succ k ih =>
    obtain ⟨hs, ⟨hneg, hmem, hmin, _⟩ | ⟨_, hx_eq, _⟩⟩ := hseq.2.2 k
    · exact isNonconstantVec_of_isMinOn_of_dsiSubproblemVal_neg hvol hs hneg hmem hmin
    · exact hx_eq ▸ ih

/-- Every ratio iterate `r k` of an accepted DSI sequence equals `dsiRatio W (x k)`. -/
theorem ratio_eq (hseq : IsDsiAcceptedSeq W p x s r) : ∀ k, r k = dsiRatio W (x k) := by
  intro k
  induction k with
  | zero => exact hseq.2.1
  | succ k ih =>
    rcases (hseq.2.2 k).2 with ⟨_, _, _, hr_eq⟩ | ⟨_, hx_eq, hr_eq⟩
    · exact hr_eq
    · rw [hr_eq, hx_eq, ih]

/-- Monotone ratio descent `Antitone r` for any accepted DSI sequence. -/
theorem antitone (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    (hseq : IsDsiAcceptedSeq W p x s r) : Antitone r := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  obtain ⟨hs, ⟨hneg, hmem, hmin, hr_eq⟩ | ⟨_, _, hr_eq⟩⟩ := hseq.2.2 k
  · exact hr_eq.trans_le
      (dsiRatio_lt_of_isMinOn_of_dsiSubproblemVal_neg hW hpos hs hneg hmem hmin).2.le
  · exact hr_eq.le

/-- Global lower bound by `minDirConductance W` and convergence of `r` to `sInf (Set.range r)` for
any accepted DSI sequence. -/
theorem tendsto (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    (hseq : IsDsiAcceptedSeq W p x s r) :
    (∀ k, minDirConductance W ≤ r k) ∧ Tendsto r atTop (𝓝 (sInf (Set.range r))) := by
  have hvol : digraphVol W Finset.univ ≠ 0 := by
    obtain ⟨i, _, _⟩ := hseq.1
    have : Nonempty V := ⟨i⟩
    exact hpos.digraphVol_univ_pos.ne'
  obtain ⟨i, j, hij⟩ := hseq.isNonconstantVec hvol 0
  have : Nontrivial V := ⟨⟨i, j, fun h ↦ hij (congrArg (x 0) h)⟩⟩
  have hlb : ∀ k, minDirConductance W ≤ r k := fun k ↦
    hseq.ratio_eq k ▸ (isLeast_dsiRatio hW hpos).2 ⟨x k, hseq.isNonconstantVec hvol k, rfl⟩
  rw [sInf_range]
  exact ⟨hlb, tendsto_atTop_ciInf (hseq.antitone hW hpos)
    ⟨minDirConductance W, by rintro _ ⟨k, rfl⟩; exact hlb k⟩⟩

end IsDsiAcceptedSeq

/-- Existence of an accepted DSI sequence starting from any nonconstant `x₀ : V → ℝ` (`1 ≤ p`). -/
theorem exists_isDsiAcceptedSeq {W : Matrix V V ℝ} (p : ENNReal) [Fact (1 ≤ p)]
    (hW : W.IsNonnegWeightMatrix) {x₀ : V → ℝ} (hx₀ : IsNonconstantVec x₀) :
    ∃ (x s : ℕ → V → ℝ) (r : ℕ → ℝ), x 0 = x₀ ∧ IsDsiAcceptedSeq W p x s r := by
  classical
  rcases hx₀ with ⟨i₀, j₀, hij₀⟩
  have hx₀' : IsNonconstantVec x₀ := ⟨i₀, j₀, hij₀⟩
  have : Nonempty V := ⟨i₀⟩
  have hsub_ne : ∀ z : V → ℝ, (vecSubdiff (dinkelbachQ W (dsiRatio W z)) z).Nonempty := fun z ↦ by
    have hr : 0 ≤ dsiRatio W z := by
      rw [dsiRatio_def]
      exact div_nonneg (dsiNumerator_nonneg hW z) (weightedMedianDev_nonneg hW z)
    have hu := mem_vecSubdiff_edgeSumAbs_of_forall_mem_setSgn hW
      (fun i j ↦ by rw [add_comm]) fun i j ↦ posSign_mem_setSgn (z i + z j)
    have hy : posSign (netImbalance W z) • deltaDegree W ∈ vecSubdiff (absNetImbalance W) z :=
      (mem_vecSubdiff_absNetImbalance_iff W z _).mpr ⟨_, posSign_mem_setSgn _, rfl⟩
    obtain ⟨α, hα⟩ := weightedMedians_nonempty hW z
    obtain ⟨v, hv, _⟩ : medianSubgradAL W z α i₀ ∈
        (fun v ↦ v i₀) '' vecSubdiff (weightedMedianDev W) z := by
      rw [image_apply_vecSubdiff_weightedMedianDev hW hα i₀]
      exact ⟨le_rfl, medianSubgradAL_le_medianSubgradAR hW hα i₀⟩
    exact ⟨_, mem_vecSubdiff_dinkelbachQ_of_components hr (digraphVol_nonneg hW Finset.univ)
      hu hy hv⟩
  let pickS (z : V → ℝ) : V → ℝ := (hsub_ne z).choose
  let pickX (sv : V → ℝ) : V → ℝ := (exists_isMinOn_dsiSubproblemObj p sv).choose
  let x : ℕ → V → ℝ :=
    Nat.rec x₀ fun _ z ↦ if dsiSubproblemVal p (pickS z) < 0 then pickX (pickS z) else z
  have hx_succ (k : ℕ) :
      x (k + 1) = if dsiSubproblemVal p (pickS (x k)) < 0 then pickX (pickS (x k)) else x k := rfl
  refine ⟨x, fun k ↦ pickS (x k), fun k ↦ dsiRatio W (x k), rfl, hx₀', rfl, fun k ↦
    ⟨(hsub_ne (x k)).choose_spec, ?_⟩⟩
  by_cases hneg : dsiSubproblemVal p (pickS (x k)) < 0
  · refine Or.inl ⟨hneg, ?_, ?_, rfl⟩ <;> rw [hx_succ k] <;> simp only [hneg, ↓reduceIte]
    · exact (exists_isMinOn_dsiSubproblemObj p (pickS (x k))).choose_spec.1
    · exact (exists_isMinOn_dsiSubproblemObj p (pickS (x k))).choose_spec.2
  · have hx_eq : x (k + 1) = x k := by rw [hx_succ k]; simp only [hneg, ↓reduceIte]
    exact Or.inr ⟨not_lt.mp hneg, hx_eq, congrArg (dsiRatio W) hx_eq⟩

end Sequences

section SharpnessWitness

private lemma dinkelbachQ_zero_singleArc2 (y : Fin 2 → ℝ) :
    dinkelbachQ singleArc2 0 y = ‖y‖ := by
  have hvol : digraphVol singleArc2 Finset.univ = 2 := by
    rw [digraphVol_univ_eq_two_mul_sum, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [singleArc2_apply]
  have hsum : edgeSumAbs singleArc2 y = |y 0 + y 1| := by
    rw [edgeSumAbs_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [singleArc2_apply]
  have himb : absNetImbalance singleArc2 y = |y 0 - y 1| := by
    rw [absNetImbalance_def, netImbalance_eq_sum_mul_sub, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp [singleArc2_apply]
  have hnorm : ‖y‖ = max |y 0| |y 1| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
      (max_le (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 0)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 1))
    exact Fin.forall_fin_two.mpr ⟨by simpa only [Real.norm_eq_abs] using le_max_left |y 0| |y 1|,
      by simpa only [Real.norm_eq_abs] using le_max_right |y 0| |y 1|⟩
  have habs : |y 0 + y 1| + |y 0 - y 1| = 2 * max |y 0| |y 1| := by
    rcases le_total |y 0| |y 1| with hm | hm <;>
      rcases abs_cases (y 0) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (y 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (y 0 + y 1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (y 0 - y 1) with ⟨_, _⟩ | ⟨_, _⟩
    all_goals simp only [max_eq_right hm, max_eq_left hm]; linarith
  rw [dinkelbachQ_def, hvol, hsum, himb, hnorm]; linarith

private lemma dsiRatio_singleArc2_eq_zero (y : Fin 2 → ℝ) : dsiRatio singleArc2 y = 0 := by
  have hvol := singleArc2_properties.2.2.digraphVol_univ_pos.ne'
  have hid := norm_sub_dinkelbachQ_mul_digraphVol hvol 0 y
  rw [dinkelbachQ_zero_singleArc2, sub_self, zero_mul] at hid
  rw [dsiRatio_def, show dsiNumerator singleArc2 y = 0 by linarith, zero_div]

private lemma subdiff_singleArc2_one_zero {x : Fin 2 → ℝ} (hx0 : x 0 = 1) (hnorm : ‖x‖ = 1) :
    (![(1 : ℝ), 0] : Fin 2 → ℝ) ∈ vecSubdiff (dinkelbachQ singleArc2 0) x := by
  rw [mem_vecSubdiff_dinkelbachQ_iff_homog]
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [dinkelbachQ_zero_singleArc2, hnorm, dotProduct, Fin.sum_univ_two, hx0]; norm_num
  · rw [dinkelbachQ_zero_singleArc2, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    exact (le_abs_self (y 0)).trans (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y 0)

/-- Sharpness witness when `dsiSubproblemVal 1 s = 0` (`∑ i, |s i| = 1`): on `singleArc2`
(`Fin 2`), `x = ![1, 0]` admits `s = ![1, 0]` in
`vecSubdiff (dinkelbachQ singleArc2 (dsiRatio singleArc2 x)) x` with `∑ i, |s i| = 1` and
`dsiSubproblemVal 1 s = 0`, for which the constant vector `xConst = fun _ ↦ 1 / 2` lies in
`lpUnitSphere 1 (Fin 2)` and globally minimizes `dsiSubproblemObj s` while failing
`IsNonconstantVec xConst`. -/
theorem exists_const_isMinOn_lpUnitSphere_one_singleArc2 :
    ∃ (x s xConst : Fin 2 → ℝ), IsNonconstantVec x ∧
      s ∈ vecSubdiff (dinkelbachQ singleArc2 (dsiRatio singleArc2 x)) x ∧
      (∑ i, |s i|) = 1 ∧ dsiSubproblemVal 1 s = 0 ∧ xConst ∈ lpUnitSphere 1 (Fin 2) ∧
      IsMinOn (dsiSubproblemObj s) (lpUnitSphere 1 (Fin 2)) xConst ∧ ¬ IsNonconstantVec xConst := by
  let x : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let s : Fin 2 → ℝ := ![(1 : ℝ), 0]
  let xConst : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hx : IsNonconstantVec x := ⟨0, 1, by norm_num [x]⟩
  have hnorm_x : ‖x‖ = 1 := le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (Fin.forall_fin_two.mpr ⟨by norm_num [x],
      by norm_num [x]⟩))
    (by simpa only [Real.norm_eq_abs, x, Matrix.cons_val_zero, abs_one] using norm_le_pi_norm x 0)
  have hs : s ∈ vecSubdiff (dinkelbachQ singleArc2 (dsiRatio singleArc2 x)) x := by
    rw [dsiRatio_singleArc2_eq_zero]; exact subdiff_singleArc2_one_zero rfl hnorm_x
  have hsum : (∑ i : Fin 2, |s i|) = 1 := by rw [Fin.sum_univ_two]; norm_num [s]
  have hval0 : dsiSubproblemVal 1 s = 0 := (dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one
    singleArc2_properties.1 singleArc2_properties.2.2 hx hs).mpr hsum
  have hxC_mem : xConst ∈ lpUnitSphere 1 (Fin 2) := by
    rw [mem_lpUnitSphere_one_iff, Fin.sum_univ_two]; norm_num [xConst]
  have hxC_obj : dsiSubproblemObj s xConst = 0 := by
    rw [dsiSubproblemObj_apply, pi_norm_const, Real.norm_eq_abs, dotProduct, Fin.sum_univ_two]
    norm_num [xConst, s]
  refine ⟨x, s, xConst, hx, hs, hsum, hval0, hxC_mem, fun y hy ↦ ?_, not_isNonconstantVec_const _⟩
  change dsiSubproblemObj s xConst ≤ dsiSubproblemObj s y
  rw [hxC_obj, ← hval0]; exact dsiSubproblemVal_le_of_mem_lpUnitSphere hy

/-- Positive and negative witnesses for `IsThreeStepDsiSeq` and `IsDsiAcceptedSeq` on `Fin 2`. -/
theorem dsiSeq_singleArc2_witnesses :
    (∃ x s r, IsThreeStepDsiSeq singleArc2 ⊤ x s r ∧ IsDsiAcceptedSeq singleArc2 ⊤ x s r) ∧
      ¬ IsThreeStepDsiSeq singleArc2 ⊤ (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) ∧
      ¬ IsDsiAcceptedSeq singleArc2 ⊤ (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) := by
  let x₀ : Fin 2 → ℝ := signedInd ({0} : Finset (Fin 2))
  let s₀ : Fin 2 → ℝ := ![(1 : ℝ), 0]
  have hx₀ := isNonconstantVec_signedInd_iff.mpr
    (mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty (0 : Fin 2), by decide⟩)
  have hx₀_mem : x₀ ∈ lpUnitSphere ⊤ (Fin 2) := mem_lpUnitSphere_top_iff.mpr (norm_signedInd _)
  have hs₀ := subdiff_singleArc2_one_zero (x := x₀) (by simp [x₀]) (norm_signedInd _)
  have hsum : (∑ i : Fin 2, |s₀ i|) = 1 := by rw [Fin.sum_univ_two]; norm_num [s₀]
  have hval0 : dsiSubproblemVal ⊤ s₀ = 0 := (dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one
    singleArc2_properties.1 singleArc2_properties.2.2 hx₀
    (by rwa [dsiRatio_singleArc2_eq_zero])).mpr hsum
  have hobj0 : dsiSubproblemObj s₀ x₀ = 0 := by
    rw [dsiSubproblemObj_apply, norm_signedInd, dotProduct, Fin.sum_univ_two]; norm_num [x₀, s₀]
  have hmin0 : IsMinOn (dsiSubproblemObj s₀) (lpUnitSphere ⊤ (Fin 2)) x₀ := fun y hy ↦ by
    change dsiSubproblemObj s₀ x₀ ≤ dsiSubproblemObj s₀ y
    rw [hobj0, ← hval0]; exact dsiSubproblemVal_le_of_mem_lpUnitSphere hy
  exact ⟨⟨fun _ ↦ x₀, fun _ ↦ s₀, fun _ ↦ 0,
    ⟨hx₀, (dsiRatio_singleArc2_eq_zero x₀).symm,
      fun _ ↦ ⟨hs₀, hx₀_mem, hmin0, hx₀, (dsiRatio_singleArc2_eq_zero x₀).symm⟩⟩,
    ⟨hx₀, (dsiRatio_singleArc2_eq_zero x₀).symm,
      fun _ ↦ ⟨hs₀, Or.inr ⟨hval0.ge, rfl, rfl⟩⟩⟩⟩,
    fun hbad ↦ not_isNonconstantVec_const 1 hbad.1,
    fun hbad ↦ not_isNonconstantVec_const 1 hbad.1⟩

end SharpnessWitness
end SubgradientDescentAndMonotonicity

end Papers.arxiv_2506_23131

end
