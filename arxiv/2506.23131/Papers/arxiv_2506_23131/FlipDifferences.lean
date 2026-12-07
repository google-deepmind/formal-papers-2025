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

public import Papers.arxiv_2506_23131.ContinuousFormulation
public import Papers.arxiv_2506_23131.MedianSubdifferential

/-!
# Coordinate-Flip Calculus and Subgradient Identities for Local Convergence

Single-coordinate sign flips `coordSignFlip` (`R_i x`), the `1`-flip local optimality set
`localMinSet` (`C_r`), the Dinkelbach residual equivalence for single-coordinate flips, and exact
coordinate-flip difference and subgradient identities for `edgeSumAbs`, `weightedMedianDev`,
`absNetImbalance`, and `dinkelbachQ` in Sihong Shao, Chuan Yang, and Xinyang Ye, *Conductance
Estimation in Digraphs: Submodular Transformation, Lovász Extension, and Dinkelbach Iteration*
(`arXiv:2506.23131v1`, `article.tex`, Section 3.2, lines 953–1031).

## Main declarations and source correspondence (`article.tex`, Section 3.2)

- **Section 1 (`\label{eq:CT}`, lines 958–965)**: `coordSignFlip`,
  `coordSignFlip_signedInd`, `localMinSet`, `unguardedLocalMinSet`,
  `localMinSet_directedCycle3_sep_unguardedLocalMinSet`.
- **Section 2 (`\label{eq:ass}`, line 984)**: `dsiRatio_coordSignFlip_lt_iff`.
- **Section 3 (`\label{eq:delta_iplus}`, lines 988, 1015)**:
  `edgeSumAbs_sub_edgeSumAbs_coordSignFlip`, `exists_mem_vecSubdiff_edgeSumAbs_two_mul_eq_sub`.
- **Section 4 (`\label{eq:mmm}`, lines 990–1004, 1017–1020)**:
  `weightedMedianDev_of_forall_abs_eq`, `flipDegreeDelta`,
  `weightedMedianDev_sub_weightedMedianDev_coordSignFlip`,
  `weightedMedianDev_sub_weightedMedianDev_coordSignFlip_eq_ite`,
  `weightedMedianDev_sub_coordSignFlip_ne_neg_on_unbalancedCycle3`,
  `weightedMedians_and_coordSignFlip`, `exists_mem_vecSubdiff_weightedMedianDev_two_mul_eq_sub`.
- **Section 5 (`\label{xisileq0}`, lines 1007–1013, 1022–1031)**: `flipImbalanceKappa`,
  `netImbalance_coordSignFlip`, `absNetImbalance_sub_absNetImbalance_coordSignFlip`,
  `exists_mem_vecSubdiff_absNetImbalance_two_mul_eq_sub_of_nonneg_mul`,
  `exists_mem_vecSubdiff_dinkelbachQ_of_nonneg_mul`,
  `exists_mem_vecSubdiff_dinkelbachQ_two_mul_eq_sub_of_nonneg_mul`.

## Formalization Notes

- `article.tex`, Section 3.2, eq. (3.33) (lines 990–994), eq. (3.34)
  (`\label{eq:mmm}`, line 1001), and line 1017 (`arXiv:2506.23131v1`): for `∀ j, |y_j| = ‖y‖_∞`,
  `N(y) = ‖y‖_∞ Vol(V) - |∑_j d_j y_j|` (`weightedMedianDev_of_forall_abs_eq`), hence
  `N(x) - N(R_i x) = |Δ - d_i x_i| - |Δ + d_i x_i|`
  (`weightedMedianDev_sub_weightedMedianDev_coordSignFlip`), opposite in sign to line 990
  (separated on `unbalancedCycle3` at `![1, 1, -1]` in
  `weightedMedianDev_sub_coordSignFlip_ne_neg_on_unbalancedCycle3`), with middle regime
  `|Δ| ≤ d_i ‖x‖_∞` (`weightedMedians_and_coordSignFlip`), homogeneous scaling `Δ / ‖x‖_∞`, and
  subgradient coordinate `-d_i`, `-Δ / ‖x‖_∞`, `+d_i` satisfying `2 x_i v_i = N(x) - N(R_i x)`
  (`exists_mem_vecSubdiff_weightedMedianDev_two_mul_eq_sub`). In addition, realizing
  `2 x_i w_i = J(x) - J(R_i x)` for `w ∈ ∂J(x)` (lines 1007–1011, 1022–1025) requires
  `0 ≤ J_0(x) J_0(R_i x)` (`exists_mem_vecSubdiff_absNetImbalance_two_mul_eq_sub_of_nonneg_mul`;
  see `Papers.arxiv_2506_23131.LocalConvergence` for the resulting 4-vertex counterexample).
-/

public section

open Matrix Optimization
open scoped BigOperators

namespace Papers.arxiv_2506_23131

/-! ### 1. Single-coordinate sign flips and `1`-flip local minima -/

section CoordSignFlip

/-- Single-coordinate sign-flip operator `R_i x`, negating coordinate `i` and leaving all other
coordinates unchanged. -/
noncomputable def coordSignFlip {V : Type*} (i : V) (x : V → ℝ) : V → ℝ := by
  classical exact Function.update x i (-x i)

theorem coordSignFlip_def {V : Type*} [DecidableEq V] (i : V) (x : V → ℝ) :
    coordSignFlip i x = Function.update x i (-x i) := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

theorem coordSignFlip_apply {V : Type*} [DecidableEq V] (i : V) (x : V → ℝ) (j : V) :
    coordSignFlip i x j = if j = i then -x i else x j := by
  rw [coordSignFlip_def, Function.update_apply]

@[simp, grind =] theorem coordSignFlip_apply_self {V : Type*} (i : V) (x : V → ℝ) :
    coordSignFlip i x i = -x i := by classical simp [coordSignFlip_apply]

theorem coordSignFlip_apply_of_ne {V : Type*} {i j : V} (x : V → ℝ) (h : j ≠ i) :
    coordSignFlip i x j = x j := by classical simp [coordSignFlip_apply, h]

@[simp, grind =] theorem coordSignFlip_coordSignFlip {V : Type*} (i : V) (x : V → ℝ) :
    coordSignFlip i (coordSignFlip i x) = x := by
  classical ext j; by_cases h : j = i <;> simp [coordSignFlip_apply, h]

theorem coordSignFlip_neg {V : Type*} (i : V) (x : V → ℝ) :
    coordSignFlip i (-x) = -coordSignFlip i x := by
  classical ext j; by_cases h : j = i <;> simp [coordSignFlip_apply, h]

@[simp, grind =] theorem abs_coordSignFlip_apply {V : Type*} (i : V) (x : V → ℝ) (j : V) :
    |coordSignFlip i x j| = |x j| := by
  classical by_cases h : j = i <;> simp [coordSignFlip_apply, h]

@[simp, grind =] theorem norm_coordSignFlip {V : Type*} [Fintype V] (i : V) (x : V → ℝ) :
    ‖coordSignFlip i x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun j ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (coordSignFlip i x))).mpr fun j ↦ ?_)
  · rw [Real.norm_eq_abs, abs_coordSignFlip_apply]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
  · rw [Real.norm_eq_abs, ← abs_coordSignFlip_apply i x j]
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (coordSignFlip i x) j

/-- Action of `coordSignFlip i` on `signedInd S`: erases `i` if `i ∈ S`, inserts `i` if `i ∉ S`. -/
theorem coordSignFlip_signedInd {V : Type*} [DecidableEq V] (i : V) (S : Finset V) :
    coordSignFlip i (signedInd S) =
      if i ∈ S then signedInd (S.erase i) else signedInd (insert i S) := by
  ext j; by_cases hi : i ∈ S <;> by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [hi, hj, coordSignFlip_apply]
  · subst hj; simp [hi]
  · simp [hi, hj, coordSignFlip_apply]

/-- Domain-guarded discrete `1`-flip local minimum set `C_r`: nonconstant vectors `x` whose
objective ratio `dsiRatio W x` cannot be strictly decreased by any nonconstant single-coordinate
sign flip `coordSignFlip i x`. -/
def localMinSet {V : Type*} [Fintype V] (W : Matrix V V ℝ) : Set (V → ℝ) :=
  {x | IsNonconstantVec x ∧
    ∀ i : V, IsNonconstantVec (coordSignFlip i x) → dsiRatio W x ≤ dsiRatio W (coordSignFlip i x)}

theorem localMinSet_def {V : Type*} [Fintype V] (W : Matrix V V ℝ) :
    localMinSet W = {x | IsNonconstantVec x ∧ ∀ i : V, IsNonconstantVec (coordSignFlip i x) →
      dsiRatio W x ≤ dsiRatio W (coordSignFlip i x)} := by rfl

@[simp, grind =] theorem mem_localMinSet_iff {V : Type*} [Fintype V] {W : Matrix V V ℝ}
    {x : V → ℝ} :
    x ∈ localMinSet W ↔ IsNonconstantVec x ∧ ∀ i : V, IsNonconstantVec (coordSignFlip i x) →
      dsiRatio W x ≤ dsiRatio W (coordSignFlip i x) := by rfl

/-- Unguarded literal `1`-flip comparison set `{x | ∀ i, dsiRatio W x ≤ dsiRatio W (R_i x)}`,
illustrating why constant flips `R_i x` (where `weightedMedianDev W (R_i x) = 0`) must be excluded
from `localMinSet`. -/
def unguardedLocalMinSet {V : Type*} [Fintype V] (W : Matrix V V ℝ) : Set (V → ℝ) :=
  {x | ∀ i : V, dsiRatio W x ≤ dsiRatio W (coordSignFlip i x)}

theorem unguardedLocalMinSet_def {V : Type*} [Fintype V] (W : Matrix V V ℝ) :
    unguardedLocalMinSet W = {x | ∀ i : V, dsiRatio W x ≤ dsiRatio W (coordSignFlip i x)} := by rfl

@[simp, grind =] theorem mem_unguardedLocalMinSet_iff {V : Type*} [Fintype V] {W : Matrix V V ℝ}
    {x : V → ℝ} :
    x ∈ unguardedLocalMinSet W ↔ ∀ i : V, dsiRatio W x ≤ dsiRatio W (coordSignFlip i x) := by rfl

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i :=
  Fin.forall_fin_succ.mpr ⟨h0, Fin.forall_fin_succ.mpr ⟨h1, Fin.forall_fin_one.mpr h2⟩⟩

/-- Concrete separation witness on `directedCycle3` (`Fin 3`) at `x = ![1, -1, -1]`: `x` has
`dsiRatio = 1 / 2` and belongs to `localMinSet directedCycle3`, whereas flipping coordinate `0`
gives constant `![-1, -1, -1]` with totalized ratio `0`, so `x ∉ unguardedLocalMinSet`. -/
theorem localMinSet_directedCycle3_sep_unguardedLocalMinSet :
    IsNonconstantVec (![(1 : ℝ), -1, -1] : Fin 3 → ℝ) ∧
      dsiRatio directedCycle3 ![(1 : ℝ), -1, -1] = 1 / 2 ∧
      dsiRatio directedCycle3 (coordSignFlip 0 ![(1 : ℝ), -1, -1]) = 0 ∧
      (![(1 : ℝ), -1, -1] : Fin 3 → ℝ) ∈ localMinSet directedCycle3 ∧
      (![(1 : ℝ), -1, -1] : Fin 3 → ℝ) ∉ unguardedLocalMinSet directedCycle3 := by
  let x : Fin 3 → ℝ := ![(1 : ℝ), -1, -1]
  have hnc : IsNonconstantVec x := ⟨0, 1, by norm_num [x]⟩
  have hnn : directedCycle3.IsNonnegWeightMatrix := directedCycle3_properties.1
  have hdeg : ∀ j : Fin 3, totalDegree directedCycle3 j = 2 := by
    refine forall_fin_three ?_ ?_ ?_ <;>
      · rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
        norm_num
  have hcond : ∀ a : Fin 3, dirConductance directedCycle3 {a} = 1 / 2 :=
    forall_fin_three
      (by have hc : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
          rw [dirConductance_def, minDirCut_def, outCut_def, inCut_def, digraphVol_def,
            digraphVol_def, hc, Finset.sum_singleton, Finset.sum_pair (by decide),
            Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton,
            Finset.sum_singleton, Finset.sum_pair (by decide), hdeg 0, hdeg 1, hdeg 2]; norm_num)
      (by have hc : ({1} : Finset (Fin 3))ᶜ = {0, 2} := by decide
          rw [dirConductance_def, minDirCut_def, outCut_def, inCut_def, digraphVol_def,
            digraphVol_def, hc, Finset.sum_singleton, Finset.sum_pair (by decide),
            Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton,
            Finset.sum_singleton, Finset.sum_pair (by decide), hdeg 0, hdeg 1, hdeg 2]; norm_num)
      (by have hc : ({2} : Finset (Fin 3))ᶜ = {0, 1} := by decide
          rw [dirConductance_def, minDirCut_def, outCut_def, inCut_def, digraphVol_def,
            digraphVol_def, hc, Finset.sum_singleton, Finset.sum_pair (by decide),
            Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton,
            Finset.sum_singleton, Finset.sum_pair (by decide), hdeg 0, hdeg 1, hdeg 2]; norm_num)
  have hx_eq : x = signedInd ({0} : Finset (Fin 3)) :=
    funext <| forall_fin_three (by simp [x]) (by simp [x]) (by simp [x])
  have hrx : dsiRatio directedCycle3 x = 1 / 2 := by rw [hx_eq, dsiRatio_signedInd hnn, hcond 0]
  have hf0_const : coordSignFlip 0 x = fun _ ↦ -1 :=
    funext <| forall_fin_three (by simp [x]) (by simp [coordSignFlip_apply, x])
      (by simp [coordSignFlip_apply, x])
  have hrf0 : dsiRatio directedCycle3 (coordSignFlip 0 x) = 0 := by rw [hf0_const, dsiRatio_const]
  have hmem : x ∈ localMinSet directedCycle3 := by
    refine mem_localMinSet_iff.mpr ⟨hnc, forall_fin_three ?_ ?_ ?_⟩
    · exact fun hfi ↦ (not_isNonconstantVec_const (-1 : ℝ) (hf0_const ▸ hfi)).elim
    · intro _
      have hf1 : coordSignFlip 1 x = -signedInd ({2} : Finset (Fin 3)) :=
        funext <| forall_fin_three (by simp [coordSignFlip_apply, x]) (by simp [x])
          (by simp [coordSignFlip_apply, x])
      rw [hrx, hf1, dsiRatio_neg, dsiRatio_signedInd hnn, hcond 2]
    · intro _
      have hf2 : coordSignFlip 2 x = -signedInd ({1} : Finset (Fin 3)) :=
        funext <| forall_fin_three (by simp [coordSignFlip_apply, x])
          (by simp [coordSignFlip_apply, x]) (by simp [x])
      rw [hrx, hf2, dsiRatio_neg, dsiRatio_signedInd hnn, hcond 1]
  exact ⟨hnc, hrx, hrf0, hmem, fun hall ↦ by linarith [mem_unguardedLocalMinSet_iff.mp hall 0]⟩

end CoordSignFlip

/-! ### 2. Dinkelbach residual equivalence for single-coordinate flips -/

section ResidualEquivalence
variable {V : Type*} [Fintype V]

/-- Exact Dinkelbach residual characterization of a strictly improving single-coordinate flip:
when both `x` and `coordSignFlip i x` are nonconstant under `IsNonnegWeightMatrix` and
`HasPosTotalDegree`, `dsiRatio W (coordSignFlip i x) < dsiRatio W x` holds if and only if
`dinkelbachQ W (dsiRatio W x) x - dinkelbachQ W (dsiRatio W x) (coordSignFlip i x) < 0`. -/
theorem dsiRatio_coordSignFlip_lt_iff {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : V → ℝ} (hx : IsNonconstantVec x) {i : V}
    (hflip : IsNonconstantVec (coordSignFlip i x)) :
    dsiRatio W (coordSignFlip i x) < dsiRatio W x ↔
      dinkelbachQ W (dsiRatio W x) x - dinkelbachQ W (dsiRatio W x) (coordSignFlip i x) < 0 := by
  have : Nonempty V := ⟨i⟩
  have hvol : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  have hNx : 0 < weightedMedianDev W x := weightedMedianDev_pos_of_isNonconstantVec hW hpos hx
  have hNf : 0 < weightedMedianDev W (coordSignFlip i x) :=
    weightedMedianDev_pos_of_isNonconstantVec hW hpos hflip
  have hQx : dinkelbachQ W (dsiRatio W x) x = ‖coordSignFlip i x‖ := by
    rw [dinkelbachQ_dsiRatio hvol.ne' hNx.ne', norm_coordSignFlip]
  have hres := norm_sub_dinkelbachQ_mul_digraphVol hvol.ne' (dsiRatio W x) (coordSignFlip i x)
  rw [← hQx] at hres
  rw [dsiRatio_def (x := coordSignFlip i x), div_lt_iff₀ hNf]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ by linarith [mul_neg_of_neg_of_pos hlt hvol]⟩
  have hp : (dinkelbachQ W (dsiRatio W x) x - dinkelbachQ W (dsiRatio W x) (coordSignFlip i x)) *
      digraphVol W Finset.univ < 0 := by linarith
  exact ((mul_neg_iff.mp hp).resolve_left fun ⟨_, hvn⟩ ↦ not_lt.mpr hvn.le hvol).1

end ResidualEquivalence

/-! ### 3. `edgeSumAbs` flip difference and subgradient identity -/

section EdgeSumAbsFlip
variable {V : Type*} [Fintype V]

private lemma sq_eq_sq_of_abs_eq {a b : ℝ} (h : |a| = b) : a * a = b * b := by
  simpa [abs_mul_abs_self] using congrArg (fun t ↦ t * t) h

/-- Exact coordinate-flip difference of `edgeSumAbs` on binary-scaled vectors (`∀ j, |x j| = ‖x‖`)
for a loopless matrix (`∀ j, W j j = 0`). -/
theorem edgeSumAbs_sub_edgeSumAbs_coordSignFlip {W : Matrix V V ℝ} (hloop : ∀ j, W j j = 0)
    (i : V) {x : V → ℝ} (hx : ∀ j, |x j| = ‖x‖) :
    edgeSumAbs W x - edgeSumAbs W (coordSignFlip i x) =
      2 * x i * ∑ j, symWeight W i j * (x j / ‖x‖) := by
  classical
  rcases eq_or_lt_of_le (norm_nonneg x) with hc0 | hc_pos
  · have hx0 : x = 0 := norm_eq_zero.mp hc0.symm
    have hf0 : coordSignFlip i (0 : V → ℝ) = 0 := by
      ext j; by_cases h : j = i <;> simp [coordSignFlip_apply, h]
    simp [hx0, hf0]
  · set c := ‖x‖
    have hxi_sq : x i * x i = c * c := sq_eq_sq_of_abs_eq (hx i)
    have hpair : ∀ j : V, |x i + x j| - |-x i + x j| = 2 * x i * (x j / c) := fun j ↦ by
      rcases abs_eq_abs.mp ((hx j).trans (hx i).symm) with hjeq | hjneg
      · rw [hjeq, neg_add_cancel, abs_zero, sub_zero, ← two_mul, abs_mul, abs_of_nonneg zero_le_two,
          hx i, show 2 * x i * (x i / c) = 2 * (x i * x i / c) by ring, hxi_sq,
          mul_div_cancel_right₀ _ hc_pos.ne']
      · rw [hjneg, add_neg_cancel, abs_zero, zero_sub, show -x i + -x i = -(2 * x i) by ring,
          abs_neg, abs_mul, abs_of_nonneg zero_le_two, hx i,
          show 2 * x i * (-x i / c) = -(2 * (x i * x i / c)) by ring, hxi_sq,
          mul_div_cancel_right₀ _ hc_pos.ne']
    let term : V → ℝ := fun j ↦ symWeight W i j * (2 * x i * (x j / c))
    have hcell : ∀ a b : V,
        symWeight W a b * (|x a + x b| - |coordSignFlip i x a + coordSignFlip i x b|) =
          (if a = i then term b else 0) + if b = i then term a else 0 := fun a b ↦ by
      by_cases hai : a = i <;> by_cases hbi : b = i
      · rw [hai, hbi]; simp only [↓reduceIte]; dsimp only [term]
        rw [symWeight_diag_of_diag_zero hloop i]; ring
      · rw [hai]; simp only [hbi, ↓reduceIte, add_zero, coordSignFlip_apply_self,
          coordSignFlip_apply_of_ne x hbi, hpair b, term]
      · rw [hbi]; simp only [hai, ↓reduceIte, zero_add, coordSignFlip_apply_self,
          coordSignFlip_apply_of_ne x hai]
        rw [symWeight_comm W a i, add_comm (x a) (x i), add_comm (x a) (-x i), hpair a]
      · simp [hai, hbi, coordSignFlip_apply_of_ne x hai, coordSignFlip_apply_of_ne x hbi]
    rw [edgeSumAbs_eq_half_sum_symWeight W x,
      edgeSumAbs_eq_half_sum_symWeight W (coordSignFlip i x), ← sub_div]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub, hcell, Finset.sum_add_distrib]
    have hsum1 : (∑ a, ∑ b, if a = i then term b else 0) = ∑ j, term j := by simp
    have hsum2 : (∑ a, ∑ b, if b = i then term a else 0) = ∑ j, term j := by simp
    rw [hsum1, hsum2, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [term]; ring

/-- Exact subgradient realization of the `edgeSumAbs` coordinate-flip difference: for any loopless
nonnegative weight matrix `W` and nonzero binary-scaled vector `x` (`∀ j, |x j| = ‖x‖`), there
exists `u ∈ vecSubdiff (edgeSumAbs W) x` with
`2 * x i * u i = edgeSumAbs W x - edgeSumAbs W (coordSignFlip i x)`. -/
theorem exists_mem_vecSubdiff_edgeSumAbs_two_mul_eq_sub {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) {x : V → ℝ} (hx_pos : 0 < ‖x‖)
    (hx_bin : ∀ j, |x j| = ‖x‖) (i : V) :
    ∃ u ∈ vecSubdiff (edgeSumAbs W) x,
      2 * x i * u i = edgeSumAbs W x - edgeSumAbs W (coordSignFlip i x) := by
  classical
  have hxi_sq : x i * x i = ‖x‖ * ‖x‖ := sq_eq_sq_of_abs_eq (hx_bin i)
  have hmem_sgn : ∀ b : V, x b / ‖x‖ ∈ setSgn (x i + x b) := fun b ↦ by
    refine mem_setSgn_iff.mpr ⟨abs_le.mp ?_, ?_⟩
    · rw [abs_div, hx_bin b, abs_of_pos hx_pos, div_self hx_pos.ne']
    · rcases abs_eq_abs.mp ((hx_bin b).trans (hx_bin i).symm) with hbeq | hbneg
      · rw [hbeq, ← two_mul, abs_mul, abs_of_nonneg zero_le_two, hx_bin i,
          show x i / ‖x‖ * (2 * x i) = 2 * (x i * x i / ‖x‖) by ring, hxi_sq,
          mul_div_cancel_right₀ _ hx_pos.ne']
      · rw [hbneg, add_neg_cancel, mul_zero, abs_zero]
  let η : V → V → ℝ := fun a b ↦ if a = i ∧ b ≠ i then x b / ‖x‖
    else if a ≠ i ∧ b = i then x a / ‖x‖ else posSign (x a + x b)
  have hsym : ∀ a b, η a b = η b a := fun a b ↦ by
    dsimp only [η]; by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb, add_comm]
  have hη : ∀ a b, η a b ∈ setSgn (x a + x b) := fun a b ↦ by
    dsimp only [η]; by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha; subst hb; simp [posSign_mem_setSgn]
    · subst ha; simp [hb, hmem_sgn b]
    · subst hb; simp only [ha, ne_eq, not_false_eq_true, and_self, false_and, ↓reduceIte]
      rw [add_comm]; exact hmem_sgn a
    · simp [ha, hb, posSign_mem_setSgn]
  refine ⟨fun a ↦ ∑ b, symWeight W a b * η a b,
    mem_vecSubdiff_edgeSumAbs_of_forall_mem_setSgn hW hsym hη, ?_⟩
  rw [edgeSumAbs_sub_edgeSumAbs_coordSignFlip hloop i hx_bin]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · rw [hj, symWeight_diag_of_diag_zero hloop i, zero_mul, zero_mul]
  · dsimp only [η]; simp [hj]

end EdgeSumAbsFlip

/-! ### 4. `weightedMedianDev` binary formula, flip difference, medians, and subgradient -/

section WeightedMedianDevFlip
variable {V : Type*} [Fintype V]

/-- Closed-form identity `weightedMedianDev W y = c * digraphVol W Finset.univ - |∑ j, d_j * y_j|`
for any nonnegative weight matrix `W` and binary-scaled vector `y` (`∀ j, |y j| = c`, `0 ≤ c`). -/
theorem weightedMedianDev_of_forall_abs_eq {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {y : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hy : ∀ j, |y j| = c) :
    weightedMedianDev W y = c * digraphVol W Finset.univ - |∑ j, totalDegree W j * y j| := by
  classical
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [show y = 0 by ext j; exact abs_eq_zero.mp (hy j)]
  · let S : Finset V := Finset.univ.filter fun j ↦ 0 < y j
    have hy_eq : y = c • signedInd S := by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, signedInd_apply, S, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rcases eq_or_eq_neg_of_abs_eq (hy j) with hj | hj
      · simp [hj, hc_pos]
      · simp [hj, not_lt.mpr (by linarith : -c ≤ 0)]
    have hsum_eq : (∑ j, totalDegree W j * y j) = c * (digraphVol W S - digraphVol W Sᶜ) := by
      rw [hy_eq, ← Finset.sum_add_sum_compl S, digraphVol_def, digraphVol_def]
      have h1 : (∑ j ∈ S, totalDegree W j * (c • signedInd S) j) =
          c * ∑ j ∈ S, totalDegree W j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦ by simp [hj, mul_comm]
      have h2 : (∑ j ∈ Sᶜ, totalDegree W j * (c • signedInd S) j) =
          -(c * ∑ j ∈ Sᶜ, totalDegree W j) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, signedInd_apply_of_notMem (Finset.mem_compl.mp hj)]
          ring
      rw [h1, h2]; ring
    have hmin_id : ∀ a b : ℝ, 2 * min a b = a + b - |a - b| := fun a b ↦ by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right hab, abs_of_nonneg (by linarith)]; ring
    rw [hy_eq, weightedMedianDev_smul_of_nonneg W hc_pos.le, weightedMedianDev_signedInd hW S,
      hmin_id, digraphVol_add_digraphVol_compl W S, ← hy_eq, hsum_eq, abs_mul, abs_of_pos hc_pos]
    ring

/-- Off-coordinate weighted degree sum `Δ = (∑_j d_j x_j) - d_i x_i`. -/
def flipDegreeDelta (W : Matrix V V ℝ) (i : V) (x : V → ℝ) : ℝ :=
  (∑ j, totalDegree W j * x j) - totalDegree W i * x i

theorem flipDegreeDelta_def (W : Matrix V V ℝ) (i : V) (x : V → ℝ) :
    flipDegreeDelta W i x = (∑ j, totalDegree W j * x j) - totalDegree W i * x i := by rfl

theorem sum_totalDegree_mul_eq_flipDegreeDelta_add (W : Matrix V V ℝ) (i : V) (x : V → ℝ) :
    (∑ j, totalDegree W j * x j) = flipDegreeDelta W i x + totalDegree W i * x i := by
  rw [flipDegreeDelta_def]; ring

theorem sum_totalDegree_mul_coordSignFlip (W : Matrix V V ℝ) (i : V) (x : V → ℝ) :
    (∑ j, totalDegree W j * coordSignFlip i x j) =
      flipDegreeDelta W i x - totalDegree W i * x i := by
  classical
  have hdiff : (∑ j, totalDegree W j * coordSignFlip i x j) - (∑ j, totalDegree W j * x j) =
      -2 * (totalDegree W i * x i) := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j, totalDegree W j * coordSignFlip i x j - totalDegree W j * x j =
        if j = i then -2 * (totalDegree W i * x i) else 0 := fun j ↦ by
      split_ifs with hj
      · subst hj; rw [coordSignFlip_apply_self]; ring
      · rw [coordSignFlip_apply_of_ne x hj]; ring
    simp_rw [hterm]; simp
  linarith [flipDegreeDelta_def W i x]

/-- Exact coordinate-flip difference of `weightedMedianDev` on binary-scaled vectors
(`∀ j, |x j| = ‖x‖`) in terms of `flipDegreeDelta W i x`. -/
theorem weightedMedianDev_sub_weightedMedianDev_coordSignFlip {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (i : V) {x : V → ℝ} (hx : ∀ j, |x j| = ‖x‖) :
    weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x) =
      |flipDegreeDelta W i x - totalDegree W i * x i| -
        |flipDegreeDelta W i x + totalDegree W i * x i| := by
  have hxf : ∀ j, |coordSignFlip i x j| = ‖x‖ := fun j ↦ by rw [abs_coordSignFlip_apply, hx j]
  rw [weightedMedianDev_of_forall_abs_eq hW (norm_nonneg x) hx,
    weightedMedianDev_of_forall_abs_eq hW (norm_nonneg x) hxf,
    sum_totalDegree_mul_eq_flipDegreeDelta_add W i x, sum_totalDegree_mul_coordSignFlip W i x]
  ring

/-- Three-regime piecewise formula for `weightedMedianDev W x - weightedMedianDev W (R_i x)` on
binary-scaled vectors (`∀ j, |x j| = ‖x‖`). -/
theorem weightedMedianDev_sub_weightedMedianDev_coordSignFlip_eq_ite {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (i : V) {x : V → ℝ} (hx : ∀ j, |x j| = ‖x‖) :
    weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x) =
      if totalDegree W i * ‖x‖ < flipDegreeDelta W i x then -2 * totalDegree W i * x i
      else if |flipDegreeDelta W i x| ≤ totalDegree W i * ‖x‖ then
        -2 * (flipDegreeDelta W i x / ‖x‖) * x i
      else 2 * totalDegree W i * x i := by
  rw [weightedMedianDev_sub_weightedMedianDev_coordSignFlip hW i hx]
  set Δ := flipDegreeDelta W i x; set d := totalDegree W i; set c := ‖x‖
  have hdxi : |d * x i| = d * c := by rw [abs_mul, abs_of_nonneg (totalDegree_nonneg hW i), hx i]
  obtain ⟨hdxi_lo, hdxi_hi⟩ := abs_le.mp hdxi.le
  split_ifs with hgt hmid
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · rcases (norm_nonneg x).eq_or_lt with hc0 | hc_pos
    · have hxi0 : x i = 0 := abs_eq_zero.mp ((hx i).trans hc0.symm)
      have hΔ0 : Δ = 0 :=
        abs_eq_zero.mp (le_antisymm (by simpa [c, ← hc0] using hmid) (abs_nonneg Δ))
      simp [hxi0, hΔ0]
    · obtain ⟨hΔ_lo, hΔ_hi⟩ := abs_le.mp hmid
      rcases eq_or_eq_neg_of_abs_eq (hx i) with hxp | hxn
      · rw [hxp, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
          show -2 * (Δ / c) * c = -2 * (Δ / c * c) by ring, div_mul_cancel₀ _ hc_pos.ne']; ring
      · rw [hxn, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          show -2 * (Δ / c) * -c = 2 * (Δ / c * c) by ring, div_mul_cancel₀ _ hc_pos.ne']; ring
  · have hΔ_lt : Δ < -(d * c) :=
      (le_or_gt (-(d * c)) Δ).resolve_left fun hlo ↦ hmid (abs_le.mpr ⟨hlo, not_lt.mp hgt⟩)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Concrete sign-erratum witness on `unbalancedCycle3` (`Fin 3`) at `x = ![1, 1, -1]` and `i = 0`:
both `x` and `coordSignFlip 0 x` are nonconstant unit `ℓ^∞` binary vectors with `Δ = 1`, and
`weightedMedianDev x - weightedMedianDev (coordSignFlip 0 x) = -2 ≠ 2`. -/
theorem weightedMedianDev_sub_coordSignFlip_ne_neg_on_unbalancedCycle3 :
    unbalancedCycle3.IsNonnegWeightMatrix ∧ (∀ j, unbalancedCycle3 j j = 0) ∧
      HasPosTotalDegree unbalancedCycle3 ∧
      IsNonconstantVec (![(1 : ℝ), 1, -1] : Fin 3 → ℝ) ∧
      IsNonconstantVec (coordSignFlip 0 (![(1 : ℝ), 1, -1] : Fin 3 → ℝ)) ∧
      (∀ j : Fin 3, |![(1 : ℝ), 1, -1] j| = ‖(![(1 : ℝ), 1, -1] : Fin 3 → ℝ)‖) ∧
      weightedMedianDev unbalancedCycle3 ![(1 : ℝ), 1, -1] -
          weightedMedianDev unbalancedCycle3 (coordSignFlip 0 ![(1 : ℝ), 1, -1]) = -2 ∧
      weightedMedianDev unbalancedCycle3 ![(1 : ℝ), 1, -1] -
          weightedMedianDev unbalancedCycle3 (coordSignFlip 0 ![(1 : ℝ), 1, -1]) ≠
        -|flipDegreeDelta unbalancedCycle3 0 ![(1 : ℝ), 1, -1] -
            totalDegree unbalancedCycle3 0 * (![(1 : ℝ), 1, -1] 0)| +
          |flipDegreeDelta unbalancedCycle3 0 ![(1 : ℝ), 1, -1] +
            totalDegree unbalancedCycle3 0 * (![(1 : ℝ), 1, -1] 0)| := by
  let x : Fin 3 → ℝ := ![(1 : ℝ), 1, -1]
  have hnn : unbalancedCycle3.IsNonnegWeightMatrix := fun a b ↦ by
    simp only [unbalancedCycle3_apply]; split_ifs <;> norm_num
  have hloop : ∀ j : Fin 3, unbalancedCycle3 j j = 0 :=
    forall_fin_three (by simp) (by simp) (by simp)
  have hdeg : totalDegree unbalancedCycle3 0 = 3 ∧ totalDegree unbalancedCycle3 1 = 3 ∧
      totalDegree unbalancedCycle3 2 = 2 := by
    refine ⟨?_, ?_, ?_⟩ <;>
      · rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
        norm_num
  have hpos : HasPosTotalDegree unbalancedCycle3 := hasPosTotalDegree_iff.mpr <|
    forall_fin_three (by linarith [hdeg.1]) (by linarith [hdeg.2.1]) (by linarith [hdeg.2.2])
  have hx_eq : x = signedInd ({0, 1} : Finset (Fin 3)) :=
    funext <| forall_fin_three (by simp [x]) (by simp [x]) (by simp [x])
  have hx_norm : ‖x‖ = 1 := by rw [hx_eq, norm_signedInd]
  have hx_bin : ∀ j : Fin 3, |x j| = ‖x‖ := forall_fin_three (by rw [hx_norm]; norm_num [x])
    (by rw [hx_norm]; norm_num [x]) (by rw [hx_norm]; norm_num [x])
  have hΔ : flipDegreeDelta unbalancedCycle3 0 x = 1 := by
    rw [flipDegreeDelta_def, Fin.sum_univ_three, hdeg.1, hdeg.2.1, hdeg.2.2]; norm_num [x]
  have hsub : weightedMedianDev unbalancedCycle3 x -
      weightedMedianDev unbalancedCycle3 (coordSignFlip 0 x) = -2 := by
    rw [weightedMedianDev_sub_weightedMedianDev_coordSignFlip hnn 0 hx_bin, hΔ, hdeg.1]
    norm_num [x]
  refine ⟨hnn, hloop, hpos, ⟨0, 2, by norm_num [x]⟩, ⟨0, 1, by norm_num [coordSignFlip_apply, x]⟩,
    hx_bin, hsub, ?_⟩
  rw [hsub, hΔ, hdeg.1]; norm_num [x]

private lemma norm_mem_weightedMedians_iff {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    {y : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hy : ∀ j, |y j| = c) :
    (c ∈ weightedMedians W y ↔ 0 ≤ ∑ j, totalDegree W j * y j) ∧
      (-c ∈ weightedMedians W y ↔ ∑ j, totalDegree W j * y j ≤ 0) := by
  rw [mem_weightedMedians_iff, mem_weightedMedians_iff, weightedMedianDev_of_forall_abs_eq hW hc hy]
  have hpos_sum : (∑ j, totalDegree W j * |y j - c|) =
      c * digraphVol W Finset.univ - ∑ j, totalDegree W j * y j := by
    rw [digraphVol_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_of_nonpos (by linarith [(abs_le.mp (hy j).le).2])]; ring
  have hneg_sum : (∑ j, totalDegree W j * |y j - -c|) =
      c * digraphVol W Finset.univ + ∑ j, totalDegree W j * y j := by
    rw [digraphVol_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith [(abs_le.mp (hy j).le).1])]; ring
  rw [hpos_sum, hneg_sum]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by rw [abs_of_nonneg h]⟩,
    ⟨fun h ↦ by linarith [abs_nonneg (∑ j, totalDegree W j * y j)],
      fun h ↦ by rw [abs_of_nonpos h]; ring⟩⟩
  have habs : |∑ j, totalDegree W j * y j| = ∑ j, totalDegree W j * y j := by linarith
  exact habs ▸ abs_nonneg _

/-- Three-regime weighted-median memberships for `x` and `coordSignFlip i x` on binary-scaled
vectors (`∀ j, |x j| = ‖x‖`): shared median `‖x‖` when `d_i ‖x‖ < Δ`, flipped medians `x i` and
`-x i` when `|Δ| ≤ d_i ‖x‖`, and shared median `-‖x‖` when `Δ < -d_i ‖x‖`. -/
theorem weightedMedians_and_coordSignFlip {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (i : V) {x : V → ℝ} (hx : ∀ j, |x j| = ‖x‖) :
    (totalDegree W i * ‖x‖ < flipDegreeDelta W i x →
        ‖x‖ ∈ weightedMedians W x ∧ ‖x‖ ∈ weightedMedians W (coordSignFlip i x)) ∧
      (|flipDegreeDelta W i x| ≤ totalDegree W i * ‖x‖ →
        x i ∈ weightedMedians W x ∧ -x i ∈ weightedMedians W (coordSignFlip i x)) ∧
      (flipDegreeDelta W i x < -totalDegree W i * ‖x‖ →
        -‖x‖ ∈ weightedMedians W x ∧ -‖x‖ ∈ weightedMedians W (coordSignFlip i x)) := by
  have hxf : ∀ j, |coordSignFlip i x j| = ‖x‖ := fun j ↦ by rw [abs_coordSignFlip_apply, hx j]
  obtain ⟨hxp_pos, hxp_neg⟩ := norm_mem_weightedMedians_iff hW (norm_nonneg x) hx
  obtain ⟨hxf_pos, hxf_neg⟩ := norm_mem_weightedMedians_iff hW (norm_nonneg x) hxf
  rw [sum_totalDegree_mul_eq_flipDegreeDelta_add W i x] at hxp_pos hxp_neg
  rw [sum_totalDegree_mul_coordSignFlip W i x] at hxf_pos hxf_neg
  have hdxi : |totalDegree W i * x i| = totalDegree W i * ‖x‖ := by
    rw [abs_mul, abs_of_nonneg (totalDegree_nonneg hW i), hx i]
  obtain ⟨hdxi_lo, hdxi_hi⟩ := abs_le.mp hdxi.le
  refine ⟨fun hgt ↦ ⟨hxp_pos.mpr (by linarith), hxf_pos.mpr (by linarith)⟩, fun hmid ↦ ?_,
    fun hlt ↦ ⟨hxp_neg.mpr (by linarith), hxf_neg.mpr (by linarith)⟩⟩
  obtain ⟨hΔ_lo, hΔ_hi⟩ := abs_le.mp hmid
  rcases eq_or_eq_neg_of_abs_eq (hx i) with hxi_p | hxi_n
  · rw [hxi_p] at hxp_pos hxf_neg ⊢
    exact ⟨hxp_pos.mpr (by linarith), hxf_neg.mpr (by linarith)⟩
  · rw [hxi_n] at hxp_neg hxf_pos ⊢; rw [neg_neg]
    exact ⟨hxp_neg.mpr (by linarith), hxf_pos.mpr (by linarith)⟩

private lemma mem_vecSubdiff_weightedMedianDev_of_sum_eq_zero {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {x v : V → ℝ} (hsum : ∑ j, v j = 0)
    (habs : ∀ j, |v j| ≤ totalDegree W j) (hx : x ⬝ᵥ v = weightedMedianDev W x) :
    v ∈ vecSubdiff (weightedMedianDev W) x := by
  rw [mem_vecSubdiff_weightedMedianDev_iff_homog]
  refine ⟨hx, fun y ↦ ?_⟩
  obtain ⟨β, hβ⟩ := weightedMedians_nonempty hW y
  have hyv : y ⬝ᵥ v = ∑ j, (y j - β) * v j := by
    simp only [dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_zero,
      sub_zero]
  rw [hyv, ← mem_weightedMedians_iff.mp hβ]
  exact Finset.sum_le_sum fun j _ ↦ by
    calc (y j - β) * v j ≤ |y j - β| * |v j| := mul_le_abs_mul_abs _ _
      _ ≤ |y j - β| * totalDegree W j := mul_le_mul_of_nonneg_left (habs j) (abs_nonneg _)
      _ = totalDegree W j * |y j - β| := mul_comm _ _

private lemma exists_mem_vecSubdiff_weightedMedianDev_of_gt {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {x : V → ℝ} (hx_pos : 0 < ‖x‖) (hx_bin : ∀ j, |x j| = ‖x‖)
    {i : V} (hgt : totalDegree W i * ‖x‖ < flipDegreeDelta W i x) :
    ∃ v ∈ vecSubdiff (weightedMedianDev W) x,
      2 * x i * v i = weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x) := by
  classical
  set c := ‖x‖
  have hα : c ∈ weightedMedians W x := ((weightedMedians_and_coordSignFlip hW i hx_bin).1 hgt).1
  have hAL : medianSubgradAL W x c i = -totalDegree W i := by
    rw [medianSubgradAL_apply]
    by_cases hi : i ∈ medianCoords x c
    · have hxi : x i = c := mem_medianCoords_iff.mp hi
      have hgt_empty : Finset.univ.filter (fun j ↦ c < x j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ not_lt.mpr (abs_le.mp (hx_bin j).le).2
      have hA_nonneg : 0 ≤ medianImbalanceA W x c := by
        rw [medianImbalanceA_def, hgt_empty, Finset.sum_empty, sub_zero]
        exact Finset.sum_nonneg fun j _ ↦ totalDegree_nonneg hW j
      have hBA : c * (medianWeightB W x c - medianImbalanceA W x c) =
          ∑ j, totalDegree W j * x j := by
        rw [medianWeightB_def, medianImbalanceA_def, hgt_empty, Finset.sum_empty, sub_zero,
          mul_sub, Finset.mul_sum, Finset.mul_sum, medianCoords_def, Finset.sum_filter,
          Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases eq_or_eq_neg_of_abs_eq (hx_bin j) with hjp | hjn
        · rw [hjp]; simp only [lt_irrefl, ↓reduceIte, sub_zero, mul_comm]
        · have hc_ne : -c ≠ c := by linarith
          have hc_lt : -c < c := by linarith
          rw [hjn]; simp only [hc_ne, hc_lt, ↓reduceIte]; ring
      have hBA_gt : 2 * totalDegree W i < medianWeightB W x c - medianImbalanceA W x c := by
        rw [sum_totalDegree_mul_eq_flipDegreeDelta_add W i x, hxi] at hBA; nlinarith [hgt, hBA]
      have hcard2 : 2 ≤ (medianCoords x c).card := by
        by_contra hnot2
        have hpos_c : 0 < (medianCoords x c).card := Finset.card_pos.mpr ⟨i, hi⟩
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by omega : (medianCoords x c).card = 1)
        have hmed_eq : medianCoords x c = {i} := (Finset.mem_singleton.mp (ha ▸ hi)) ▸ ha
        have hB_eq : medianWeightB W x c = totalDegree W i := by
          rw [medianWeightB_def, hmed_eq, Finset.sum_singleton]
        linarith [totalDegree_nonneg hW i, hA_nonneg, hBA_gt, hB_eq]
      simp only [hi, hcard2, ↓reduceIte]; exact max_eq_right (by linarith)
    · have hxi_neg : x i = -c :=
        (eq_or_eq_neg_of_abs_eq (hx_bin i)).resolve_left (mt mem_medianCoords_iff.mpr hi)
      simp only [hi, ↓reduceIte, hxi_neg, posSign_of_neg (by linarith : -c - c < 0), mul_neg_one]
  have hmem_img : -totalDegree W i ∈ (fun v ↦ v i) '' vecSubdiff (weightedMedianDev W) x := by
    rw [image_apply_vecSubdiff_weightedMedianDev hW hα i]
    exact ⟨hAL.le, hAL ▸ medianSubgradAL_le_medianSubgradAR hW hα i⟩
  obtain ⟨v, hv, hvi⟩ := hmem_img; dsimp only at hvi
  refine ⟨v, hv, ?_⟩
  rw [weightedMedianDev_sub_weightedMedianDev_coordSignFlip_eq_ite hW i hx_bin,
    ite_eq_left_iff.mpr fun h ↦ (h hgt).elim, hvi]; ring

/-- Exact subgradient realization of the `weightedMedianDev` coordinate-flip difference: for any
nonnegative weight matrix `W` and nonzero binary-scaled vector `x` (`∀ j, |x j| = ‖x‖`), there
exists `v ∈ vecSubdiff (weightedMedianDev W) x` such that
`2 * x i * v i = weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x)`. -/
theorem exists_mem_vecSubdiff_weightedMedianDev_two_mul_eq_sub {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) {x : V → ℝ} (hx_pos : 0 < ‖x‖) (hx_bin : ∀ j, |x j| = ‖x‖)
    (i : V) :
    ∃ v ∈ vecSubdiff (weightedMedianDev W) x,
      2 * x i * v i = weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x) := by
  classical
  set c := ‖x‖; set Δ := flipDegreeDelta W i x
  by_cases hgt : totalDegree W i * c < Δ
  · exact exists_mem_vecSubdiff_weightedMedianDev_of_gt hW hx_pos hx_bin hgt
  · by_cases hmid : |Δ| ≤ totalDegree W i * c
    · let v : V → ℝ := fun j ↦ if j = i then -Δ / c else totalDegree W j * (x j / c)
      have hv_sum0 : ∑ j, v j = 0 := by
        have hΔ_ite : Δ = ∑ j, if j = i then (0 : ℝ) else totalDegree W j * x j := by
          dsimp only [Δ]; rw [flipDegreeDelta_def]
          have hi_s : totalDegree W i * x i =
              ∑ j, if j = i then totalDegree W j * x j else 0 := by simp
          rw [hi_s, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hji : j = i <;> simp [hji]
        have hsum_v : (∑ j, v j) =
            -Δ / c + (∑ j, if j = i then (0 : ℝ) else totalDegree W j * x j) / c := by
          rw [Finset.sum_div]
          have hhi : -Δ / c = ∑ j : V, if j = i then -Δ / c else 0 := by simp
          rw [hhi, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [v]; by_cases hji : j = i <;> simp [hji, mul_div_assoc]
        rw [hsum_v, ← hΔ_ite]; ring
      have hv_abs : ∀ j, |v j| ≤ totalDegree W j := fun j ↦ by
        dsimp only [v]; split_ifs with hji
        · subst hji; rwa [abs_div, abs_neg, abs_of_pos hx_pos, div_le_iff₀ hx_pos]
        · rw [abs_mul, abs_div, hx_bin j, abs_of_pos hx_pos, div_self hx_pos.ne', mul_one,
            abs_of_nonneg (totalDegree_nonneg hW j)]
      have hv_dot : x ⬝ᵥ v = weightedMedianDev W x := by
        have hdot_eq : x ⬝ᵥ v =
            c * digraphVol W Finset.univ - totalDegree W i * c - Δ * (x i / c) := by
          have hsq : ∀ j, x j * (totalDegree W j * (x j / c)) = totalDegree W j * c := fun j ↦ by
            rw [show x j * (totalDegree W j * (x j / c)) = totalDegree W j * (x j * x j / c) by
              ring, sq_eq_sq_of_abs_eq (hx_bin j), mul_div_cancel_right₀ _ hx_pos.ne']
          have hterm : ∀ j, x j * v j = totalDegree W j * c +
              if j = i then -(totalDegree W i * c) - Δ * (x i / c) else 0 := fun j ↦ by
            dsimp only [v]; by_cases hji : j = i
            · subst hji; simp only [↓reduceIte]; field_simp [hx_pos.ne']; ring
            · simp only [hji, ↓reduceIte, add_zero]; exact hsq j
          rw [dotProduct]; simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rw [digraphVol_def, ← Finset.sum_mul]; ring
        obtain ⟨hΔ_lo, hΔ_hi⟩ := abs_le.mp hmid
        rw [hdot_eq, weightedMedianDev_of_forall_abs_eq hW hx_pos.le hx_bin,
          sum_totalDegree_mul_eq_flipDegreeDelta_add W i x]; dsimp only [Δ]
        rcases eq_or_eq_neg_of_abs_eq (hx_bin i) with hxp | hxn
        · rw [hxp, abs_of_nonneg (by linarith), div_self hx_pos.ne']; ring
        · rw [hxn, abs_of_nonpos (by linarith), neg_div, div_self hx_pos.ne']; ring
      refine ⟨v, mem_vecSubdiff_weightedMedianDev_of_sum_eq_zero hW hv_sum0 hv_abs hv_dot, ?_⟩
      have hvi : v i = -Δ / c := by dsimp only [v]; simp
      rw [weightedMedianDev_sub_weightedMedianDev_coordSignFlip_eq_ite hW i hx_bin,
        ite_eq_right_iff.mpr fun h ↦ (hgt h).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hmid).elim, hvi]; ring
    · have hΔ_lt : Δ < -(totalDegree W i * c) :=
        (le_or_gt (-(totalDegree W i * c)) Δ).resolve_left fun hlo ↦
          hmid (abs_le.mpr ⟨hlo, not_lt.mp hgt⟩)
      have hnx_pos : 0 < ‖-x‖ := by rwa [norm_neg]
      have hnx_bin : ∀ j, |(-x) j| = ‖-x‖ := fun j ↦ by
        rw [Pi.neg_apply, abs_neg, norm_neg, hx_bin j]
      have hΔ_neg : flipDegreeDelta W i (-x) = -Δ := by
        dsimp only [Δ]; simp only [flipDegreeDelta_def, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib]; ring
      have hgt_neg : totalDegree W i * ‖-x‖ < flipDegreeDelta W i (-x) := by
        rw [norm_neg, hΔ_neg]; dsimp only [c] at hΔ_lt; linarith
      obtain ⟨v', hv', hv'_eq⟩ :=
        exists_mem_vecSubdiff_weightedMedianDev_of_gt hW hnx_pos hnx_bin hgt_neg
      refine ⟨-v', ?_, ?_⟩
      · rw [mem_vecSubdiff_iff] at hv' ⊢; intro y
        have hy := hv' (-y)
        rw [weightedMedianDev_neg, weightedMedianDev_neg] at hy
        have hdot : (y - x) ⬝ᵥ -v' = (-y - -x) ⬝ᵥ v' := by
          rw [dotProduct_neg, ← neg_dotProduct]; congr 1; ext j; simp; ring
        linarith
      · rw [coordSignFlip_neg, weightedMedianDev_neg, weightedMedianDev_neg] at hv'_eq
        simp only [Pi.neg_apply] at hv'_eq ⊢; linarith

end WeightedMedianDevFlip

/-! ### 5. `absNetImbalance` and `dinkelbachQ` flip differences and subgradients -/

section ImbalanceAndDinkelbachFlip
variable {V : Type*} [Fintype V]

/-- Off-coordinate signed net imbalance `κ = netImbalance W x - d^δ_i x_i`. -/
def flipImbalanceKappa (W : Matrix V V ℝ) (i : V) (x : V → ℝ) : ℝ :=
  netImbalance W x - deltaDegree W i * x i
theorem flipImbalanceKappa_def (W : Matrix V V ℝ) (i : V) (x : V → ℝ) :
    flipImbalanceKappa W i x = netImbalance W x - deltaDegree W i * x i := by rfl

/-- Coordinate-flip formula `netImbalance W (R_i x) = netImbalance W x - 2 d^δ_i x_i`. -/
theorem netImbalance_coordSignFlip (W : Matrix V V ℝ) (i : V) (x : V → ℝ) :
    netImbalance W (coordSignFlip i x) = netImbalance W x - 2 * deltaDegree W i * x i := by
  classical
  have hdiff : netImbalance W (coordSignFlip i x) - netImbalance W x =
      -2 * deltaDegree W i * x i := by
    rw [netImbalance_def, netImbalance_def, ← Finset.sum_sub_distrib]
    have hterm : ∀ j, deltaDegree W j * coordSignFlip i x j - deltaDegree W j * x j =
        if j = i then -2 * deltaDegree W i * x i else 0 := fun j ↦ by
      split_ifs with hj
      · subst hj; rw [coordSignFlip_apply_self]; ring
      · rw [coordSignFlip_apply_of_ne x hj]; ring
    simp_rw [hterm]; simp
  linarith

theorem netImbalance_coordSignFlip_eq_sub_flipImbalanceKappa (W : Matrix V V ℝ) (i : V)
    (x : V → ℝ) :
    netImbalance W (coordSignFlip i x) = flipImbalanceKappa W i x - deltaDegree W i * x i := by
  rw [netImbalance_coordSignFlip, flipImbalanceKappa_def]; ring

/-- Exact coordinate-flip difference of `absNetImbalance` in terms of `flipImbalanceKappa W i x`. -/
theorem absNetImbalance_sub_absNetImbalance_coordSignFlip (W : Matrix V V ℝ) (i : V) (x : V → ℝ) :
    absNetImbalance W x - absNetImbalance W (coordSignFlip i x) =
      |flipImbalanceKappa W i x + deltaDegree W i * x i| -
        |flipImbalanceKappa W i x - deltaDegree W i * x i| := by
  rw [absNetImbalance_def, absNetImbalance_def,
    netImbalance_coordSignFlip_eq_sub_flipImbalanceKappa,
    show netImbalance W x = flipImbalanceKappa W i x + deltaDegree W i * x i by
      rw [flipImbalanceKappa_def]; ring]

/-- Orientation-consistent subgradient realization of `absNetImbalance` flip difference. -/
theorem exists_mem_vecSubdiff_absNetImbalance_two_mul_eq_sub_of_nonneg_mul (W : Matrix V V ℝ)
    (i : V) {x : V → ℝ} (hmul : 0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)) :
    ∃ w ∈ vecSubdiff (absNetImbalance W) x,
      2 * x i * w i = absNetImbalance W x - absNetImbalance W (coordSignFlip i x) := by
  rcases lt_trichotomy 0 (netImbalance W x) with hpos | hzero | hneg
  · refine ⟨(1 : ℝ) • deltaDegree W,
      (mem_vecSubdiff_absNetImbalance_iff W x _).mpr ⟨1, by rw [setSgn_of_pos hpos]; rfl, rfl⟩, ?_⟩
    rw [absNetImbalance_def, absNetImbalance_def, abs_of_pos hpos, abs_of_nonneg (by nlinarith),
      netImbalance_coordSignFlip, Pi.smul_apply, smul_eq_mul]; ring
  · have hJ0 : netImbalance W x = 0 := hzero.symm
    let c : ℝ := -posSign (x i * deltaDegree W i)
    have hc_mem : c ∈ setSgn (netImbalance W x) := by
      rw [hJ0, setSgn_zero]; exact abs_le.mp (by simp [c])
    refine ⟨c • deltaDegree W,
      (mem_vecSubdiff_absNetImbalance_iff W x _).mpr ⟨c, hc_mem, rfl⟩, ?_⟩
    rw [absNetImbalance_def, absNetImbalance_def, netImbalance_coordSignFlip, hJ0, abs_zero,
      zero_sub, zero_sub, Pi.smul_apply, smul_eq_mul, abs_neg,
      show 2 * deltaDegree W i * x i = 2 * (x i * deltaDegree W i) by ring,
      abs_mul, abs_of_nonneg zero_le_two]; dsimp only [c]
    calc 2 * x i * (-posSign (x i * deltaDegree W i) * deltaDegree W i)
        = -2 * (posSign (x i * deltaDegree W i) * (x i * deltaDegree W i)) := by ring
      _ = -(2 * |x i * deltaDegree W i|) := by rw [posSign_mul_self]; ring
  · refine ⟨(-1 : ℝ) • deltaDegree W,
      (mem_vecSubdiff_absNetImbalance_iff W x _).mpr
        ⟨-1, by rw [setSgn_of_neg hneg]; rfl, rfl⟩, ?_⟩
    rw [absNetImbalance_def, absNetImbalance_def, abs_of_neg hneg, abs_of_nonpos (by nlinarith),
      netImbalance_coordSignFlip, Pi.smul_apply, smul_eq_mul]; ring

/-- Combined subgradient realization of `dinkelbachQ W r` along a flip for any `0 ≤ r`. -/
theorem exists_mem_vecSubdiff_dinkelbachQ_of_nonneg_mul {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0)
    (hvol : 0 < digraphVol W Finset.univ) {r : ℝ} (hr : 0 ≤ r) {x : V → ℝ} (hx_pos : 0 < ‖x‖)
    (hx_bin : ∀ j, |x j| = ‖x‖) {i : V}
    (hmul : 0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)) :
    ∃ s ∈ vecSubdiff (dinkelbachQ W r) x,
      2 * x i * s i = dinkelbachQ W r x - dinkelbachQ W r (coordSignFlip i x) := by
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_vecSubdiff_edgeSumAbs_two_mul_eq_sub hW hloop hx_pos hx_bin i
  obtain ⟨w, hw, hw_eq⟩ :=
    exists_mem_vecSubdiff_absNetImbalance_two_mul_eq_sub_of_nonneg_mul W i hmul
  obtain ⟨v, hv, hv_eq⟩ := exists_mem_vecSubdiff_weightedMedianDev_two_mul_eq_sub hW hx_pos hx_bin i
  refine ⟨fun k ↦ (u k + w k + 2 * r * v k) / digraphVol W Finset.univ,
    mem_vecSubdiff_dinkelbachQ_of_components hr hvol.le hu hw hv, ?_⟩
  calc 2 * x i * ((u i + w i + 2 * r * v i) / digraphVol W Finset.univ)
      = ((2 * x i * u i) + (2 * x i * w i) + 2 * r * (2 * x i * v i)) /
          digraphVol W Finset.univ := by ring
    _ = dinkelbachQ W r x - dinkelbachQ W r (coordSignFlip i x) := by
          rw [hu_eq, hw_eq, hv_eq, dinkelbachQ_def, dinkelbachQ_def]; field_simp [hvol.ne']; ring

/-- Combined subgradient realization of `dinkelbachQ W (dsiRatio W x)` along a flip. -/
theorem exists_mem_vecSubdiff_dinkelbachQ_two_mul_eq_sub_of_nonneg_mul {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) (hpos : HasPosTotalDegree W)
    {x : V → ℝ} (hx_nc : IsNonconstantVec x) (hx_bin : ∀ j, |x j| = ‖x‖) {i : V}
    (hmul : 0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)) :
    ∃ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x,
      2 * x i * s i =
        dinkelbachQ W (dsiRatio W x) x - dinkelbachQ W (dsiRatio W x) (coordSignFlip i x) := by
  have : Nonempty V := ⟨i⟩
  have hr : 0 ≤ dsiRatio W x :=
    dsiRatio_def W x ▸ div_nonneg (dsiNumerator_nonneg hW x) (weightedMedianDev_nonneg hW x)
  exact exists_mem_vecSubdiff_dinkelbachQ_of_nonneg_mul hW hloop hpos.digraphVol_univ_pos hr
    hx_nc.norm_pos hx_bin hmul

end ImbalanceAndDinkelbachFlip
end Papers.arxiv_2506_23131
end
