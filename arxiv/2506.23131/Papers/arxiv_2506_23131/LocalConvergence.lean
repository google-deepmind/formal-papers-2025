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

public import Papers.arxiv_2506_23131.FlipDifferences
public import Papers.arxiv_2506_23131.SubgradientSelection

/-!
# Local Convergence, Orientation-Flip Counterexample, and Finite-Step Termination of DSI

Binary DSI stationarity (`IsDsiStationary`), a strongly connected 4-vertex counterexample to
unconditional `1`-flip `localMinSet` optimality when a single-coordinate flip reverses the sign of
net degree imbalance `J_0`, three sharp repaired `1`-flip local-optimality theorems, and finite-step
termination of the `p = ⊤` boundary-detected DSI iteration in Sihong Shao, Chuan Yang, and Xinyang
Ye, *Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
Dinkelbach Iteration* (`arXiv:2506.23131v1`, `article.tex`,
Section 3.2, lines 953–1033), developed in `namespace Papers.arxiv_2506_23131` over
`Papers.arxiv_2506_23131.FlipDifferences` and `Papers.arxiv_2506_23131.SubgradientSelection`.

## Main declarations

- **Binary DSI stationarity**: `IsDsiStationary`, `isDsiStationary_def`, `isDsiStationary_iff`,
  `isDsiStationary_iff_dsiBoundarySet_eq_empty`,
  `isDsiStationary_iff_forall_dsiSubproblemVal_eq_zero`,
  `mul_apply_eq_norm_mul_abs_of_sum_abs_eq_one`, `IsDsiStationary.mul_apply_eq_norm_mul_abs`,
  `IsDsiStationary.mul_apply_nonneg`.
- **Strongly connected `Fin 4` orientation-flip counterexample**: `erratum5Digraph`, `erratum5Vec`,
  `erratum5Digraph_properties`, `isDsiStationary_erratum5Vec`,
  `dsiRatio_coordSignFlip_zero_erratum5Vec_lt`, `erratum5Digraph_counterexample`.
- **Repaired `1`-flip local optimality (Theorem 3.5)**:
  `dsiRatio_le_coordSignFlip_of_isDsiStationary_of_nonneg_mul`,
  `mem_localMinSet_of_isDsiStationary_of_forall_nonneg_mul`,
  `mem_localMinSet_of_isDsiStationary_of_isWeightBalanced`,
  `mem_localMinSet_of_isDsiStationary_of_isSymm`, `posSupport`, `flipSet`, `signedInd_flipSet`,
  `active_orientation_local_min_of_isDsiStationary`.
- **Finite-step termination of `p = ⊤` boundary-detected DSI**:
  `exists_le_two_pow_card_not_dsiRatio_lt_of_binary`, `IsTopBoundaryDsiSeq`,
  `exists_isTopBoundaryDsiSeq`, `IsTopBoundaryDsiSeq.exists_isDsiAcceptedSeq`,
  `exists_halt_or_stationary_le_two_pow_card_of_top_dsi`,
  `exists_stationary_le_two_pow_card_of_top_dsi`, `localConvergence_witnesses`.

## Source correspondence

- `article.tex`, Section 3.2:
  - Finite-iteration discrete convergence (line 957): Section 4 below.
  - Theorem 3.5 (`\label{them:local convergence}`, lines 967–1033): Sections 1–3 below.

## Formalization Notes

- `article.tex`, Section 3.2, Theorem 3.5
  (`\label{them:local convergence}`, lines 967–1033, `arXiv:2506.23131v1`): states every stationary
  limit `x^*` of the DSI algorithm belongs to `C_r` (`localMinSet W`). In lines 1007–1011 and
  1022–1025, choosing `l_i ∈ (∂J(x))_i` with `2 x_i l_i = J(x) - J(R_i x)` requires
  `0 ≤ J_0(x) J_0(R_i x)`: when `J_0(x)` and `J_0(R_i x)` have opposite strict signs
  (`|κ| < |d^δ_i| ‖x‖_∞`), `(∂J(x))_i` is the singleton `{sign(J_0(x)) d^δ_i}` whereas
  `J(x) - J(R_i x) = 2 sgn(d^δ_i x_i) κ` requires `l_i = sgn(d^δ_i) κ / ‖x‖_∞` with
  `|l_i| = |κ| / ‖x‖_∞ < |d^δ_i|`. On the strongly connected loopless nonnegative 4-vertex digraph
  `erratum5Digraph` at `erratum5Vec = ![1, 1, 1, -1]`, `IsDsiStationary erratum5Digraph erratum5Vec`
  and `dsiBoundarySet erratum5Digraph erratum5Vec 1 = ∅` hold (so Algorithm 3.1 halts immediately at
  `erratum5Vec` with `dsiRatio = 5 / 14`), yet flipping coordinate `0` reverses `J_0` from `8` to
  `-22` and strictly lowers `dsiRatio` to `9 / 31 < 5 / 14`, refuting
  `erratum5Vec ∈ localMinSet erratum5Digraph` (`erratum5Digraph_counterexample`).
  Three sharp local-optimality conclusions hold for every `IsDsiStationary W x`:
  1. `dsiRatio W x ≤ dsiRatio W (coordSignFlip i x)` for every nonconstant flip satisfying
     `0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)`
     (`dsiRatio_le_coordSignFlip_of_isDsiStationary_of_nonneg_mul`);
  2. unconditional `x ∈ localMinSet W` on weight-balanced and symmetric digraphs
     (`mem_localMinSet_of_isDsiStationary_of_isWeightBalanced`,
     `mem_localMinSet_of_isDsiStationary_of_isSymm`); and
  3. unconditional discrete `1`-flip optimality of the active single-directed conductance
     (`outConductance` when `outCut ≤ inCut`, `inConductance` when `inCut ≤ outCut`) on arbitrary
     loopless nonnegative digraphs (`active_orientation_local_min_of_isDsiStationary`).
-/

public section

open Matrix Optimization
open scoped BigOperators ENNReal

namespace Papers.arxiv_2506_23131

/-! ### 1. Binary DSI stationarity (`IsDsiStationary`) -/

section Stationarity
variable {V : Type*} [Fintype V]

/-- Binary stationarity condition for the relaxed DSI iteration on `W`: `x` is nonconstant, has
constant coordinate magnitude `|x j| = ‖x‖` (`x / ‖x‖ ∈ {-1, 1}^V`), and every subgradient
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` has unit `ℓ^1` norm `∑ j, |s j| = 1`. -/
def IsDsiStationary (W : Matrix V V ℝ) (x : V → ℝ) : Prop :=
  IsNonconstantVec x ∧ (∀ j, |x j| = ‖x‖) ∧
    ∀ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, (∑ j, |s j|) = 1

theorem isDsiStationary_def (W : Matrix V V ℝ) (x : V → ℝ) :
    IsDsiStationary W x =
      (IsNonconstantVec x ∧ (∀ j, |x j| = ‖x‖) ∧
        ∀ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, (∑ j, |s j|) = 1) := by rfl

@[grind =] theorem isDsiStationary_iff {W : Matrix V V ℝ} {x : V → ℝ} :
    IsDsiStationary W x ↔
      IsNonconstantVec x ∧ (∀ j, |x j| = ‖x‖) ∧
        ∀ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, (∑ j, |s j|) = 1 := by rfl

/-- Boundary-set characterization of `IsDsiStationary`: for a nonconstant binary-scaled vector `x`
and weighted median `α ∈ weightedMedians W x`, `IsDsiStationary W x` holds if and only if
`dsiBoundarySet W x α = ∅`. -/
theorem isDsiStationary_iff_dsiBoundarySet_eq_empty {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : V → ℝ}
    (hx : IsNonconstantVec x) (hbin : ∀ j, |x j| = ‖x‖) {α : ℝ}
    (hα : α ∈ weightedMedians W x) :
    IsDsiStationary W x ↔ dsiBoundarySet W x α = ∅ := by
  rw [isDsiStationary_iff, dsiBoundarySet_eq_empty_iff_forall_sum_abs_eq_one hW hpos hx hα]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hbin, h⟩⟩

/-- Relaxed-subproblem characterization of `IsDsiStationary` (`1 ≤ p`): for a nonconstant
binary-scaled vector `x`, `IsDsiStationary W x` holds if and only if every subgradient
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` has optimal subproblem value
`dsiSubproblemVal p s = 0`. -/
theorem isDsiStationary_iff_forall_dsiSubproblemVal_eq_zero {W : Matrix V V ℝ}
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {x : V → ℝ} (hx : IsNonconstantVec x) (hbin : ∀ j, |x j| = ‖x‖) :
    IsDsiStationary W x ↔
      ∀ s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x, dsiSubproblemVal p s = 0 := by
  rw [isDsiStationary_iff]
  refine ⟨fun h s hs ↦
    (dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one hW hpos hx hs).mpr (h.2.2 s hs),
    fun h ↦ ⟨hx, hbin, fun s hs ↦
      (dsiSubproblemVal_eq_zero_iff_sum_abs_eq_one hW hpos hx hs).mp (h s hs)⟩⟩

/-- Coordinate sign alignment for unit-`ℓ^1` subgradients: if `x` is nonconstant and
`s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x` satisfies `∑ j, |s j| = 1`, then
`x i * s i = ‖x‖ * |s i|` for every coordinate `i : V`. -/
theorem mul_apply_eq_norm_mul_abs_of_sum_abs_eq_one {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x s : V → ℝ}
    (hx : IsNonconstantVec x) (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x)
    (hsum : (∑ j, |s j|) = 1) (i : V) :
    x i * s i = ‖x‖ * |s i| := by
  have hnx : 0 < ‖x‖ := hx.norm_pos
  have hsgn : x i / ‖x‖ ∈ setSgn (s i) :=
    (sum_abs_eq_one_iff_forall_div_norm_mem_setSgn hW hpos hx hs).mp hsum i
  have hdiv := mul_eq_abs_of_mem_setSgn hsgn
  calc x i * s i = ‖x‖ * ((x i / ‖x‖) * s i) := by field_simp [hnx.ne']
    _ = ‖x‖ * |s i| := by rw [hdiv]

namespace IsDsiStationary

/-- At a binary stationary vector `x`, every subgradient `s ∈ vecSubdiff (dinkelbachQ W r) x`
(`r = dsiRatio W x`) satisfies `x i * s i = ‖x‖ * |s i|` at every vertex `i`. -/
theorem mul_apply_eq_norm_mul_abs {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x s : V → ℝ} (hstat : IsDsiStationary W x)
    (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) (i : V) :
    x i * s i = ‖x‖ * |s i| := by
  obtain ⟨hx, _, hsum⟩ := isDsiStationary_iff.mp hstat
  exact mul_apply_eq_norm_mul_abs_of_sum_abs_eq_one hW hpos hx hs (hsum s hs) i

/-- At a binary stationary vector `x`, every subgradient `s ∈ vecSubdiff (dinkelbachQ W r) x`
(`r = dsiRatio W x`) satisfies `0 ≤ x i * s i` at every vertex `i`. -/
theorem mul_apply_nonneg {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x s : V → ℝ} (hstat : IsDsiStationary W x)
    (hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x) (i : V) :
    0 ≤ x i * s i := by
  rw [hstat.mul_apply_eq_norm_mul_abs hW hpos hs i]
  exact mul_nonneg (norm_nonneg x) (abs_nonneg (s i))

end IsDsiStationary

end Stationarity

/-! ### 2. Strongly connected `Fin 4` counterexample to unconditional `localMinSet` optimality -/

section Counterexample

private lemma forall_fin_four {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i :=
  Fin.forall_fin_succ.mpr
    ⟨h0, Fin.forall_fin_succ.mpr ⟨h1, Fin.forall_fin_succ.mpr ⟨h2, Fin.forall_fin_one.mpr h3⟩⟩⟩

/-- Strongly connected loopless nonnegative 4-vertex digraph separating `IsDsiStationary` from
`localMinSet` when a single-coordinate flip reverses the sign of `netImbalance`. -/
def erratum5Digraph : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 16, 0, 0], ![0, 0, 32, 0], ![0, 32, 0, 9], ![1, 0, 4, 0]]

/-- Stationary binary vector `![1, 1, 1, -1]` on `Fin 4` admitting a strictly improving coordinate
`0` sign flip on `erratum5Digraph`. -/
def erratum5Vec : Fin 4 → ℝ := ![1, 1, 1, -1]

theorem erratum5Digraph_def :
    erratum5Digraph =
      Matrix.of ![![0, 16, 0, 0], ![0, 0, 32, 0], ![0, 32, 0, 9], ![1, 0, 4, 0]] := by rfl

@[simp, grind =] theorem erratum5Digraph_apply (i j : Fin 4) :
    erratum5Digraph i j =
      (![![0, 16, 0, 0], ![0, 0, 32, 0], ![0, 32, 0, 9], ![1, 0, 4, 0]] :
        Fin 4 → Fin 4 → ℝ) i j := by rfl

theorem erratum5Vec_def : erratum5Vec = ![(1 : ℝ), 1, 1, -1] := by rfl

@[simp, grind =] theorem erratum5Vec_apply (i : Fin 4) :
    erratum5Vec i = (![(1 : ℝ), 1, 1, -1] : Fin 4 → ℝ) i := by rfl

private lemma erratum5Digraph_degrees :
    (totalDegree erratum5Digraph 0 = 17 ∧ totalDegree erratum5Digraph 1 = 80 ∧
        totalDegree erratum5Digraph 2 = 77 ∧ totalDegree erratum5Digraph 3 = 14) ∧
      (deltaDegree erratum5Digraph 0 = 15 ∧ deltaDegree erratum5Digraph 1 = -16 ∧
        deltaDegree erratum5Digraph 2 = 5 ∧ deltaDegree erratum5Digraph 3 = -4) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (first
      | rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_four, Fin.sum_univ_four]
      | rw [deltaDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_four, Fin.sum_univ_four]
     norm_num)

/-- Structural properties of `erratum5Digraph`: nonnegative weights, loopless diagonal, positive
total degrees (`digraphVol univ = 188`), positive directed Hamiltonian cycle `0 → 1 → 2 → 3 → 0`,
and strong connectivity (`erratum5Digraph.IsStronglyConnected`). -/
theorem erratum5Digraph_properties :
    erratum5Digraph.IsNonnegWeightMatrix ∧ (∀ i, erratum5Digraph i i = 0) ∧
      HasPosTotalDegree erratum5Digraph ∧ digraphVol erratum5Digraph Finset.univ = 188 ∧
      (0 < erratum5Digraph 0 1 ∧ 0 < erratum5Digraph 1 2 ∧
        0 < erratum5Digraph 2 3 ∧ 0 < erratum5Digraph 3 0) ∧
      erratum5Digraph.IsStronglyConnected := by
  obtain ⟨⟨ht0, ht1, ht2, ht3⟩, _⟩ := erratum5Digraph_degrees
  have hnn : erratum5Digraph.IsNonnegWeightMatrix := forall_fin_four
    (forall_fin_four (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (forall_fin_four (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (forall_fin_four (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (forall_fin_four (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hloop : ∀ i : Fin 4, erratum5Digraph i i = 0 :=
    forall_fin_four (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : HasPosTotalDegree erratum5Digraph :=
    forall_fin_four (by linarith) (by linarith) (by linarith) (by linarith)
  have hvol : digraphVol erratum5Digraph Finset.univ = 188 := by
    rw [digraphVol_def, Fin.sum_univ_four, ht0, ht1, ht2, ht3]; norm_num
  have hsc : erratum5Digraph.IsStronglyConnected := by
    rw [isStronglyConnected_iff]
    have h01 : erratum5Digraph.supportDigraph.Adj 0 1 := by simp
    have h12 : erratum5Digraph.supportDigraph.Adj 1 2 := by simp
    have h23 : erratum5Digraph.supportDigraph.Adj 2 3 := by simp
    have h30 : erratum5Digraph.supportDigraph.Adj 3 0 := by simp
    have h_to0 : ∀ i : Fin 4, Relation.ReflTransGen erratum5Digraph.supportDigraph.Adj i 0 :=
      forall_fin_four .refl (((Relation.ReflTransGen.single h12).tail h23).tail h30)
        ((Relation.ReflTransGen.single h23).tail h30) (.single h30)
    have h_from0 : ∀ j : Fin 4, Relation.ReflTransGen erratum5Digraph.supportDigraph.Adj 0 j :=
      forall_fin_four .refl (.single h01) ((Relation.ReflTransGen.single h01).tail h12)
        (((Relation.ReflTransGen.single h01).tail h12).tail h23)
    exact fun i j ↦ (h_to0 i).trans (h_from0 j)
  exact ⟨hnn, hloop, hpos, hvol, by norm_num, hsc⟩

private lemma erratum5Vec_eq_signedInd :
    erratum5Vec = signedInd ({0, 1, 2} : Finset (Fin 4)) :=
  funext <| forall_fin_four (by simp) (by simp) (by simp) (by simp)

private lemma coordSignFlip_zero_erratum5Vec_eq_signedInd :
    coordSignFlip 0 erratum5Vec = signedInd ({1, 2} : Finset (Fin 4)) :=
  funext <| forall_fin_four (by simp) (by simp [coordSignFlip_apply])
    (by simp [coordSignFlip_apply]) (by simp [coordSignFlip_apply])

/-- Binary stationarity and empty boundary set of `erratum5Vec = ![1, 1, 1, -1]` on
`erratum5Digraph` (`dsiRatio = 5 / 14`, `1 ∈ weightedMedians`). -/
theorem isDsiStationary_erratum5Vec :
    erratum5Vec ∈ lpUnitSphere ⊤ (Fin 4) ∧ IsNonconstantVec erratum5Vec ∧
      (∀ j, |erratum5Vec j| = 1) ∧ (1 : ℝ) ∈ weightedMedians erratum5Digraph erratum5Vec ∧
      dsiRatio erratum5Digraph erratum5Vec = 5 / 14 ∧
      dsiBoundarySet erratum5Digraph erratum5Vec 1 = ∅ ∧
      IsDsiStationary erratum5Digraph erratum5Vec := by
  obtain ⟨⟨ht0, ht1, ht2, ht3⟩, ⟨hd0, hd1, hd2, hd3⟩⟩ := erratum5Digraph_degrees
  obtain ⟨hnn, _, hpos, _, _, _⟩ := erratum5Digraph_properties
  have hnorm : ‖erratum5Vec‖ = 1 := by rw [erratum5Vec_eq_signedInd, norm_signedInd]
  have hsp : erratum5Vec ∈ lpUnitSphere ⊤ (Fin 4) := mem_lpUnitSphere_top_iff.mpr hnorm
  have hnc : IsNonconstantVec erratum5Vec := ⟨0, 3, by norm_num⟩
  have habs1 : ∀ j, |erratum5Vec j| = 1 :=
    forall_fin_four (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbin : ∀ j, |erratum5Vec j| = ‖erratum5Vec‖ := fun j ↦ (habs1 j).trans hnorm.symm
  have hmed_set : medianCoords erratum5Vec 1 = {0, 1, 2} :=
    Finset.ext <| forall_fin_four (by simp) (by simp) (by simp) (by simp; norm_num)
  have hA : medianImbalanceA erratum5Digraph erratum5Vec 1 = 14 := by
    rw [medianImbalanceA_def, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four,
      Fin.sum_univ_four, ht0, ht1, ht2, ht3]; norm_num
  have hB : medianWeightB erratum5Digraph erratum5Vec 1 = 174 := by
    rw [medianWeightB_def, hmed_set, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      ht0, ht1, ht2]; norm_num
  have h1_med : (1 : ℝ) ∈ weightedMedians erratum5Digraph erratum5Vec := by
    rw [mem_weightedMedians_iff_abs_le hnn, hA, hB]; norm_num
  have hc_compl : ({0, 1, 2} : Finset (Fin 4))ᶜ = {3} := by decide
  have hout012 : outCut erratum5Digraph {0, 1, 2} = 9 := by
    rw [outCut_def, hc_compl, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num
  have hin012 : inCut erratum5Digraph {0, 1, 2} = 5 := by
    rw [inCut_def, hc_compl, Finset.sum_singleton, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)]; norm_num
  have hvol012 : digraphVol erratum5Digraph {0, 1, 2} = 174 := by
    rw [digraphVol_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide), ht0, ht1, ht2]
    norm_num
  have hvol3 : digraphVol erratum5Digraph {3} = 14 := by rw [digraphVol_singleton, ht3]
  have hratio : dsiRatio erratum5Digraph erratum5Vec = 5 / 14 := by
    rw [erratum5Vec_eq_signedInd, dsiRatio_signedInd hnn, dirConductance_def, minDirCut_def,
      hc_compl, hout012, hin012, hvol012, hvol3]; norm_num
  have hnet : netImbalance erratum5Digraph erratum5Vec = 8 := by
    rw [erratum5Vec_eq_signedInd, netImbalance_signedInd, hout012, hin012]; norm_num
  have hJ : absNetImbalance erratum5Digraph erratum5Vec = 8 := by
    rw [absNetImbalance_def, hnet]; norm_num
  have himbL : ∀ i : Fin 4,
      imbalanceSubgradL erratum5Digraph erratum5Vec i = deltaDegree erratum5Digraph i := fun i ↦ by
    rw [imbalanceSubgradL_apply, hnet, posSign_of_pos (by norm_num : (0 : ℝ) < 8), mul_one]
  have hp : edgeSubgradP erratum5Digraph erratum5Vec 0 = 16 ∧
      edgeSubgradP erratum5Digraph erratum5Vec 1 = 80 ∧
      edgeSubgradP erratum5Digraph erratum5Vec 2 = 64 ∧
      edgeSubgradP erratum5Digraph erratum5Vec 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [edgeSubgradP_eq_sum_ne_zero, Fin.sum_univ_four];
       norm_num [symWeight_apply, posSign_of_pos zero_lt_two])
  have hq : edgeSubgradQ erratum5Digraph erratum5Vec 0 = 1 ∧
      edgeSubgradQ erratum5Digraph erratum5Vec 1 = 0 ∧
      edgeSubgradQ erratum5Digraph erratum5Vec 2 = 13 ∧
      edgeSubgradQ erratum5Digraph erratum5Vec 3 = 14 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [edgeSubgradQ_eq_sum_ite, Fin.sum_univ_four]; norm_num [symWeight_apply])
  have hmaxP : (0 : Fin 4) ∈ maxPosCoords erratum5Vec ∧ (1 : Fin 4) ∈ maxPosCoords erratum5Vec ∧
      (2 : Fin 4) ∈ maxPosCoords erratum5Vec ∧ (3 : Fin 4) ∉ maxPosCoords erratum5Vec := by
    simp only [mem_maxPosCoords_iff, hnorm]; norm_num
  have hmaxN3 : (3 : Fin 4) ∈ maxNegCoords erratum5Vec := by
    rw [mem_maxNegCoords_iff, hnorm]; norm_num
  have hcard2 : 2 ≤ (medianCoords erratum5Vec 1).card := by rw [hmed_set]; decide
  have ha : dsiBoundaryA erratum5Digraph erratum5Vec 1 0 = -17 ∧
      dsiBoundaryA erratum5Digraph erratum5Vec 1 1 = -80 ∧
      dsiBoundaryA erratum5Digraph erratum5Vec 1 2 = -77 ∧
      dsiBoundaryA erratum5Digraph erratum5Vec 1 3 = -14 := by
    have ha_pos : ∀ i : Fin 4, i ∈ medianCoords erratum5Vec 1 → i ∈ maxPosCoords erratum5Vec →
        dsiBoundaryA erratum5Digraph erratum5Vec 1 i = -totalDegree erratum5Digraph i := by
      intro i him himax
      rw [dsiBoundaryA_apply, dsiBoundaryAOf_eq_medianSubgradAL_of_mem_maxPosCoords _ _ _ himax,
        medianSubgradAL_apply]
      simp only [him, hcard2, ↓reduceIte, hA, hB]
      have hdi : totalDegree erratum5Digraph i ≤ 80 := by
        fin_cases i <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ht0, ht1, ht2, ht3, le_refl] <;>
          norm_num
      exact max_eq_right (by linarith)
    have h3n : (3 : Fin 4) ∉ medianCoords erratum5Vec 1 := by rw [hmed_set]; decide
    refine ⟨by rw [ha_pos 0 (by rw [hmed_set]; simp) hmaxP.1, ht0],
      by rw [ha_pos 1 (by rw [hmed_set]; simp) hmaxP.2.1, ht1],
      by rw [ha_pos 2 (by rw [hmed_set]; simp) hmaxP.2.2.1, ht2], ?_⟩
    rw [dsiBoundaryA_apply, dsiBoundaryAOf_of_notMem_medianCoords _ _ h3n, ht3,
      show erratum5Vec 3 - 1 = -2 by norm_num, posSign_of_neg (by norm_num : (-2 : ℝ) < 0)]
    norm_num
  have hchi : dsiBoundaryChi erratum5Digraph erratum5Vec 1 0 = -1 ∧
      dsiBoundaryChi erratum5Digraph erratum5Vec 1 1 = -1 ∧
      dsiBoundaryChi erratum5Digraph erratum5Vec 1 2 = -1 ∧
      dsiBoundaryChi erratum5Digraph erratum5Vec 1 3 = 1 :=
    ⟨by rw [dsiBoundaryChi_apply, dsiBoundaryChiOf_apply]; simp [hmaxP.1],
      by rw [dsiBoundaryChi_apply, dsiBoundaryChiOf_apply]; simp [hmaxP.2.1],
      by rw [dsiBoundaryChi_apply, dsiBoundaryChiOf_apply]; simp [hmaxP.2.2.1],
      by rw [dsiBoundaryChi_apply, dsiBoundaryChiOf_apply]; simp [hmaxP.2.2.2, hmaxN3]⟩
  have hb : dsiBoundaryB erratum5Digraph erratum5Vec 1 0 = 125 / 7 ∧
      dsiBoundaryB erratum5Digraph erratum5Vec 1 1 = 48 / 7 ∧
      dsiBoundaryB erratum5Digraph erratum5Vec 1 2 = 1 ∧
      dsiBoundaryB erratum5Digraph erratum5Vec 1 3 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (rw [dsiBoundaryB_apply, dsiBoundaryBOf_apply, ← dsiBoundaryChi_apply, ← dsiBoundaryA_apply]
       simp only [hJ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, ↓reduceIte, himbL, hratio,
         hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hd0, hd1, hd2, hd3, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2,
         hchi.1, hchi.2.1, hchi.2.2.1, hchi.2.2.2, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2]
       norm_num)
  have hempty : dsiBoundarySet erratum5Digraph erratum5Vec 1 = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr <| forall_fin_four
      (by simp [mem_dsiBoundarySet_iff, hb.1, hchi.1]; norm_num)
      (by simp [mem_dsiBoundarySet_iff, hb.2.1, hchi.2.1]; norm_num)
      (by simp [mem_dsiBoundarySet_iff, hb.2.2.1, hchi.2.2.1])
      (by simp [mem_dsiBoundarySet_iff, hb.2.2.2, hchi.2.2.2])
  exact ⟨hsp, hnc, habs1, h1_med, hratio, hempty,
    (isDsiStationary_iff_dsiBoundarySet_eq_empty hnn hpos hnc hbin h1_med).mpr hempty⟩

/-- Flipping coordinate `0` of `erratum5Vec` reverses `netImbalance` (`8` to `-22`) and strictly
decreases `dsiRatio` from `5 / 14` to `9 / 31`. -/
theorem dsiRatio_coordSignFlip_zero_erratum5Vec_lt :
    IsNonconstantVec (coordSignFlip 0 erratum5Vec) ∧
      netImbalance erratum5Digraph erratum5Vec *
          netImbalance erratum5Digraph (coordSignFlip 0 erratum5Vec) = -176 ∧
      dsiRatio erratum5Digraph (coordSignFlip 0 erratum5Vec) = 9 / 31 ∧
      dsiRatio erratum5Digraph (coordSignFlip 0 erratum5Vec) <
        dsiRatio erratum5Digraph erratum5Vec := by
  obtain ⟨⟨ht0, ht1, ht2, ht3⟩, ⟨hd0, hd1, hd2, hd3⟩⟩ := erratum5Digraph_degrees
  have hnn := erratum5Digraph_properties.1
  have hratio_orig := isDsiStationary_erratum5Vec.2.2.2.2.1
  have hf_nc : IsNonconstantVec (coordSignFlip 0 erratum5Vec) :=
    ⟨0, 1, by simp [coordSignFlip_apply]; norm_num⟩
  have hnet_orig : netImbalance erratum5Digraph erratum5Vec = 8 := by
    rw [netImbalance_def, Fin.sum_univ_four, hd0, hd1, hd2, hd3]; norm_num
  have hnet_flip : netImbalance erratum5Digraph (coordSignFlip 0 erratum5Vec) = -22 := by
    rw [netImbalance_coordSignFlip, hnet_orig, hd0]; norm_num
  have hc12 : ({1, 2} : Finset (Fin 4))ᶜ = {0, 3} := by decide
  have hout12 : outCut erratum5Digraph {1, 2} = 9 := by
    rw [outCut_def, hc12, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]; norm_num
  have hin12 : inCut erratum5Digraph {1, 2} = 20 := by
    rw [inCut_def, hc12, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      Finset.sum_pair (by decide)]; norm_num
  have hvol12 : digraphVol erratum5Digraph {1, 2} = 157 := by
    rw [digraphVol_def, Finset.sum_pair (by decide), ht1, ht2]; norm_num
  have hvol03 : digraphVol erratum5Digraph {0, 3} = 31 := by
    rw [digraphVol_def, Finset.sum_pair (by decide), ht0, ht3]; norm_num
  have hratio_flip : dsiRatio erratum5Digraph (coordSignFlip 0 erratum5Vec) = 9 / 31 := by
    rw [coordSignFlip_zero_erratum5Vec_eq_signedInd, dsiRatio_signedInd hnn, dirConductance_def,
      minDirCut_def, hc12, hout12, hin12, hvol12, hvol03]; norm_num
  exact ⟨hf_nc, by rw [hnet_orig, hnet_flip]; norm_num, hratio_flip,
    by rw [hratio_flip, hratio_orig]; norm_num⟩

/-- Complete `Fin 4` counterexample refuting unconditional `localMinSet` membership of stationary
DSI outputs: `erratum5Digraph` is loopless, nonnegative, positive-degree, and strongly connected;
`erratum5Vec` is a binary stationary iterate (`IsDsiStationary`, `dsiBoundarySet = ∅`) at which an
accepted DSI sequence (`IsDsiAcceptedSeq`) halts immediately for every `1 ≤ p`, yet
`erratum5Vec ∉ localMinSet erratum5Digraph` and
`erratum5Vec ∉ unguardedLocalMinSet erratum5Digraph`. -/
theorem erratum5Digraph_counterexample :
    erratum5Digraph.IsNonnegWeightMatrix ∧ (∀ i, erratum5Digraph i i = 0) ∧
      HasPosTotalDegree erratum5Digraph ∧ erratum5Digraph.IsStronglyConnected ∧
      IsDsiStationary erratum5Digraph erratum5Vec ∧
      dsiBoundarySet erratum5Digraph erratum5Vec 1 = ∅ ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], ∃ s₀,
        IsDsiAcceptedSeq erratum5Digraph p (fun _ ↦ erratum5Vec) (fun _ ↦ s₀) (fun _ ↦ 5 / 14)) ∧
      dsiRatio erratum5Digraph (coordSignFlip 0 erratum5Vec) <
        dsiRatio erratum5Digraph erratum5Vec ∧
      erratum5Vec ∉ localMinSet erratum5Digraph ∧
      erratum5Vec ∉ unguardedLocalMinSet erratum5Digraph := by
  obtain ⟨hnn, hloop, hpos, _, _, hsc⟩ := erratum5Digraph_properties
  obtain ⟨_, hnc, _, h1_med, hratio, hempty, hstat⟩ := isDsiStationary_erratum5Vec
  obtain ⟨hf_nc, _, _, hlt⟩ := dsiRatio_coordSignFlip_zero_erratum5Vec_lt
  refine ⟨hnn, hloop, hpos, hsc, hstat, hempty, fun p _ ↦ ?_, hlt,
    fun hmem ↦ not_lt_of_ge ((mem_localMinSet_iff.mp hmem).2 0 hf_nc) hlt,
    fun hmem ↦ not_lt_of_ge (mem_unguardedLocalMinSet_iff.mp hmem 0) hlt⟩
  let σ₀ : Fin (Fintype.card (Fin 4)) ≃ Fin 4 := finCongr (Fintype.card_fin 4)
  let s₀ : Fin 4 → ℝ := selectSubgradient erratum5Digraph erratum5Vec 1 σ₀ 0
  have hs₀ : s₀ ∈ vecSubdiff (dinkelbachQ erratum5Digraph (5 / 14)) erratum5Vec := by
    rw [← hratio]; exact selectSubgradient_mem_vecSubdiff hnn hpos h1_med σ₀ 0
  have hval0 : dsiSubproblemVal p s₀ = 0 :=
    (dsiBoundarySet_eq_empty_iff_forall_dsiSubproblemVal_eq_zero p hnn hpos hnc h1_med).mp hempty s₀
      (hratio ▸ hs₀)
  exact ⟨s₀, isDsiAcceptedSeq_iff.mpr
    ⟨hnc, hratio.symm, fun _ ↦ ⟨hs₀, Or.inr ⟨hval0.ge, rfl, rfl⟩⟩⟩⟩

end Counterexample

/-! ### 3. Sharp repaired `1`-flip local optimality theorems -/

section RepairedLocalOptimality
variable {V : Type*} [Fintype V]

/-- Orientation-consistent `1`-flip optimality: for any loopless nonnegative weight matrix `W` with
positive total degrees, any binary stationary vector `x` (`IsDsiStationary W x`), and any vertex
`i` whose flip `coordSignFlip i x` is nonconstant and preserves weak sign consistency of net degree
imbalance (`0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)`),
`dsiRatio W x ≤ dsiRatio W (coordSignFlip i x)`. -/
theorem dsiRatio_le_coordSignFlip_of_isDsiStationary_of_nonneg_mul {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) (hpos : HasPosTotalDegree W)
    {x : V → ℝ} (hstat : IsDsiStationary W x) {i : V}
    (hflip : IsNonconstantVec (coordSignFlip i x))
    (hmul : 0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)) :
    dsiRatio W x ≤ dsiRatio W (coordSignFlip i x) := by
  obtain ⟨hx_nc, hx_bin, _⟩ := isDsiStationary_iff.mp hstat
  obtain ⟨s, hs, hs_eq⟩ := exists_mem_vecSubdiff_dinkelbachQ_two_mul_eq_sub_of_nonneg_mul
    hW hloop hpos hx_nc hx_bin hmul
  have hnn : 0 ≤ x i * s i := hstat.mul_apply_nonneg hW hpos hs i
  by_contra hlt
  have hQ_neg := (dsiRatio_coordSignFlip_lt_iff hW hpos hx_nc hflip).mp (not_le.mp hlt)
  linarith

/-- Whenever every nonconstant single-coordinate flip of a stationary vector `x` satisfies
`0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)`, `x` belongs to `localMinSet W`. -/
theorem mem_localMinSet_of_isDsiStationary_of_forall_nonneg_mul {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) (hpos : HasPosTotalDegree W)
    {x : V → ℝ} (hstat : IsDsiStationary W x)
    (hmul : ∀ i : V, IsNonconstantVec (coordSignFlip i x) →
      0 ≤ netImbalance W x * netImbalance W (coordSignFlip i x)) :
    x ∈ localMinSet W :=
  mem_localMinSet_iff.mpr ⟨(isDsiStationary_iff.mp hstat).1, fun i hfi ↦
    dsiRatio_le_coordSignFlip_of_isDsiStationary_of_nonneg_mul hW hloop hpos hstat hfi (hmul i hfi)⟩

/-- Unconditional `localMinSet` membership on weight-balanced digraphs (`W.IsWeightBalanced`):
every binary stationary vector `x` belongs to `localMinSet W`. -/
theorem mem_localMinSet_of_isDsiStationary_of_isWeightBalanced {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) (hpos : HasPosTotalDegree W)
    (hbal : W.IsWeightBalanced) {x : V → ℝ} (hstat : IsDsiStationary W x) :
    x ∈ localMinSet W := by
  refine mem_localMinSet_of_isDsiStationary_of_forall_nonneg_mul hW hloop hpos hstat fun i _ ↦ ?_
  have hd0 : ∀ v, deltaDegree W v = 0 := (deltaDegree_eq_zero_iff_isWeightBalanced W).mpr hbal
  have hnet0 : netImbalance W x = 0 := by
    rw [netImbalance_def]; simp only [hd0, zero_mul, Finset.sum_const_zero]
  rw [hnet0, zero_mul]

/-- Unconditional `localMinSet` membership on symmetric / undirected weight matrices (`W.IsSymm`):
every binary stationary vector `x` belongs to `localMinSet W`. -/
theorem mem_localMinSet_of_isDsiStationary_of_isSymm {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) (hpos : HasPosTotalDegree W)
    (hSymm : W.IsSymm) {x : V → ℝ} (hstat : IsDsiStationary W x) :
    x ∈ localMinSet W :=
  mem_localMinSet_of_isDsiStationary_of_isWeightBalanced hW hloop hpos hSymm.isWeightBalanced hstat

/-- Positive-coordinate vertex subset `{j ∈ Finset.univ | 0 < x j}` associated to `x : V → ℝ`. -/
noncomputable def posSupport (x : V → ℝ) : Finset V :=
  Finset.univ.filter fun j ↦ 0 < x j

theorem posSupport_def (x : V → ℝ) : posSupport x = Finset.univ.filter fun j ↦ 0 < x j := by rfl

@[simp, grind =] theorem mem_posSupport_iff {x : V → ℝ} {j : V} : j ∈ posSupport x ↔ 0 < x j := by
  simp only [posSupport_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Single-vertex bipartition toggle `flipSet S i`, erasing `i` when `i ∈ S` and inserting `i` when
`i ∉ S`. -/
noncomputable def flipSet {V : Type*} (S : Finset V) (i : V) : Finset V := by
  classical exact if i ∈ S then S.erase i else insert i S

theorem flipSet_def {V : Type*} [DecidableEq V] (S : Finset V) (i : V) :
    flipSet S i = if i ∈ S then S.erase i else insert i S := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

/-- The signed indicator of `flipSet S i` equals `coordSignFlip i (signedInd S)`. -/
@[simp, grind =] theorem signedInd_flipSet {V : Type*} (S : Finset V) (i : V) :
    signedInd (flipSet S i) = coordSignFlip i (signedInd S) := by
  classical rw [flipSet_def, coordSignFlip_signedInd]; split_ifs <;> rfl

private lemma eq_norm_smul_signedInd_posSupport {x : V → ℝ} (hx_pos : 0 < ‖x‖)
    (hx_bin : ∀ j, |x j| = ‖x‖) : x = ‖x‖ • signedInd (posSupport x) := by
  classical
  ext j
  simp only [Pi.smul_apply, smul_eq_mul, signedInd_apply, mem_posSupport_iff]
  rcases eq_or_eq_neg_of_abs_eq (hx_bin j) with hjp | hjn
  · simp [hjp, hx_pos]
  · simp [hjn, not_lt.mpr (by linarith : -‖x‖ ≤ 0)]

private lemma stationary_flip_signed_imbalance_nonneg {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) (hpos : HasPosTotalDegree W)
    {x : V → ℝ} (hstat : IsDsiStationary W x) {ε : ℝ} (hε : ε ∈ setSgn (netImbalance W x))
    (i : V) :
    0 ≤ (edgeSumAbs W x + ε * netImbalance W x) -
          (edgeSumAbs W (coordSignFlip i x) + ε * netImbalance W (coordSignFlip i x)) +
        2 * dsiRatio W x * (weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x)) := by
  obtain ⟨hx_nc, hx_bin, _⟩ := isDsiStationary_iff.mp hstat
  have ⟨i₀, _, _⟩ := hx_nc
  have : Nonempty V := ⟨i₀⟩
  have hc_pos : 0 < ‖x‖ := hx_nc.norm_pos
  have hvol_pos : 0 < digraphVol W Finset.univ := hpos.digraphVol_univ_pos
  have hr_nn : 0 ≤ dsiRatio W x := by
    rw [dsiRatio_def]; exact div_nonneg (dsiNumerator_nonneg hW x) (weightedMedianDev_nonneg hW x)
  have hw : ε • deltaDegree W ∈ vecSubdiff (absNetImbalance W) x :=
    (mem_vecSubdiff_absNetImbalance_iff W x _).mpr ⟨ε, hε, rfl⟩
  obtain ⟨u, hu, hu_eq⟩ := exists_mem_vecSubdiff_edgeSumAbs_two_mul_eq_sub hW hloop hc_pos hx_bin i
  obtain ⟨v, hv, hv_eq⟩ :=
    exists_mem_vecSubdiff_weightedMedianDev_two_mul_eq_sub hW hc_pos hx_bin i
  let s : V → ℝ :=
    fun k ↦ (u k + (ε • deltaDegree W) k + 2 * dsiRatio W x * v k) / digraphVol W Finset.univ
  have hs : s ∈ vecSubdiff (dinkelbachQ W (dsiRatio W x)) x :=
    mem_vecSubdiff_dinkelbachQ_of_components hr_nn hvol_pos.le hu hw hv
  have h2xs_nn : 0 ≤ 2 * (x i * s i) * digraphVol W Finset.univ :=
    mul_nonneg (mul_nonneg zero_le_two (hstat.mul_apply_nonneg hW hpos hs i)) hvol_pos.le
  have hnum_eq : 2 * (x i * s i) * digraphVol W Finset.univ =
      (edgeSumAbs W x + ε * netImbalance W x) -
        (edgeSumAbs W (coordSignFlip i x) + ε * netImbalance W (coordSignFlip i x)) +
      2 * dsiRatio W x * (weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x)) := by
    calc 2 * (x i * s i) * digraphVol W Finset.univ
        = 2 * x i * (s i * digraphVol W Finset.univ) := by ring
      _ = 2 * x i * (u i + ε * deltaDegree W i + 2 * dsiRatio W x * v i) := by
          dsimp only [s]; rw [div_mul_cancel₀ _ hvol_pos.ne', Pi.smul_apply, smul_eq_mul]
      _ = (2 * x i * u i) + ε * (2 * deltaDegree W i * x i) +
          2 * dsiRatio W x * (2 * x i * v i) := by ring
      _ = (edgeSumAbs W x + ε * netImbalance W x) -
            (edgeSumAbs W (coordSignFlip i x) + ε * netImbalance W (coordSignFlip i x)) +
          2 * dsiRatio W x *
            (weightedMedianDev W x - weightedMedianDev W (coordSignFlip i x)) := by
          rw [hu_eq, hv_eq, netImbalance_coordSignFlip]; ring
  linarith

/-- Unconditional active-orientation discrete `1`-flip optimality on arbitrary loopless nonnegative
digraphs: for any binary stationary vector `x` (`IsDsiStationary W x`), `S := posSupport x` belongs
to `properBipartitions V` with `x = ‖x‖ • signedInd S` and `dsiRatio W x = dirConductance W S`;
moreover, if `outCut W S ≤ inCut W S`, then `dirConductance W S = outConductance W S` and
`outConductance W S ≤ outConductance W (flipSet S i)` for every `i` with
`flipSet S i ∈ properBipartitions V`, while if `inCut W S ≤ outCut W S`, then
`dirConductance W S = inConductance W S` and
`inConductance W S ≤ inConductance W (flipSet S i)` for every `i` with
`flipSet S i ∈ properBipartitions V`. -/
theorem active_orientation_local_min_of_isDsiStationary {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hloop : ∀ j, W j j = 0) (hpos : HasPosTotalDegree W)
    {x : V → ℝ} (hstat : IsDsiStationary W x) :
    let S := posSupport x
    S ∈ properBipartitions V ∧ x = ‖x‖ • signedInd S ∧ dsiRatio W x = dirConductance W S ∧
      (outCut W S ≤ inCut W S →
        dirConductance W S = outConductance W S ∧
          ∀ i : V, flipSet S i ∈ properBipartitions V →
            outConductance W S ≤ outConductance W (flipSet S i)) ∧
      (inCut W S ≤ outCut W S →
        dirConductance W S = inConductance W S ∧
          ∀ i : V, flipSet S i ∈ properBipartitions V →
            inConductance W S ≤ inConductance W (flipSet S i)) := by
  classical
  obtain ⟨hx_nc, hx_bin, _⟩ := isDsiStationary_iff.mp hstat
  have ⟨i₀, j₀, hij₀⟩ := hx_nc
  have : Nontrivial V := ⟨⟨i₀, j₀, fun h ↦ hij₀ (congrArg x h)⟩⟩
  set c := ‖x‖
  have hc_pos : 0 < c := hx_nc.norm_pos
  set S := posSupport x
  have hx_eq : x = c • signedInd S := eq_norm_smul_signedInd_posSupport hc_pos hx_bin
  have hS_prop : S ∈ properBipartitions V :=
    isNonconstantVec_signedInd_iff.mp ((isNonconstantVec_smul_iff hc_pos.ne').mp (hx_eq ▸ hx_nc))
  have hr_eq : dsiRatio W x = dirConductance W S := by
    rw [hx_eq, dsiRatio_smul W hc_pos.ne', dsiRatio_signedInd hW S]
  have hminVol_pos : ∀ {T : Finset V}, T ∈ properBipartitions V →
      0 < min (digraphVol W T) (digraphVol W Tᶜ) := fun hT ↦
    let ⟨hT_ne, hT_ne_univ⟩ := mem_properBipartitions_iff.mp hT
    (hasPosTotalDegree_iff_forall_min_digraphVol_pos W).mp hpos _ hT_ne hT_ne_univ
  have hxf_eq : ∀ i : V, coordSignFlip i x = c • signedInd (flipSet S i) := fun i ↦ by
    ext j; rw [hx_eq]
    by_cases hji : j = i
    · subst hji; simp [signedInd_flipSet]
    · simp [coordSignFlip_apply_of_ne _ hji, signedInd_flipSet]
  have hN_eq : ∀ U : Finset V, weightedMedianDev W (c • signedInd U) =
      2 * c * min (digraphVol W U) (digraphVol W Uᶜ) := fun U ↦ by
    rw [weightedMedianDev_smul_of_nonneg W hc_pos.le, weightedMedianDev_signedInd hW U]; ring
  have hNS : weightedMedianDev W x = 2 * c * min (digraphVol W S) (digraphVol W Sᶜ) := by
    rw [hx_eq, hN_eq S]
  have hmS_pos := hminVol_pos hS_prop
  have hcut_le : ∀ (ε : ℝ) (cutFn condFn : Finset V → ℝ),
      ε ∈ setSgn (netImbalance W x) →
      (∀ U, edgeSumAbs W (signedInd U) + ε * netImbalance W (signedInd U) =
        digraphVol W Finset.univ - 4 * cutFn U) →
      (∀ U, condFn U = cutFn U / min (digraphVol W U) (digraphVol W Uᶜ)) →
      dirConductance W S = condFn S →
      ∀ i, flipSet S i ∈ properBipartitions V → condFn S ≤ condFn (flipSet S i) := by
    intro ε cutFn condFn hε hcut hcond hdir i hT_prop
    set T := flipSet S i
    have hstep_nn := stationary_flip_signed_imbalance_nonneg hW hloop hpos hstat hε i
    have hIS : edgeSumAbs W x + ε * netImbalance W x =
        c * (digraphVol W Finset.univ - 4 * cutFn S) := by
      rw [hx_eq, edgeSumAbs_smul_of_nonneg W hc_pos.le, netImbalance_smul, ← hcut S]; ring
    have hIT : edgeSumAbs W (coordSignFlip i x) + ε * netImbalance W (coordSignFlip i x) =
        c * (digraphVol W Finset.univ - 4 * cutFn T) := by
      rw [hxf_eq i, edgeSumAbs_smul_of_nonneg W hc_pos.le, netImbalance_smul, ← hcut T]; ring
    have hNT : weightedMedianDev W (coordSignFlip i x) =
        2 * c * min (digraphVol W T) (digraphVol W Tᶜ) := by rw [hxf_eq i, hN_eq T]
    have hmT_pos := hminVol_pos hT_prop
    have hr_mul_S : dsiRatio W x * min (digraphVol W S) (digraphVol W Sᶜ) = cutFn S := by
      rw [hr_eq, hdir, hcond S, div_mul_cancel₀ _ hmS_pos.ne']
    rw [hIS, hIT, hNS, hNT] at hstep_nn
    have hid : c * (digraphVol W Finset.univ - 4 * cutFn S) -
          c * (digraphVol W Finset.univ - 4 * cutFn T) +
        2 * dsiRatio W x * (2 * c * min (digraphVol W S) (digraphVol W Sᶜ) -
          2 * c * min (digraphVol W T) (digraphVol W Tᶜ)) =
        4 * c * (cutFn T - dsiRatio W x * min (digraphVol W T) (digraphVol W Tᶜ)) +
          4 * c * (dsiRatio W x * min (digraphVol W S) (digraphVol W Sᶜ) - cutFn S) := by ring
    rw [hid, hr_mul_S, sub_self, mul_zero, add_zero] at hstep_nn
    have hdiff_nn := nonneg_of_mul_nonneg_right hstep_nn (by positivity : 0 < 4 * c)
    rw [← hdir, ← hr_eq, hcond T, le_div_iff₀ hmT_pos]; linarith
  refine ⟨hS_prop, hx_eq, hr_eq, fun hout_le ↦ ?_, fun hin_le ↦ ?_⟩
  · have hdir_out : dirConductance W S = outConductance W S := by
      rw [dirConductance_def, minDirCut_def, min_eq_left hout_le, outConductance_def]
    have hnet_x : netImbalance W x ≤ 0 := by
      rw [hx_eq, netImbalance_smul, netImbalance_signedInd]
      exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (by linarith)
    have hm1_sgn : (-1 : ℝ) ∈ setSgn (netImbalance W x) := by
      rcases hnet_x.lt_or_eq with hlt | heq
      · rw [setSgn_of_neg hlt]; rfl
      · rw [heq, setSgn_zero]; norm_num
    exact ⟨hdir_out, hcut_le (-1) (outCut W) (outConductance W) hm1_sgn
      (fun U ↦ by rw [edgeSumAbs_signedInd, netImbalance_signedInd]; ring)
      (outConductance_def W) hdir_out⟩
  · have hdir_in : dirConductance W S = inConductance W S := by
      rw [dirConductance_def, minDirCut_def, min_eq_right hin_le, inConductance_def]
    have hnet_x : 0 ≤ netImbalance W x := by
      rw [hx_eq, netImbalance_smul, netImbalance_signedInd]
      exact mul_nonneg hc_pos.le (by linarith)
    have hp1_sgn : (1 : ℝ) ∈ setSgn (netImbalance W x) := by
      rcases hnet_x.eq_or_lt with heq | hgt
      · rw [← heq, setSgn_zero]; norm_num
      · rw [setSgn_of_pos hgt]; rfl
    exact ⟨hdir_in, hcut_le 1 (inCut W) (inConductance W) hp1_sgn
      (fun U ↦ by rw [edgeSumAbs_signedInd, netImbalance_signedInd]; ring)
      (inConductance_def W) hdir_in⟩

end RepairedLocalOptimality

/-! ### 4. Finite-step termination of `p = ⊤` boundary-detected DSI -/

section FiniteStepTermination
variable {V : Type*} [Fintype V]

/-- Pigeonhole termination bound on `{-1, 1}^V`: along any binary sequence `x : ℕ → V → ℝ`
(`∀ k j, |x k j| = 1`), `dsiRatio W` cannot strictly decrease for `2 ^ Fintype.card V` consecutive
steps, so there exists `k < 2 ^ Fintype.card V` with
`¬ (dsiRatio W (x (k + 1)) < dsiRatio W (x k))`. -/
theorem exists_le_two_pow_card_not_dsiRatio_lt_of_binary (W : Matrix V V ℝ) {x : ℕ → V → ℝ}
    (hbin : ∀ k j, |x k j| = 1) :
    ∃ k < 2 ^ Fintype.card V, ¬ (dsiRatio W (x (k + 1)) < dsiRatio W (x k)) := by
  classical
  by_contra hall; push Not at hall
  have hdec : ∀ u v : ℕ, u < v → v ≤ 2 ^ Fintype.card V →
      dsiRatio W (x v) < dsiRatio W (x u) := by
    intro u v huv hv; induction v with
    | zero => omega
    | succ m ih =>
      rcases (Nat.lt_succ_iff.mp huv).eq_or_lt with rfl | hum
      · exact hall u (Nat.lt_of_succ_le hv)
      · exact (hall m (Nat.lt_of_succ_le hv)).trans (ih hum (Nat.le_of_succ_le hv))
  let enc : Fin (2 ^ Fintype.card V + 1) → V → Bool := fun a j ↦ decide (0 ≤ x a.val j)
  have hcard_lt : Fintype.card (V → Bool) < Fintype.card (Fin (2 ^ Fintype.card V + 1)) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact Nat.lt_succ_self _
  obtain ⟨a, b, hab_ne, henc_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt enc hcard_lt
  have hx_eq : x a.val = x b.val := by
    ext j; have hbj := congrFun henc_eq j; dsimp only [enc] at hbj
    rcases eq_or_eq_neg_of_abs_eq (hbin a.val j) with ha1 | ha1 <;>
      rcases eq_or_eq_neg_of_abs_eq (hbin b.val j) with hb1 | hb1
    · exact ha1.trans hb1.symm
    · rw [ha1, hb1] at hbj; norm_num at hbj
    · rw [ha1, hb1] at hbj; norm_num at hbj
    · exact ha1.trans hb1.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
  · exact lt_irrefl _ (hx_eq ▸ hdec a.val b.val hlt (Nat.le_of_lt_succ b.isLt))
  · exact lt_irrefl _ (hx_eq ▸ hdec b.val a.val hgt (Nat.le_of_lt_succ a.isLt))

/-- Trajectory predicate for the `p = ⊤` boundary-detected DSI algorithm: `x 0` is nonconstant, and
at each step `k`, `α k ∈ weightedMedians W (x k)`, `IsBoundaryPerm W (x k) (α k) (σ k)`, and either
`x (k + 1) = solveSubproblemTop (selectSubgradient W (x k) (α k) (σ k) iStar)` for some
`iStar ∈ dsiBoundarySet W (x k) (α k)` or `dsiBoundarySet W (x k) (α k) = ∅` and
`x (k + 1) = x k`. -/
def IsTopBoundaryDsiSeq (W : Matrix V V ℝ) (x : ℕ → V → ℝ) (α : ℕ → ℝ)
    (σ : ℕ → Fin (Fintype.card V) ≃ V) : Prop :=
  IsNonconstantVec (x 0) ∧
    ∀ k, α k ∈ weightedMedians W (x k) ∧ IsBoundaryPerm W (x k) (α k) (σ k) ∧
      ((∃ iStar ∈ dsiBoundarySet W (x k) (α k),
          x (k + 1) = solveSubproblemTop (selectSubgradient W (x k) (α k) (σ k) iStar)) ∨
        (dsiBoundarySet W (x k) (α k) = ∅ ∧ x (k + 1) = x k))

theorem isTopBoundaryDsiSeq_def (W : Matrix V V ℝ) (x : ℕ → V → ℝ) (α : ℕ → ℝ)
    (σ : ℕ → Fin (Fintype.card V) ≃ V) :
    IsTopBoundaryDsiSeq W x α σ =
      (IsNonconstantVec (x 0) ∧
        ∀ k, α k ∈ weightedMedians W (x k) ∧ IsBoundaryPerm W (x k) (α k) (σ k) ∧
          ((∃ iStar ∈ dsiBoundarySet W (x k) (α k),
              x (k + 1) = solveSubproblemTop (selectSubgradient W (x k) (α k) (σ k) iStar)) ∨
            (dsiBoundarySet W (x k) (α k) = ∅ ∧ x (k + 1) = x k))) := by rfl

@[grind =] theorem isTopBoundaryDsiSeq_iff {W : Matrix V V ℝ} {x : ℕ → V → ℝ} {α : ℕ → ℝ}
    {σ : ℕ → Fin (Fintype.card V) ≃ V} :
    IsTopBoundaryDsiSeq W x α σ ↔
      IsNonconstantVec (x 0) ∧
        ∀ k, α k ∈ weightedMedians W (x k) ∧ IsBoundaryPerm W (x k) (α k) (σ k) ∧
          ((∃ iStar ∈ dsiBoundarySet W (x k) (α k),
              x (k + 1) = solveSubproblemTop (selectSubgradient W (x k) (α k) (σ k) iStar)) ∨
            (dsiBoundarySet W (x k) (α k) = ∅ ∧ x (k + 1) = x k)) := by rfl

/-- Existence of a `p = ⊤` boundary-detected DSI trajectory starting from any nonconstant
`x₀ : V → ℝ` on a nonnegative weight matrix `W`. -/
theorem exists_isTopBoundaryDsiSeq {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) {x₀ : V → ℝ}
    (hx₀ : IsNonconstantVec x₀) :
    ∃ (x : ℕ → V → ℝ) (α : ℕ → ℝ) (σ : ℕ → Fin (Fintype.card V) ≃ V),
      x 0 = x₀ ∧ IsTopBoundaryDsiSeq W x α σ := by
  classical
  let αOf (z : V → ℝ) : ℝ := (weightedMedians_nonempty hW z).choose
  have hαOf (z : V → ℝ) : αOf z ∈ weightedMedians W z :=
    (weightedMedians_nonempty hW z).choose_spec
  let σOf (z : V → ℝ) : Fin (Fintype.card V) ≃ V := (exists_isBoundaryPerm W z (αOf z)).choose
  have hσOf (z : V → ℝ) : IsBoundaryPerm W z (αOf z) (σOf z) :=
    (exists_isBoundaryPerm W z (αOf z)).choose_spec
  let step (z : V → ℝ) : V → ℝ :=
    if hne : (dsiBoundarySet W z (αOf z)).Nonempty then
      solveSubproblemTop (selectSubgradient W z (αOf z) (σOf z) hne.choose)
    else z
  let x : ℕ → V → ℝ := Nat.rec x₀ fun _ z ↦ step z
  have hx_succ (k : ℕ) : x (k + 1) = step (x k) := rfl
  refine ⟨x, fun k ↦ αOf (x k), fun k ↦ σOf (x k), rfl,
    isTopBoundaryDsiSeq_iff.mpr ⟨hx₀, fun k ↦ ⟨hαOf (x k), hσOf (x k), ?_⟩⟩⟩
  rw [hx_succ k]; dsimp only [step]
  by_cases hne : (dsiBoundarySet W (x k) (αOf (x k))).Nonempty
  · exact Or.inl ⟨hne.choose, hne.choose_spec, by simp [hne]⟩
  · exact Or.inr ⟨Finset.not_nonempty_iff_eq_empty.mp hne, by simp [hne]⟩

namespace IsTopBoundaryDsiSeq

private lemma step_properties {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : ℕ → V → ℝ} {α : ℕ → ℝ}
    {σ : ℕ → Fin (Fintype.card V) ≃ V} (hseq : IsTopBoundaryDsiSeq W x α σ) :
    (∀ k, IsNonconstantVec (x k)) ∧
      (∀ k, dsiBoundarySet W (x k) (α k) = ∅ → ∀ m ≥ k, x m = x k) := by
  obtain ⟨hx0, hstep⟩ := isTopBoundaryDsiSeq_iff.mp hseq
  have hnc : ∀ k, IsNonconstantVec (x k) := fun k ↦ by
    induction k with
    | zero => exact hx0
    | succ k ih =>
      obtain ⟨hα, _, ⟨iStar, hiStar, hx_eq⟩ | ⟨_, hx_eq⟩⟩ := hstep k
      · rw [hx_eq]; exact (dsiRatio_solveSubproblemTop_selectSubgradient_lt hW hpos ih hα (σ k)
          (pos_of_mem_dsiBoundarySet hiStar)).1
      · exact hx_eq ▸ ih
  refine ⟨hnc, fun k hempty m hmk ↦ ?_⟩
  induction m with
  | zero => exact (Nat.eq_zero_of_le_zero hmk) ▸ rfl
  | succ m ih =>
    rcases (Nat.le_iff_lt_or_eq.mp hmk) with hlt | rfl
    · have hm_eq := ih (Nat.le_of_lt_succ hlt)
      obtain ⟨_, _, ⟨iStar, hiStar, _⟩ | ⟨_, hx_eq⟩⟩ := hstep m
      · exfalso
        have hsub := (dsiBoundarySet_nonempty_iff_exists_one_lt_sum_abs hW hpos (hnc m)
          (hstep m).1).mp ⟨iStar, hiStar⟩
        rw [hm_eq] at hsub
        have hempty' :=
          (dsiBoundarySet_eq_empty_iff_forall_sum_abs_eq_one hW hpos (hnc k) (hstep k).1).mp hempty
        obtain ⟨s, hs, hgt1⟩ := hsub; linarith [hempty' s hs]
      · exact hx_eq.trans hm_eq
    · rfl

/-- Every `IsTopBoundaryDsiSeq` trajectory induces an accepted DSI sequence
`IsDsiAcceptedSeq W ⊤ x s (fun k ↦ dsiRatio W (x k))`. -/
theorem exists_isDsiAcceptedSeq {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) {x : ℕ → V → ℝ} {α : ℕ → ℝ}
    {σ : ℕ → Fin (Fintype.card V) ≃ V} (hseq : IsTopBoundaryDsiSeq W x α σ) :
    ∃ s : ℕ → V → ℝ, IsDsiAcceptedSeq W ⊤ x s (fun k ↦ dsiRatio W (x k)) := by
  classical
  have hnc := (hseq.step_properties hW hpos).1
  obtain ⟨hx0, hstep⟩ := isTopBoundaryDsiSeq_iff.mp hseq
  have ⟨v₀, _, _⟩ := hx0
  have : Nonempty V := ⟨v₀⟩
  let iPick (k : ℕ) : V :=
    if hex : ∃ iStar ∈ dsiBoundarySet W (x k) (α k),
        x (k + 1) = solveSubproblemTop (selectSubgradient W (x k) (α k) (σ k) iStar) then
      hex.choose
    else v₀
  refine ⟨fun k ↦ selectSubgradient W (x k) (α k) (σ k) (iPick k),
    isDsiAcceptedSeq_iff.mpr ⟨hx0, rfl, fun k ↦ ?_⟩⟩
  obtain ⟨hα, _, hbr⟩ := hstep k
  refine ⟨selectSubgradient_mem_vecSubdiff hW hpos hα (σ k) (iPick k), ?_⟩
  by_cases hex : ∃ iStar ∈ dsiBoundarySet W (x k) (α k),
      x (k + 1) = solveSubproblemTop (selectSubgradient W (x k) (α k) (σ k) iStar)
  · have hi_mem : iPick k ∈ dsiBoundarySet W (x k) (α k) := by
      dsimp only [iPick]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.1
    have hx_eq :
        x (k + 1) = solveSubproblemTop (selectSubgradient W (x k) (α k) (σ k) (iPick k)) := by
      dsimp only [iPick]; simp only [hex, ↓reduceDIte]; exact hex.choose_spec.2
    refine Or.inl ⟨dsiSubproblemVal_selectSubgradient_neg ⊤ hW hpos (hnc k) hα (σ k)
      (pos_of_mem_dsiBoundarySet hi_mem), ?_, ?_, rfl⟩
    · rw [hx_eq]; exact solveSubproblemTop_mem_lpUnitSphere _
    · rw [hx_eq]; exact isMinOn_dsiSubproblemObj_solveSubproblemTop _
  · rcases hbr with hcon | ⟨hempty, hx_eq⟩
    · exact (hex hcon).elim
    · have hval0 : dsiSubproblemVal ⊤ (selectSubgradient W (x k) (α k) (σ k) (iPick k)) = 0 :=
        (dsiBoundarySet_eq_empty_iff_forall_dsiSubproblemVal_eq_zero ⊤ hW hpos (hnc k) hα).mp
          hempty _ (selectSubgradient_mem_vecSubdiff hW hpos hα (σ k) (iPick k))
      exact Or.inr ⟨hval0.ge, hx_eq, congrArg (dsiRatio W) hx_eq⟩

end IsTopBoundaryDsiSeq

/-- Finite-step halting / binary stationarity for any `p = ⊤` boundary-detected DSI trajectory
starting from an arbitrary nonconstant `x 0` (without requiring `x 0` itself to be binary): either
`dsiBoundarySet W (x 0) (α 0) = ∅` and the sequence halts at `x 0`, or there exists
`1 ≤ k ≤ 2 ^ Fintype.card V` with `∀ j, |x k j| = 1`, `IsDsiStationary W (x k)`,
`dsiBoundarySet W (x k) (α k) = ∅`, and `∀ m ≥ k, x m = x k`. -/
theorem exists_halt_or_stationary_le_two_pow_card_of_top_dsi {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : ℕ → V → ℝ} {α : ℕ → ℝ}
    {σ : ℕ → Fin (Fintype.card V) ≃ V} (hseq : IsTopBoundaryDsiSeq W x α σ) :
    (dsiBoundarySet W (x 0) (α 0) = ∅ ∧ ∀ m, x m = x 0) ∨
      ∃ k, 1 ≤ k ∧ k ≤ 2 ^ Fintype.card V ∧ (∀ j, |x k j| = 1) ∧
        IsDsiStationary W (x k) ∧ dsiBoundarySet W (x k) (α k) = ∅ ∧ ∀ m ≥ k, x m = x k := by
  obtain ⟨hnc, hconst_after⟩ := hseq.step_properties hW hpos
  obtain ⟨hx0, hstep⟩ := isTopBoundaryDsiSeq_iff.mp hseq
  have ⟨v₀, _, _⟩ := hx0
  have : Nonempty V := ⟨v₀⟩
  rcases (hstep 0).2.2 with ⟨i₀, hi₀, hx1_eq⟩ | ⟨hempty0, _⟩
  · right
    have hbin_succ : ∀ t j, |x (t + 1) j| = 1 := fun t ↦ by
      induction t with
      | zero => intro j; rw [hx1_eq]; exact abs_solveSubproblemTop _ j
      | succ t ih =>
        intro j; rcases (hstep (t + 1)).2.2 with ⟨_, _, hxt⟩ | ⟨_, hxt⟩
        · rw [hxt]; exact abs_solveSubproblemTop _ j
        · rw [hxt]; exact ih j
    obtain ⟨t, ht_lt, hnot_lt⟩ :=
      exists_le_two_pow_card_not_dsiRatio_lt_of_binary W (x := fun t ↦ x (t + 1)) hbin_succ
    set k := t + 1
    have hempty_k : dsiBoundarySet W (x k) (α k) = ∅ := by
      rcases (hstep k).2.2 with ⟨iStar, hiStar, hxk1⟩ | ⟨hempty, _⟩
      · exfalso; apply hnot_lt
        rw [show x (t + 1 + 1) = x (k + 1) from rfl, hxk1]
        exact (dsiRatio_solveSubproblemTop_selectSubgradient_lt hW hpos (hnc k) (hstep k).1 (σ k)
          (pos_of_mem_dsiBoundarySet hiStar)).2
      · exact hempty
    have hnorm_k : ‖x k‖ = 1 :=
      le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
          rw [Real.norm_eq_abs, hbin_succ t j])
        (calc (1 : ℝ) = ‖x k v₀‖ := by rw [Real.norm_eq_abs]; exact (hbin_succ t v₀).symm
          _ ≤ ‖x k‖ := norm_le_pi_norm (x k) v₀)
    have hbin_k : ∀ j, |x k j| = ‖x k‖ := fun j ↦ (hbin_succ t j).trans hnorm_k.symm
    have hstat_k : IsDsiStationary W (x k) :=
      (isDsiStationary_iff_dsiBoundarySet_eq_empty hW hpos (hnc k) hbin_k (hstep k).1).mpr hempty_k
    exact ⟨k, Nat.succ_le_succ (Nat.zero_le t), Nat.succ_le_of_lt ht_lt, hbin_succ t, hstat_k,
      hempty_k, hconst_after k hempty_k⟩
  · exact Or.inl ⟨hempty0, fun m ↦ hconst_after 0 hempty0 m (Nat.zero_le m)⟩

/-- Finite-step convergence of `p = ⊤` boundary-detected DSI from any binary-scaled nonconstant
initial vector `x 0` (`∀ j, |x 0 j| = ‖x 0‖`): within `k ≤ 2 ^ Fintype.card V` iterations, the
trajectory reaches a binary stationary iterate `IsDsiStationary W (x k)` with
`dsiBoundarySet W (x k) (α k) = ∅` and remains constant thereafter (`∀ m ≥ k, x m = x k`). -/
theorem exists_stationary_le_two_pow_card_of_top_dsi {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) {x : ℕ → V → ℝ} {α : ℕ → ℝ}
    {σ : ℕ → Fin (Fintype.card V) ≃ V} (hseq : IsTopBoundaryDsiSeq W x α σ)
    (hx₀_bin : ∀ j, |x 0 j| = ‖x 0‖) :
    ∃ k ≤ 2 ^ Fintype.card V,
      IsDsiStationary W (x k) ∧ dsiBoundarySet W (x k) (α k) = ∅ ∧ ∀ m ≥ k, x m = x k := by
  rcases exists_halt_or_stationary_le_two_pow_card_of_top_dsi hW hpos hseq with
    ⟨hempty0, hconst0⟩ | ⟨k, _, hk_le, _, hstat_k, hempty_k, hconst_k⟩
  · obtain ⟨hx0, hstep⟩ := isTopBoundaryDsiSeq_iff.mp hseq
    exact ⟨0, Nat.zero_le _,
      (isDsiStationary_iff_dsiBoundarySet_eq_empty hW hpos hx0 hx₀_bin (hstep 0).1).mpr hempty0,
      hempty0, fun m _ ↦ hconst0 m⟩
  · exact ⟨k, hk_le, hstat_k, hempty_k, hconst_k⟩

/-- Concrete positive and negative witnesses for `IsDsiStationary` and `IsTopBoundaryDsiSeq` on
`erratum5Digraph`. -/
theorem localConvergence_witnesses :
    IsDsiStationary erratum5Digraph erratum5Vec ∧
      ¬ IsDsiStationary erratum5Digraph (0 : Fin 4 → ℝ) ∧
      (∃ x α σ, x 0 = erratum5Vec ∧ IsTopBoundaryDsiSeq erratum5Digraph x α σ) ∧
      ∀ α σ, ¬ IsTopBoundaryDsiSeq erratum5Digraph (fun _ ↦ 0) α σ := by
  obtain ⟨_, hnc, _, _, _, _, hstat⟩ := isDsiStationary_erratum5Vec
  refine ⟨hstat, fun h ↦ not_isNonconstantVec_zero (isDsiStationary_iff.mp h).1,
    exists_isTopBoundaryDsiSeq erratum5Digraph_properties.1 hnc,
    fun _ _ h ↦ not_isNonconstantVec_zero (isTopBoundaryDsiSeq_iff.mp h).1⟩

end FiniteStepTermination

end Papers.arxiv_2506_23131

end
