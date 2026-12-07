module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "Bounding User Contributions for User-Level Differentially Private Mean Estimation",
   arXiv:2502.04749 (v5), https://arxiv.org/abs/2502.04749v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04749.ThresholdKKT

import Mathlib.Topology.Order.Basic

/-!
# Optimal Clipping Strategy, Optimal Error Formulas, Small-$\varepsilon$ Limits, and Cube Remark

This module completes the formalization of Subsection III-B (`bounding.tex:139-244`) of
V. Arvind Rameshwar and Anshoo Tandon, *Bounding User Contributions for User-Level Differentially
Private Mean Estimation* (`arXiv:2502.04749v5`):

1. **Optimal worst-case error formulas (`\label{eq:eopt1}`,
   `bounding.tex:216-219`)**:
   - `optimalWorstCaseErrorDimOne` ($E^{\mathrm{OPT},(1)}(\varepsilon)$) and
     `worstCaseError_optClippingParamsDimOne_eq`;
   - `optimalWorstCaseErrorOfTwoLe` ($E^{\mathrm{OPT},(d)}(\varepsilon)$ for $d \ge 2$) and
     `worstCaseError_optClippingParamsOfTwoLe_eq`.
2. **Global optimality Theorem III.1 (`\label{thm:opt}`, `bounding.tex:139-148`) and privacy**:
   - `optimalClipping_dim_one` ($d = 1$) and `optimalClipping_of_two_le` ($d \ge 2$), together with
     their selector-independent versions `optimalClipping_dim_one_with` and
     `optimalClipping_of_two_le_with` showing global optimality over ALL $\ell_1$-projection
     selectors in class $\mathsf{B}$;
   - literal Lemma III.4 minimizer existence statements
     `exists_min_symmetric_dim_one` and `exists_min_zero_lower_of_two_le`;
   - probability-measure and user-level $\varepsilon$-differential privacy guarantees for
     `clippedMeanEstimator` and the optimal mechanisms (`isUserLevelDP_clippedMeanEstimator`,
     `isProbabilityMeasure_optClippedMechanism_dim_one`,
     `isProbabilityMeasure_optClippedMechanism_of_two_le`,
     `isUserLevelDP_optClippedMechanism_dim_one`, `isUserLevelDP_optClippedMechanism_of_two_le`).
3. **Small-$\varepsilon$ limits (`bounding.tex:241`)**:
   - exact small-$\varepsilon$ identities `optimalWorstCaseErrorDimOne_eq_of_lt` ($= U / 2$ for
     $0 < \varepsilon < 2 / L$) and `optimalWorstCaseErrorOfTwoLe_eq_of_lt` ($= U$ for
     $0 < \varepsilon < 2d / L$), matching the worst-case bias errors, together with right-hand
     limits `tendsto_optimalWorstCaseErrorDimOne` and `tendsto_optimalWorstCaseErrorOfTwoLe` as
     $\varepsilon \to 0^+$.
4. **Hypercube $[0, U]^d$ coordinatewise clipping remark (`bounding.tex:243`)**:
   - `ValidCubeDataset`, `cubeIntervalClipEstimator`, `cubeBiasError`,
     `cubeUserLevelSensitivity`, `cubeNoiseError`, `cubeWorstCaseError`,
     `cubeWorstCaseError_optDimOne_eq`, and `cubeWorstCaseError_optDimOne_le` for per-coordinate
     budget $\varepsilon$ (giving $d \cdot E^{\mathrm{OPT},(1)}(\varepsilon)$);
   - `IsCubeUserLevelDP`, `cubeLaplaceDPMechanism`, `isCubeUserLevelDP_cubeLaplaceDPMechanism`,
     `cubeDPNoiseError`, `cubeDPWorstCaseError`, `cubeDPWorstCaseError_optDimOne_eq`, and
     `cubeDPWorstCaseError_optDimOne_le` for overall user-level $\varepsilon$-DP on $[0, U]^d$
     (giving $d \cdot E^{\mathrm{OPT},(1)}(\varepsilon / d)$).

## Main declarations

- `Papers.arxiv_2502_04749.optimalWorstCaseErrorDimOne`,
  `Papers.arxiv_2502_04749.optimalWorstCaseErrorOfTwoLe`,
  `Papers.arxiv_2502_04749.worstCaseError_optClippingParamsDimOne_eq`,
  `Papers.arxiv_2502_04749.worstCaseError_optClippingParamsOfTwoLe_eq`
- `Papers.arxiv_2502_04749.optimalClipping_dim_one`,
  `Papers.arxiv_2502_04749.optimalClipping_of_two_le`,
  `Papers.arxiv_2502_04749.optimalClipping_dim_one_with`,
  `Papers.arxiv_2502_04749.optimalClipping_of_two_le_with`,
  `Papers.arxiv_2502_04749.exists_min_symmetric_dim_one`,
  `Papers.arxiv_2502_04749.exists_min_zero_lower_of_two_le`,
  `Papers.arxiv_2502_04749.isUserLevelDP_clippedMeanEstimator`,
  `Papers.arxiv_2502_04749.isUserLevelDP_clippedMeanEstimatorWith`,
  `Papers.arxiv_2502_04749.isProbabilityMeasure_optClippedMechanism_dim_one`,
  `Papers.arxiv_2502_04749.isProbabilityMeasure_optClippedMechanism_of_two_le`,
  `Papers.arxiv_2502_04749.isUserLevelDP_optClippedMechanism_dim_one`,
  `Papers.arxiv_2502_04749.isUserLevelDP_optClippedMechanism_of_two_le`
- `Papers.arxiv_2502_04749.optimalWorstCaseErrorDimOne_eq_of_lt`,
  `Papers.arxiv_2502_04749.tendsto_optimalWorstCaseErrorDimOne`,
  `Papers.arxiv_2502_04749.optimalWorstCaseErrorOfTwoLe_eq_of_lt`,
  `Papers.arxiv_2502_04749.tendsto_optimalWorstCaseErrorOfTwoLe`
- `Papers.arxiv_2502_04749.ValidCubeDataset`,
  `Papers.arxiv_2502_04749.cubeIntervalClipEstimator`,
  `Papers.arxiv_2502_04749.cubeWorstCaseError_optDimOne_eq`,
  `Papers.arxiv_2502_04749.cubeWorstCaseError_optDimOne_le`,
  `Papers.arxiv_2502_04749.IsCubeUserLevelDP`,
  `Papers.arxiv_2502_04749.cubeLaplaceDPMechanism`,
  `Papers.arxiv_2502_04749.isCubeUserLevelDP_cubeLaplaceDPMechanism`,
  `Papers.arxiv_2502_04749.isCubeUserLevelDP_cubeIntervalClipEstimator`,
  `Papers.arxiv_2502_04749.isCubeUserLevelDP_optCubeMechanism`,
  `Papers.arxiv_2502_04749.cubeDPWorstCaseError_optDimOne_eq`,
  `Papers.arxiv_2502_04749.cubeDPWorstCaseError_optDimOne_le`

## Source correspondence

- `bounding.tex:216-219`:
  `optimalWorstCaseErrorDimOne`, `optimalWorstCaseErrorOfTwoLe`,
  `worstCaseError_optClippingParamsDimOne_eq`, `worstCaseError_optClippingParamsOfTwoLe_eq`.
- `bounding.tex:139-148` (Theorem III.1 `\label{thm:opt}`):
  `optimalClipping_dim_one`, `optimalClipping_of_two_le`,
  `optimalClipping_dim_one_with`, `optimalClipping_of_two_le_with`,
  `isUserLevelDP_optClippedMechanism_dim_one`, `isUserLevelDP_optClippedMechanism_of_two_le`.
- `bounding.tex:152-158` (Lemma III.4 `\label{lem:helper}`):
  `exists_min_symmetric_dim_one`, `exists_min_zero_lower_of_two_le`.
- `bounding.tex:241` (Small-$\varepsilon$ limit remark):
  `optimalWorstCaseErrorDimOne_eq_of_lt`, `tendsto_optimalWorstCaseErrorDimOne`,
  `optimalWorstCaseErrorOfTwoLe_eq_of_lt`, `tendsto_optimalWorstCaseErrorOfTwoLe`.
- `bounding.tex:243` (Hypercube $[0, U]^d$ coordinatewise clipping remark):
  `ValidCubeDataset`, `cubeIntervalClipEstimator`, `cubeWorstCaseError_optDimOne_eq`,
  `cubeWorstCaseError_optDimOne_le`, `IsCubeUserLevelDP`, `cubeLaplaceDPMechanism`,
  `isCubeUserLevelDP_cubeLaplaceDPMechanism`, `isCubeUserLevelDP_cubeIntervalClipEstimator`,
  `isCubeUserLevelDP_optCubeMechanism`, `cubeDPWorstCaseError_optDimOne_eq`,
  `cubeDPWorstCaseError_optDimOne_le`.

## Formalization Notes

- For the hypercube $[0, U]^d$ remark (`bounding.tex:243`), applying the $1$-dimensional optimal
  mechanism independently in each coordinate $i \in [d]$ with privacy parameter $\varepsilon$ per
  coordinate gives per-coordinate noise scale $\Delta^{(1)} / \varepsilon = \Delta / (d\varepsilon)$
  and total worst-case error $d \cdot E^{\mathrm{OPT},(1)}(\varepsilon)$ under
  $(d\varepsilon)$-DP; achieving overall user-level $\varepsilon$-DP on $[0, U]^d$ uses noise scale
  $\Delta / \varepsilon = \Delta^{(1)} / (\varepsilon / d)$, for which the optimal per-coordinate
  intervals are given by Theorem III.1 at budget $\varepsilon / d$ with total worst-case error
  $d \cdot E^{\mathrm{OPT},(1)}(\varepsilon / d)$.
-/

public section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2502_04749

/-! ### Optimal worst-case error formulas -/

/-- Optimal worst-case error $E^{\mathrm{OPT},(1)}(\varepsilon)$ in dimension $d = 1$
(`\label{eq:eopt1}`, `bounding.tex:216`):
$E^{\mathrm{OPT},(1)}(\varepsilon) = \frac{1}{\sum_{\ell'\le L} m_{\ell'}}
\left(\sum_{\ell\le L} \max\left\{\frac{U m_\ell - T_\varepsilon}{2}, 0\right\} +
\frac{T_\varepsilon}{\varepsilon}\right)$. -/
noncomputable def optimalWorstCaseErrorDimOne {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) : ℝ :=
  ((∑ l : Fin L, max ((U * (m l : ℝ) - optThreshold m U ε 1) / 2) 0) +
    optThreshold m U ε 1 / ε) / (totalSamples m : ℝ)

/-- Unfolding formula for `optimalWorstCaseErrorDimOne`. -/
lemma optimalWorstCaseErrorDimOne_def {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) :
    optimalWorstCaseErrorDimOne m U ε =
      ((∑ l : Fin L, max ((U * (m l : ℝ) - optThreshold m U ε 1) / 2) 0) +
        optThreshold m U ε 1 / ε) / (totalSamples m : ℝ) := by
  unfold optimalWorstCaseErrorDimOne; rfl

/-- Optimal worst-case error $E^{\mathrm{OPT},(d)}(\varepsilon)$ for $d \ge 2$
(`\label{eq:eoptd}`, `bounding.tex:218-219`):
$E^{\mathrm{OPT},(d)}(\varepsilon) = \frac{1}{\sum_{\ell'\le L} m_{\ell'}} \left(\sum_{\ell\le L}
\max\{U m_\ell - T_\varepsilon, 0\} + \frac{2d T_\varepsilon}{\varepsilon}\right)$. -/
noncomputable def optimalWorstCaseErrorOfTwoLe {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ) : ℝ :=
  ((∑ l : Fin L, max (U * (m l : ℝ) - optThreshold m U ε d) 0) +
    2 * (d : ℝ) * optThreshold m U ε d / ε) / (totalSamples m : ℝ)

/-- Unfolding formula for `optimalWorstCaseErrorOfTwoLe`. -/
lemma optimalWorstCaseErrorOfTwoLe_def {L : ℕ} (m : Fin L → ℕ) (U ε : ℝ) (d : ℕ) :
    optimalWorstCaseErrorOfTwoLe m U ε d =
      ((∑ l : Fin L, max (U * (m l : ℝ) - optThreshold m U ε d) 0) +
        2 * (d : ℝ) * optThreshold m U ε d / ε) / (totalSamples m : ℝ) := by
  unfold optimalWorstCaseErrorOfTwoLe; rfl

private lemma sup'_sub_mul_optLP_eq_threshold {L : ℕ} [NeZero L] (m : Fin L → ℕ) {U r c ε : ℝ}
    (hU : 0 ≤ U) (hr : 0 < r) (hc : 0 < c) (hε : 0 < ε) :
    (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
      U * (m l : ℝ) - r * max ((U * (m l : ℝ) - optLPThreshold m U r c ε) / r) 0) =
    optLPThreshold m U r c ε := by
  set T := optLPThreshold m U r c ε
  have hpoint : ∀ l : Fin L,
      U * (m l : ℝ) - r * max ((U * (m l : ℝ) - T) / r) 0 = min (U * (m l : ℝ)) T := by
    intro l
    rcases le_total T (U * (m l : ℝ)) with hle | hgt
    · rw [max_eq_left (div_nonneg (sub_nonneg.mpr hle) hr.le), min_eq_right hle]
      field_simp [hr.ne']; ring
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgt) hr.le),
        mul_zero, sub_zero, min_eq_left hgt]
  simp_rw [hpoint]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun l _ ↦ min_le_right _ _
  · have hex : ∃ l₀ : Fin L, T ≤ U * (m l₀ : ℝ) := by
      by_cases hlow : ε < r * c / (L : ℝ)
      · refine ⟨0, ?_⟩
        have hT0 : T = 0 := by
          dsimp only [T]
          rw [optLPThreshold_def, ite_eq_left_iff.mpr fun h ↦ absurd hlow h]
        rw [hT0]
        exact mul_nonneg hU (Nat.cast_nonneg _)
      · have hhigh : r * c / (L : ℝ) ≤ ε := not_lt.mp hlow
        have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
        let k : ℕ := ⌈r * c / ε⌉₊
        have hk1 : 1 ≤ k := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (mul_pos hr hc) hε))
        have hkL : k ≤ L := Nat.ceil_le.mpr (by
          rw [div_le_iff₀ hε]; linarith [(div_le_iff₀ hL_pos).mp hhigh])
        obtain ⟨S, hScard, hSge⟩ :=
          exists_finset_card_eq_ge_kthLargest (fun l : Fin L ↦ U * (m l : ℝ)) hk1 hkL
        obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        refine ⟨l₀, ?_⟩
        have hTk : T = kthLargest (fun l : Fin L ↦ U * (m l : ℝ)) k := by
          dsimp only [T]
          rw [optLPThreshold_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlow]
        rw [hTk]
        exact hSge l₀ hl₀
    rcases hex with ⟨l₀, hl₀⟩
    calc
      T = min (U * (m l₀ : ℝ)) T := (min_eq_right hl₀).symm
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦ min (U * (m l : ℝ)) T :=
        Finset.le_sup' (fun l : Fin L ↦ min (U * (m l : ℝ)) T) (Finset.mem_univ l₀)

/-- Exact worst-case error formula for the $d = 1$ optimal clipping
parameters `optClippingParamsDimOne`. -/
theorem worstCaseError_optClippingParamsDimOne_eq {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    worstCaseError U ε
        (clippedMeanEstimator (d := 1) (optClippingParamsDimOne m U ε hU.le)) =
      optimalWorstCaseErrorDimOne m U ε := by
  rw [worstCaseError_dim_one_of_symmetric_eq hm hU hε _ (optClippingParamsDimOne_symm m U ε hU.le),
    optimalWorstCaseErrorDimOne_def]
  simp_rw [optClippingParamsDimOne_sum_a m U ε hU.le]
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        U * (m l : ℝ) - 2 * max ((U * (m l : ℝ) - optThreshold m U ε 1) / 2) 0) =
      optThreshold m U ε 1 := by
    have h := sup'_sub_mul_optLP_eq_threshold m (r := 2) (c := 1) hU.le
      (by norm_num) (by norm_num) hε
    rw [optLPThreshold_dim_one] at h
    exact h
  rw [hsup, one_div_mul_eq_div]

/-- Exact worst-case error formula for the $d \ge 2$ optimal clipping
parameters `optClippingParamsOfTwoLe`. -/
theorem worstCaseError_optClippingParamsOfTwoLe_eq {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    worstCaseError U ε
        (clippedMeanEstimator (d := d) (optClippingParamsOfTwoLe m U ε d hU.le)) =
      optimalWorstCaseErrorOfTwoLe m U ε d := by
  rw [worstCaseError_of_two_le_eq_simplified hd hm hU hε _
      (optClippingParamsOfTwoLe_a_apply m U ε d hU.le),
    optimalWorstCaseErrorOfTwoLe_def]
  simp_rw [optClippingParamsOfTwoLe_sum_sub_b m U ε d hU.le]
  have hd_pos : 0 < 2 * (d : ℝ) := by
    have hd' : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    positivity
  have hsup :
      (Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        U * (m l : ℝ) - max (U * (m l : ℝ) - optThreshold m U ε d) 0) =
      optThreshold m U ε d := by
    have h := sup'_sub_mul_optLP_eq_threshold m (r := 1) (c := 2 * (d : ℝ)) hU.le
      (by norm_num) hd_pos hε
    rw [optLPThreshold_of_two_le] at h
    simpa using h
  rw [hsup, div_mul_eq_mul_div]

/-! ### Global optimality (Theorem III.1 `\label{thm:opt}`) and user-level $\varepsilon$-DP -/

/-- **Theorem III.1 (`\label{thm:opt}`, case $d = 1$)**: `optClippingParamsDimOne` minimizes the
worst-case estimation error $E_{\overline{f}}^{(1)}$ over all valid clipping parameters
`P : ClippingParams L m U`. -/
theorem optimalClipping_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    worstCaseError U ε
        (clippedMeanEstimator (d := 1) (optClippingParamsDimOne m U ε hU.le)) ≤
      worstCaseError U ε (clippedMeanEstimator (d := 1) P) := by
  obtain ⟨Q, hsym, hQP, _⟩ := exists_symmetric_clippingParams_dim_one_le hm hU hε P
  refine le_trans ?_ hQP
  rw [worstCaseError_optClippingParamsDimOne_eq hm hU hε, optimalWorstCaseErrorDimOne_def,
    worstCaseError_dim_one_of_symmetric_eq hm hU hε Q hsym]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (totalSamples m))
  let S : Fin L → ℝ := fun l ↦ ∑ j : Fin (m l), Q.a l j
  let τ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦ U * (m l : ℝ) - 2 * S l
  have hS_nonneg : ∀ l : Fin L, 0 ≤ S l := fun l ↦ Finset.sum_nonneg fun j _ ↦ Q.a_nonneg l j
  have hτ_nonneg : 0 ≤ τ := by
    have h0 : 0 ≤ U * (m 0 : ℝ) - 2 * S 0 := by
      have hsum : 2 * S 0 ≤ U * (m 0 : ℝ) := by
        dsimp only [S]
        rw [Finset.mul_sum]
        calc
          ∑ j : Fin (m 0), 2 * Q.a 0 j ≤ ∑ _j : Fin (m 0), U :=
            Finset.sum_le_sum fun j _ ↦ by linarith [Q.a_le_b 0 j, hsym 0 j]
          _ = U * (m 0 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    exact h0.trans (Finset.le_sup' (fun l : Fin L ↦ U * (m l : ℝ) - 2 * S l) (Finset.mem_univ 0))
  have hFeas : IsOptLPFeasible m U 2 S τ :=
    (isOptLPFeasible_iff m U 2 S τ).mpr
      ⟨fun l ↦ Finset.le_sup' (fun l' : Fin L ↦ U * (m l' : ℝ) - 2 * S l') (Finset.mem_univ l),
       hS_nonneg, hτ_nonneg⟩
  have hKKT := (optAssignmentDimOne_satisfiesOptKKT m hU.le hε).2
  have hopt := kkt_sufficient_for_optLP hKKT hFeas
  rw [one_div_mul_eq_div] at hopt
  exact hopt

/-- **Theorem III.1 (`\label{thm:opt}`, case $d \ge 2$)**: `optClippingParamsOfTwoLe` minimizes
the worst-case estimation error $E_{\overline{f}}^{(d)}$ over all valid clipping parameters
`P : ClippingParams L m U`. -/
theorem optimalClipping_of_two_le {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    worstCaseError U ε
        (clippedMeanEstimator (d := d) (optClippingParamsOfTwoLe m U ε d hU.le)) ≤
      worstCaseError U ε (clippedMeanEstimator (d := d) P) := by
  obtain ⟨Q, ha, hQP⟩ := exists_zero_lower_clippingParams_of_two_le hd hm hU hε P
  refine le_trans ?_ hQP
  rw [worstCaseError_optClippingParamsOfTwoLe_eq hd hm hU hε, optimalWorstCaseErrorOfTwoLe_def,
    worstCaseError_of_two_le_eq_simplified hd hm hU hε Q ha]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (totalSamples m))
  let S : Fin L → ℝ := fun l ↦ ∑ j : Fin (m l), (U - Q.b l j)
  let τ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦ U * (m l : ℝ) - S l
  have hS_nonneg : ∀ l : Fin L, 0 ≤ S l :=
    fun l ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (Q.b_le_U l j)
  have hτ_nonneg : 0 ≤ τ := by
    have h0 : 0 ≤ U * (m 0 : ℝ) - S 0 := by
      have hsum : S 0 ≤ U * (m 0 : ℝ) := by
        dsimp only [S]
        calc
          ∑ j : Fin (m 0), (U - Q.b 0 j) ≤ ∑ _j : Fin (m 0), U :=
            Finset.sum_le_sum fun j _ ↦ by linarith [Q.b_nonneg 0 j]
          _ = U * (m 0 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      linarith
    exact h0.trans (Finset.le_sup' (fun l : Fin L ↦ U * (m l : ℝ) - S l) (Finset.mem_univ 0))
  have hFeas : IsOptLPFeasible m U 1 S τ :=
    (isOptLPFeasible_iff m U 1 S τ).mpr
      ⟨fun l ↦ by
        rw [one_mul]
        exact Finset.le_sup' (fun l' : Fin L ↦ U * (m l' : ℝ) - S l') (Finset.mem_univ l),
       hS_nonneg, hτ_nonneg⟩
  have hKKT := (optAssignmentOfTwoLe_satisfiesOptKKT (d := d) m hU.le hε).2
  have hopt := kkt_sufficient_for_optLP hKKT hFeas
  rw [div_mul_eq_mul_div] at hopt
  exact hopt

/-- **Theorem III.1 (`\label{thm:opt}`, case $d = 1$, arbitrary $\ell_1$-projection selector)**:
`optClippingParamsDimOne` minimizes the worst-case estimation error $E_{\overline{f}}^{(1)}$ over
ALL clipping estimators `clippedMeanEstimatorWith proj` in class $\mathsf{B}$. -/
theorem optimalClipping_dim_one_with {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U)
    (proj : ∀ l : Fin L, Fin (m l) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
    (hproj : ∀ l j x, x ∈ simplex 1 U →
      IsL1Projection (annulus 1 (P.a l j) (P.b l j)) x (proj l j x)) :
    worstCaseError U ε
        (clippedMeanEstimator (d := 1) (optClippingParamsDimOne m U ε hU.le)) ≤
      worstCaseError U ε (clippedMeanEstimatorWith proj) := by
  rw [worstCaseError_clippedMeanEstimatorWith_dim_one_eq P hproj]
  exact optimalClipping_dim_one hm hU hε P

/-- **Theorem III.1 (`\label{thm:opt}`, case $d \ge 2$, arbitrary $\ell_1$-projection selector)**:
`optClippingParamsOfTwoLe` minimizes the worst-case estimation error $E_{\overline{f}}^{(d)}$ over
ALL clipping estimators `clippedMeanEstimatorWith proj` in class $\mathsf{B}$, independent of the
tie-breaking $\ell_1$-projection selector onto $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$. -/
theorem optimalClipping_of_two_le_with {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U)
    (proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ))
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    worstCaseError U ε
        (clippedMeanEstimator (d := d) (optClippingParamsOfTwoLe m U ε d hU.le)) ≤
      worstCaseError U ε (clippedMeanEstimatorWith proj) := by
  let Q : ClippingParams L m U :=
    { a := fun _ _ ↦ 0, b := P.b, a_nonneg := fun _ _ ↦ le_rfl,
      a_le_b := fun l j ↦ P.b_nonneg l j, b_le_U := P.b_le_U }
  refine le_trans (optimalClipping_of_two_le hd hm hU hε Q) ?_
  have hbias_Q :
      biasError U (clippedMeanEstimator (d := d) Q) =
        (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) := by
    rw [biasError_clippedMeanEstimator_of_two_le hd hU Q]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact max_eq_right (sub_nonneg.mpr (P.b_le_U l j))
  have hbias_le :
      biasError U (clippedMeanEstimator (d := d) Q) ≤
        biasError U (clippedMeanEstimatorWith proj) := by
    rw [hbias_Q]
    exact biasError_clippedMeanEstimatorWith_ge_sum_sub_b hU P hproj
  have hsens_eq :
      userLevelSensitivity U (clippedMeanEstimator (d := d) Q) =
        userLevelSensitivity U (clippedMeanEstimatorWith proj) := by
    rw [userLevelSensitivity_clippedMeanEstimator_of_two_le hd hm hU Q,
      userLevelSensitivity_clippedMeanEstimatorWith_of_two_le hd hm hU P hproj]
  rw [worstCaseError_def, worstCaseError_def, noiseError_def, noiseError_def, hsens_eq]
  exact add_le_add hbias_le le_rfl

/-- **Lemma III.4 (`\label{lem:helper}`, part 1, `bounding.tex:152-153`)**: in dimension $d = 1$,
there exists a global minimizer $Q$ of `worstCaseError` over all `ClippingParams` whose intervals
are symmetric ($a_j^{(\ell)} + b_j^{(\ell)} = U$). -/
theorem exists_min_symmetric_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    ∃ Q : ClippingParams L m U,
      (∀ l j, Q.a l j + Q.b l j = U) ∧
      ∀ P : ClippingParams L m U,
        worstCaseError U ε (clippedMeanEstimator (d := 1) Q) ≤
          worstCaseError U ε (clippedMeanEstimator (d := 1) P) :=
  ⟨optClippingParamsDimOne m U ε hU.le, optClippingParamsDimOne_symm m U ε hU.le,
    optimalClipping_dim_one hm hU hε⟩

/-- **Lemma III.4 (`\label{lem:helper}`, part 2 existence, `bounding.tex:154`)**: for $d \ge 2$,
there exists a global minimizer $Q$ of `worstCaseError` over all `ClippingParams` with
$a_j^{(\ell)} = 0$ for all $\ell$ and $j$. -/
theorem exists_min_zero_lower_of_two_le {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    ∃ Q : ClippingParams L m U,
      (∀ l j, Q.a l j = 0) ∧
      ∀ P : ClippingParams L m U,
        worstCaseError U ε (clippedMeanEstimator (d := d) Q) ≤
          worstCaseError U ε (clippedMeanEstimator (d := d) P) :=
  ⟨optClippingParamsOfTwoLe m U ε d hU.le, optClippingParamsOfTwoLe_a_apply m U ε d hU.le,
    optimalClipping_of_two_le hd hm hU hε⟩

/-- User-level $\varepsilon$-differential privacy of the $d = 1$ Laplace clipping mechanism for any
valid `ClippingParams`. -/
theorem isUserLevelDP_clippedMeanEstimator_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    {U ε : ℝ} (hε : 0 < ε) (P : ClippingParams L m U) :
    IsUserLevelDP U (laplaceDPMechanism U ε (clippedMeanEstimator (d := 1) P)) ε :=
  isUserLevelDP_laplaceDPMechanism (bddAbove_sensitivity_clippedMeanEstimator_dim_one P) hε

/-- User-level $\varepsilon$-differential privacy of the $d \ge 2$ Laplace clipping mechanism for
any valid `ClippingParams`. -/
theorem isUserLevelDP_clippedMeanEstimator_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    {m : Fin L → ℕ} {U ε : ℝ} (hε : 0 < ε) (P : ClippingParams L m U) :
    IsUserLevelDP U (laplaceDPMechanism U ε (clippedMeanEstimator (d := d) P)) ε := by
  have hBdd :
      BddAbove {r : ℝ | ∃ D₁ ∈ ValidDataset L d m U, ∃ D₂ ∈ ValidDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧
          r = l1Norm (clippedMeanEstimator (d := d) P D₁ -
                      clippedMeanEstimator (d := d) P D₂)} := by
    rw [clippedMeanEstimator_eq_with]
    exact bddAbove_sensitivity_clippedMeanEstimatorWith_of_two_le P
      (fun l j _ hx ↦ isL1Projection_canonicalAnnulusProj (P.a_nonneg l j) (P.a_le_b l j) hx)
  exact isUserLevelDP_laplaceDPMechanism hBdd hε

/-- User-level $\varepsilon$-differential privacy of the Laplace clipping mechanism for every
dimension $d \ge 1$ and every valid `ClippingParams`. -/
theorem isUserLevelDP_clippedMeanEstimator {L d : ℕ} [NeZero L] [NeZero d] {m : Fin L → ℕ}
    {U ε : ℝ} (hε : 0 < ε) (P : ClippingParams L m U) :
    IsUserLevelDP U (laplaceDPMechanism U ε (clippedMeanEstimator (d := d) P)) ε :=
  isUserLevelDP_clippedMeanEstimator_of_two_le hε P

/-- User-level $\varepsilon$-differential privacy of `laplaceDPMechanism U ε
(clippedMeanEstimatorWith proj)` for every dimension $d \ge 1$ and every $\ell_1$-projection
selector `proj` onto $\mathsf{A}_{a_j^{(\ell)}, b_j^{(\ell)}}$. -/
theorem isUserLevelDP_clippedMeanEstimatorWith {L d : ℕ} [NeZero L] {m : Fin L → ℕ}
    {U ε : ℝ} (hε : 0 < ε) (P : ClippingParams L m U)
    {proj : ∀ l : Fin L, Fin (m l) → (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ l j x, x ∈ simplex d U →
      IsL1Projection (annulus d (P.a l j) (P.b l j)) x (proj l j x)) :
    IsUserLevelDP U (laplaceDPMechanism U ε (clippedMeanEstimatorWith proj)) ε :=
  isUserLevelDP_laplaceDPMechanism
    (bddAbove_sensitivity_clippedMeanEstimatorWith_of_two_le P hproj) hε

/-- The optimal $d = 1$ Laplace clipping mechanism is a probability measure for every dataset,
including in the zero-sensitivity regime $\varepsilon < 2 / L$. -/
theorem isProbabilityMeasure_optClippedMechanism_dim_one {L : ℕ} {m : Fin L → ℕ}
    {U ε : ℝ} (hU : 0 ≤ U) (D : Dataset L 1 m) :
    MeasureTheory.IsProbabilityMeasure
      (laplaceDPMechanism U ε
        (clippedMeanEstimator (d := 1) (optClippingParamsDimOne m U ε hU)) D) :=
  isProbabilityMeasure_laplaceDPMechanism U ε _ D

/-- The optimal $d \ge 2$ Laplace clipping mechanism is a probability measure for every dataset,
including in the zero-sensitivity regime $\varepsilon < 2d / L$. -/
theorem isProbabilityMeasure_optClippedMechanism_of_two_le {L d : ℕ} [NeZero d]
    {m : Fin L → ℕ} {U ε : ℝ} (hU : 0 ≤ U) (D : Dataset L d m) :
    MeasureTheory.IsProbabilityMeasure
      (laplaceDPMechanism U ε
        (clippedMeanEstimator (d := d) (optClippingParamsOfTwoLe m U ε d hU)) D) :=
  isProbabilityMeasure_laplaceDPMechanism U ε _ D

/-- User-level $\varepsilon$-differential privacy of the optimal $d = 1$ mechanism
`laplaceDPMechanism U ε (clippedMeanEstimator (d := 1) (optClippingParamsDimOne m U ε hU))`. -/
theorem isUserLevelDP_optClippedMechanism_dim_one {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) :
    IsUserLevelDP U
      (laplaceDPMechanism U ε
        (clippedMeanEstimator (d := 1) (optClippingParamsDimOne m U ε hU))) ε :=
  isUserLevelDP_clippedMeanEstimator_dim_one hε (optClippingParamsDimOne m U ε hU)

/-- User-level $\varepsilon$-differential privacy of the optimal $d \ge 2$ mechanism
`laplaceDPMechanism U ε (clippedMeanEstimator (d := d) (optClippingParamsOfTwoLe m U ε d hU))`.
-/
theorem isUserLevelDP_optClippedMechanism_of_two_le {L d : ℕ} [NeZero L] [NeZero d]
    {m : Fin L → ℕ} {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) :
    IsUserLevelDP U
      (laplaceDPMechanism U ε
        (clippedMeanEstimator (d := d) (optClippingParamsOfTwoLe m U ε d hU))) ε :=
  isUserLevelDP_clippedMeanEstimator_of_two_le hε (optClippingParamsOfTwoLe m U ε d hU)

/-! ### Small-$\varepsilon$ limits (`bounding.tex:241`) -/

/-- For $0 < \varepsilon < 2 / L$ in dimension $d = 1$, the worst-case bias error of
`optClippingParamsDimOne` equals $U / 2$. -/
theorem biasError_optClippingParamsDimOne_eq_of_lt {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 ≤ U) (hε : ε < 2 / (L : ℝ)) :
    biasError U (clippedMeanEstimator (d := 1) (optClippingParamsDimOne m U ε hU)) = U / 2 := by
  have hT : optThreshold m U ε 1 = 0 := optThreshold_eq_zero_of_lt m U (by simpa using hε)
  have htot_pos : (0 : ℝ) < (totalSamples m : ℝ) := Nat.cast_pos.mpr (totalSamples_pos hm)
  rw [biasError_clippedMeanEstimator_dim_one hU]
  have ha : ∀ l : Fin L, ∀ j : Fin (m l), (optClippingParamsDimOne m U ε hU).a l j = U / 2 := by
    intro l _
    have hm_pos : (0 : ℝ) < (m l : ℝ) := Nat.cast_pos.mpr (hm l)
    rw [optClippingParamsDimOne_a_apply, hT, sub_zero,
      max_eq_left (div_nonneg (mul_nonneg hU hm_pos.le) (by positivity))]
    field_simp [hm_pos.ne']
  have hb : ∀ l : Fin L, ∀ j : Fin (m l),
      U - (optClippingParamsDimOne m U ε hU).b l j = U / 2 := by
    intro l j
    linarith [optClippingParamsDimOne_symm m U ε hU l j, ha l j]
  simp_rw [ha, hb, max_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul, ← Nat.cast_sum, ← totalSamples_def]
  field_simp [htot_pos.ne']

/-- For $0 < \varepsilon < 2 / L$ in dimension $d = 1$, $T_\varepsilon = 0$, the optimal noise
error vanishes, and both `optimalWorstCaseErrorDimOne` and `worstCaseError` equal $U / 2$. -/
theorem optimalWorstCaseErrorDimOne_eq_of_lt {L : ℕ} [NeZero L] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε0 : 0 < ε)
    (hε : ε < 2 / (L : ℝ)) :
    optimalWorstCaseErrorDimOne m U ε = U / 2 := by
  have hT : optThreshold m U ε 1 = 0 := optThreshold_eq_zero_of_lt m U (by simpa using hε)
  rw [← worstCaseError_optClippingParamsDimOne_eq hm hU hε0, worstCaseError_def,
    biasError_optClippingParamsDimOne_eq_of_lt hm hU.le hε,
    noiseError_clippedMeanEstimator_dim_one hm hU hε0]
  have hdiff : ∀ l : Fin L,
      (∑ j : Fin (m l), ((optClippingParamsDimOne m U ε hU.le).b l j -
        (optClippingParamsDimOne m U ε hU.le).a l j)) = 0 := by
    intro l
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hm_pos : (0 : ℝ) < (m l : ℝ) := Nat.cast_pos.mpr (hm l)
    have ha : (optClippingParamsDimOne m U ε hU.le).a l j = U / 2 := by
      rw [optClippingParamsDimOne_a_apply, hT, sub_zero,
        max_eq_left (div_nonneg (mul_nonneg hU.le hm_pos.le) (by positivity))]
      field_simp [hm_pos.ne']
    linarith [optClippingParamsDimOne_symm m U ε hU.le l j, ha]
  simp_rw [hdiff]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin L ↦ (0 : ℝ)) = 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
    · exact Finset.le_sup' (fun _ : Fin L ↦ (0 : ℝ)) (Finset.mem_univ 0)
  rw [hsup, zero_div, add_zero]

/-- Right-hand limit as $\varepsilon \to 0^+$ in dimension $d = 1$:
$\lim_{\varepsilon \to 0^+} E^{\mathrm{OPT},(1)}(\varepsilon) = U / 2$. -/
theorem tendsto_optimalWorstCaseErrorDimOne {L : ℕ} [NeZero L] (m : Fin L → ℕ)
    (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U) :
    Filter.Tendsto (optimalWorstCaseErrorDimOne m U) (nhdsWithin 0 (Set.Ioi 0)) (nhds (U / 2)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 / (L : ℝ))] with ε hε
  exact (optimalWorstCaseErrorDimOne_eq_of_lt hm hU hε.1 hε.2).symm

/-- For $0 < \varepsilon < 2d / L$ in dimension $d \ge 2$, the worst-case bias error of
`optClippingParamsOfTwoLe` equals $U$. -/
theorem biasError_optClippingParamsOfTwoLe_eq_of_lt {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U)
    (hε : ε < 2 * (d : ℝ) / (L : ℝ)) :
    biasError U (clippedMeanEstimator (d := d) (optClippingParamsOfTwoLe m U ε d hU.le)) = U := by
  have hT : optThreshold m U ε d = 0 := optThreshold_eq_zero_of_lt m U hε
  have htot_pos : (0 : ℝ) < (totalSamples m : ℝ) := Nat.cast_pos.mpr (totalSamples_pos hm)
  rw [biasError_clippedMeanEstimator_of_two_le hd hU]
  have ha : ∀ l : Fin L, ∀ j : Fin (m l),
      (optClippingParamsOfTwoLe m U ε d hU.le).a l j = 0 :=
    optClippingParamsOfTwoLe_a_apply m U ε d hU.le
  have hb : ∀ l : Fin L, ∀ j : Fin (m l),
      (optClippingParamsOfTwoLe m U ε d hU.le).b l j = 0 := by
    intro l _
    rw [optClippingParamsOfTwoLe_b_apply, hT, zero_div, min_eq_left hU.le]
  simp_rw [ha, hb, sub_zero, max_eq_right hU.le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, ← totalSamples_def]
  field_simp [htot_pos.ne']

/-- For $0 < \varepsilon < 2d / L$ and $d \ge 2$, $T_\varepsilon = 0$, the optimal noise error
vanishes, and `optimalWorstCaseErrorOfTwoLe` equals $U$. -/
theorem optimalWorstCaseErrorOfTwoLe_eq_of_lt {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε0 : 0 < ε)
    (hε : ε < 2 * (d : ℝ) / (L : ℝ)) :
    optimalWorstCaseErrorOfTwoLe m U ε d = U := by
  have hT : optThreshold m U ε d = 0 := optThreshold_eq_zero_of_lt m U hε
  rw [← worstCaseError_optClippingParamsOfTwoLe_eq hd hm hU hε0, worstCaseError_def,
    biasError_optClippingParamsOfTwoLe_eq_of_lt hd hm hU hε,
    noiseError_clippedMeanEstimator_of_two_le hd hm hU hε0]
  have hb : ∀ l : Fin L,
      (∑ j : Fin (m l), (optClippingParamsOfTwoLe m U ε d hU.le).b l j) = 0 := by
    intro l
    refine Finset.sum_eq_zero fun _ _ ↦ ?_
    rw [optClippingParamsOfTwoLe_b_apply, hT, zero_div, min_eq_left hU.le]
  simp_rw [hb]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun _ : Fin L ↦ (0 : ℝ)) = 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl
    · exact Finset.le_sup' (fun _ : Fin L ↦ (0 : ℝ)) (Finset.mem_univ 0)
  rw [hsup, mul_zero, zero_div, add_zero]

/-- Right-hand limit as $\varepsilon \to 0^+$ for $d \ge 2$:
$\lim_{\varepsilon \to 0^+} E^{\mathrm{OPT},(d)}(\varepsilon) = U$. -/
theorem tendsto_optimalWorstCaseErrorOfTwoLe {L d : ℕ} [NeZero L] [NeZero d] (hd : 2 ≤ d)
    (m : Fin L → ℕ) (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U) :
    Filter.Tendsto (fun ε ↦ optimalWorstCaseErrorOfTwoLe m U ε d)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds U) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * (d : ℝ) / (L : ℝ))] with ε hε
  exact (optimalWorstCaseErrorOfTwoLe_eq_of_lt hd hm hU hε.1 hε.2).symm

/-! ### Hypercube $[0, U]^d$ coordinatewise clipping remark (`bounding.tex:243`) -/

/-- The set of bounded user-level datasets whose samples $\mathbf{x}_j^{(\ell)}$ take values in
the hypercube $[0, U]^d$. -/
def ValidCubeDataset (L d : ℕ) (m : Fin L → ℕ) (U : ℝ) : Set (Dataset L d m) :=
  {D | ∀ l : Fin L, ∀ j : Fin (m l), ∀ i : Fin d, D l j i ∈ Icc 0 U}

/-- Membership characterization for `ValidCubeDataset`. -/
@[simp, grind =]
lemma mem_validCubeDataset_iff {L d : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : Dataset L d m} :
    D ∈ ValidCubeDataset L d m U ↔
      ∀ l : Fin L, ∀ j : Fin (m l), ∀ i : Fin d, D l j i ∈ Icc 0 U := by
  unfold ValidCubeDataset; rfl

/-- For $U \ge 0$, the zero dataset belongs to `ValidCubeDataset L d m U`. -/
lemma zero_mem_validCubeDataset {L d : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U) :
    (0 : Dataset L d m) ∈ ValidCubeDataset L d m U :=
  fun _ _ _ ↦ ⟨le_rfl, hU⟩

/-- For $U \ge 0$, `ValidCubeDataset L d m U` is nonempty. -/
lemma validCubeDataset_nonempty {L d : ℕ} {m : Fin L → ℕ} {U : ℝ} (hU : 0 ≤ U) :
    (ValidCubeDataset L d m U).Nonempty :=
  ⟨0, zero_mem_validCubeDataset hU⟩

/-- In dimension $d = 1$, membership in the hypercube dataset set `ValidCubeDataset L 1 m U`
coincides with membership in the simplex dataset set `ValidDataset L 1 m U`. -/
lemma mem_validCubeDataset_dim_one_iff {L : ℕ} {m : Fin L → ℕ} {U : ℝ} {D : Dataset L 1 m} :
    D ∈ ValidCubeDataset L 1 m U ↔ D ∈ ValidDataset L 1 m U := by
  rw [mem_validCubeDataset_iff, mem_validDataset_iff]
  refine forall₂_congr fun l j ↦ ?_
  rw [mem_simplex_iff]
  simp only [Fin.forall_fin_one, Fin.sum_univ_one, mem_Icc]

/-- Coordinatewise interval-clipping sample-mean estimator on $[0, U]^d$, applying the scalar
interval projection $\Pi_{[a_j^{(\ell)}, b_j^{(\ell)}]}$ independently to each coordinate
$i \in [d]$. -/
noncomputable def cubeIntervalClipEstimator {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) (D : Dataset L d m) : Fin d → ℝ :=
  ((totalSamples m : ℝ)⁻¹) •
    ∑ l : Fin L, ∑ j : Fin (m l),
      fun i : Fin d ↦ intervalProj (P.a l j) (P.b l j) (D l j i)

/-- Unfolding formula for `cubeIntervalClipEstimator`. -/
lemma cubeIntervalClipEstimator_def {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) (D : Dataset L d m) :
    cubeIntervalClipEstimator P D =
      ((totalSamples m : ℝ)⁻¹) •
        ∑ l : Fin L, ∑ j : Fin (m l),
          fun i : Fin d ↦ intervalProj (P.a l j) (P.b l j) (D l j i) := by
  unfold cubeIntervalClipEstimator; rfl

/-- Coordinate evaluation of `cubeIntervalClipEstimator`. -/
@[simp]
lemma cubeIntervalClipEstimator_apply {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) (D : Dataset L d m) (i : Fin d) :
    cubeIntervalClipEstimator P D i =
      (∑ l : Fin L, ∑ j : Fin (m l), intervalProj (P.a l j) (P.b l j) (D l j i)) /
        (totalSamples m : ℝ) := by
  simp [cubeIntervalClipEstimator_def, div_eq_inv_mul]

/-- In dimension $d = 1$, `cubeIntervalClipEstimator P` agrees with
`clippedMeanEstimator (d := 1) P` on every valid dataset. -/
lemma cubeIntervalClipEstimator_dim_one_eq {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (P : ClippingParams L m U) {D : Dataset L 1 m} (hD : D ∈ ValidDataset L 1 m U) :
    cubeIntervalClipEstimator P D = clippedMeanEstimator (d := 1) P D := by
  rw [mem_validDataset_iff] at hD
  ext i
  fin_cases i
  simp only [Fin.zero_eta]
  rw [cubeIntervalClipEstimator_apply, clippedMeanEstimator_def, Pi.smul_apply, smul_eq_mul,
    div_eq_inv_mul]
  congr 1
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (canonicalAnnulusProj_dim_one_apply (P.a_nonneg l j) (P.a_le_b l j) (hD l j)).symm

/-- Worst-case bias error $\sup_{\mathcal{D} \in [0, U]^d} \lVert f(\mathcal{D}) -
\overline{f}(\mathcal{D})\rVert_1$ over hypercube datasets. -/
noncomputable def cubeBiasError {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  sSup ((fun D ↦ l1Norm (sampleMean m D - fBar D)) '' ValidCubeDataset L d m U)

/-- Unfolding formula for `cubeBiasError`. -/
lemma cubeBiasError_def {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    cubeBiasError U fBar =
      sSup ((fun D ↦ l1Norm (sampleMean m D - fBar D)) '' ValidCubeDataset L d m U) := by
  unfold cubeBiasError; rfl

/-- User-level $\ell_1$-sensitivity over hypercube datasets $\mathcal{D}_1, \mathcal{D}_2 \in
[0, U]^d$. -/
noncomputable def cubeUserLevelSensitivity {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ D₁ ∈ ValidCubeDataset L d m U, ∃ D₂ ∈ ValidCubeDataset L d m U,
    UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)}

/-- Unfolding formula for `cubeUserLevelSensitivity`. -/
lemma cubeUserLevelSensitivity_def {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) :
    cubeUserLevelSensitivity U g =
      sSup {r : ℝ | ∃ D₁ ∈ ValidCubeDataset L d m U, ∃ D₂ ∈ ValidCubeDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)} := by
  unfold cubeUserLevelSensitivity; rfl

/-- Expected $\ell_1$-norm of independent coordinatewise Laplace noise with per-coordinate scale
$\Delta_g / (d \varepsilon)$ on $[0, U]^d$. -/
noncomputable def cubeNoiseError {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  ∫ z : Fin d → ℝ,
    l1Norm z ∂laplaceVecMeasure 0 (cubeUserLevelSensitivity U fBar / ((d : ℝ) * ε))

/-- Unfolding formula for `cubeNoiseError`. -/
lemma cubeNoiseError_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    cubeNoiseError U ε fBar =
      ∫ z : Fin d → ℝ,
        l1Norm z ∂laplaceVecMeasure 0 (cubeUserLevelSensitivity U fBar / ((d : ℝ) * ε)) := by
  unfold cubeNoiseError; rfl

/-- Evaluation of `cubeNoiseError` for $d \ge 1$, $\Delta_g \ge 0$, and $\varepsilon > 0$. -/
theorem cubeNoiseError_eq {L d : ℕ} [NeZero d] {m : Fin L → ℕ} {U ε : ℝ}
    {fBar : Dataset L d m → (Fin d → ℝ)}
    (hΔ : 0 ≤ cubeUserLevelSensitivity U fBar) (hε : 0 < ε) :
    cubeNoiseError U ε fBar = cubeUserLevelSensitivity U fBar / ε := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hdε : 0 < (d : ℝ) * ε := mul_pos hd hε
  rw [cubeNoiseError_def, integral_l1Norm_laplaceVecMeasure (div_nonneg hΔ hdε.le)]
  field_simp [hd.ne', hε.ne']

/-- Total worst-case estimation error over the hypercube $[0, U]^d$ under independent
coordinatewise $1$-dimensional clipping and Laplace noise addition. -/
noncomputable def cubeWorstCaseError {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  cubeBiasError U fBar + cubeNoiseError U ε fBar

/-- Unfolding formula for `cubeWorstCaseError`. -/
lemma cubeWorstCaseError_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    cubeWorstCaseError U ε fBar = cubeBiasError U fBar + cubeNoiseError U ε fBar := by
  unfold cubeWorstCaseError; rfl

/-- Exact worst-case bias error of `cubeIntervalClipEstimator P` over $[0, U]^d$: it equals
$d \cdot \beta^{(1)}(\overline{f})$. -/
theorem cubeBiasError_cubeIntervalClipEstimator {L d : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (P : ClippingParams L m U) :
    cubeBiasError U (cubeIntervalClipEstimator (d := d) P) =
      (d : ℝ) * biasError U (clippedMeanEstimator (d := 1) P) := by
  rw [biasError_clippedMeanEstimator_dim_one hU P]
  have hden : |((totalSamples m : ℝ))| = (totalSamples m : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  have hpoint : ∀ D ∈ ValidCubeDataset L d m U,
      l1Norm (sampleMean m D - cubeIntervalClipEstimator P D) =
        (∑ i : Fin d, |∑ l : Fin L, ∑ j : Fin (m l),
          (D l j i - intervalProj (P.a l j) (P.b l j) (D l j i))|) / (totalSamples m : ℝ) := by
    intro D _
    rw [l1Norm_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.sub_apply, sampleMean_apply, cubeIntervalClipEstimator_apply, ← sub_div, abs_div, hden,
      ← Finset.sum_sub_distrib]
    congr 2
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  have hpoint_le : ∀ {D : Dataset L d m}, D ∈ ValidCubeDataset L d m U →
      l1Norm (sampleMean m D - cubeIntervalClipEstimator (d := d) P D) ≤
        (d : ℝ) * (max (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
          (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ)) := by
    intro D hD
    rw [hpoint D hD, ← mul_div_assoc]
    rw [mem_validCubeDataset_iff] at hD
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (totalSamples m))
    calc
      ∑ i : Fin d, |∑ l : Fin L, ∑ j : Fin (m l),
          (D l j i - intervalProj (P.a l j) (P.b l j) (D l j i))|
        ≤ ∑ _i : Fin d, max (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
            (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hmem :
              (∑ l : Fin L, ∑ j : Fin (m l),
                (D l j i - intervalProj (P.a l j) (P.b l j) (D l j i))) ∈
              Icc (-(∑ l : Fin L, ∑ j : Fin (m l), P.a l j))
                  (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) := by
            rw [mem_Icc, ← Finset.sum_neg_distrib]
            refine ⟨Finset.sum_le_sum fun l _ ↦ ?_, Finset.sum_le_sum fun l _ ↦
              Finset.sum_le_sum fun j _ ↦
                (sub_intervalProj_mem_Icc (P.a_nonneg l j) (P.a_le_b l j) (P.b_le_U l j)
                  (hD l j i)).2⟩
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_le_sum fun j _ ↦
              (sub_intervalProj_mem_Icc (P.a_nonneg l j) (P.a_le_b l j) (P.b_le_U l j)
                (hD l j i)).1
          rw [abs_le]
          exact ⟨by linarith [le_max_left (∑ l, ∑ j, P.a l j) (∑ l, ∑ j, (U - P.b l j)), hmem.1],
            by linarith [le_max_right (∑ l, ∑ j, P.a l j) (∑ l, ∑ j, (U - P.b l j)), hmem.2]⟩
      _ = (d : ℝ) * max (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
            (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBdd :
      BddAbove ((fun D ↦ l1Norm (sampleMean m D - cubeIntervalClipEstimator (d := d) P D)) ''
        ValidCubeDataset L d m U) := by
    refine ⟨(d : ℝ) * (max (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
        (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ)), ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    exact hpoint_le hD
  apply le_antisymm
  · rw [cubeBiasError_def]
    refine csSup_le ((validCubeDataset_nonempty hU).image _) ?_
    rintro _ ⟨D, hD, rfl⟩
    exact hpoint_le hD
  · rw [← mul_div_assoc]
    rcases max_cases (∑ l : Fin L, ∑ j : Fin (m l), P.a l j)
        (∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax]
      let D0 : Dataset L d m := 0
      have hD0 : D0 ∈ ValidCubeDataset L d m U := zero_mem_validCubeDataset hU
      have hval0 :
          l1Norm (sampleMean m D0 - cubeIntervalClipEstimator P D0) =
            ((d : ℝ) * ∑ l : Fin L, ∑ j : Fin (m l), P.a l j) / (totalSamples m : ℝ) := by
        rw [hpoint D0 hD0]
        congr 1
        have hcoord : ∀ i : Fin d,
            |∑ l : Fin L, ∑ j : Fin (m l),
              ((D0 l j i : ℝ) - intervalProj (P.a l j) (P.b l j) (D0 l j i))| =
            ∑ l : Fin L, ∑ j : Fin (m l), P.a l j := by
          intro i
          have hsum0 :
              (∑ l : Fin L, ∑ j : Fin (m l),
                ((D0 l j i : ℝ) - intervalProj (P.a l j) (P.b l j) (D0 l j i))) =
              -(∑ l : Fin L, ∑ j : Fin (m l), P.a l j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            change (0 : ℝ) - intervalProj (P.a l j) (P.b l j) 0 = -P.a l j
            rw [intervalProj_of_le_left (P.a_le_b l j) (P.a_nonneg l j), zero_sub]
          rw [hsum0, abs_neg,
            abs_of_nonneg (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ P.a_nonneg l j)]
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hval0, cubeBiasError_def]
      exact le_csSup hBdd ⟨D0, hD0, rfl⟩
    · rw [hmax]
      let DU : Dataset L d m := fun _ _ _ ↦ U
      have hDU : DU ∈ ValidCubeDataset L d m U := fun _ _ _ ↦ ⟨hU, le_rfl⟩
      have hvalU :
          l1Norm (sampleMean m DU - cubeIntervalClipEstimator P DU) =
            ((d : ℝ) * ∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j)) / (totalSamples m : ℝ) := by
        rw [hpoint DU hDU]
        congr 1
        have hcoord : ∀ i : Fin d,
            |∑ l : Fin L, ∑ j : Fin (m l),
              ((DU l j i : ℝ) - intervalProj (P.a l j) (P.b l j) (DU l j i))| =
            ∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j) := by
          intro i
          have hsumU :
              (∑ l : Fin L, ∑ j : Fin (m l),
                ((DU l j i : ℝ) - intervalProj (P.a l j) (P.b l j) (DU l j i))) =
              ∑ l : Fin L, ∑ j : Fin (m l), (U - P.b l j) := by
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            change U - intervalProj (P.a l j) (P.b l j) U = U - P.b l j
            rw [intervalProj_of_right_le (P.b_le_U l j)]
          rw [hsumU, abs_of_nonneg
            (Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.b_le_U l j))]
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hvalU, cubeBiasError_def]
      exact le_csSup hBdd ⟨DU, hDU, rfl⟩

private lemma l1Norm_cubeIntervalClipEstimator_sub_le {L d : ℕ} [NeZero L] {m : Fin L → ℕ}
    {U : ℝ} (P : ClippingParams L m U) {D₁ D₂ : Dataset L d m}
    (hNbr : UserLevelNeighbours D₁ D₂) :
    l1Norm (cubeIntervalClipEstimator P D₁ - cubeIntervalClipEstimator P D₂) ≤
      ((d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
        ∑ j : Fin (m l), (P.b l j - P.a l j)) / (totalSamples m : ℝ) := by
  rw [userLevelNeighbours_def] at hNbr
  rcases hNbr with ⟨l₀, _, hEq⟩
  have hsub :
      cubeIntervalClipEstimator P D₁ - cubeIntervalClipEstimator P D₂ =
        ((totalSamples m : ℝ)⁻¹) •
          ∑ j : Fin (m l₀),
            ((fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j i)) -
             (fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j i))) := by
    rw [cubeIntervalClipEstimator_def, cubeIntervalClipEstimator_def, ← smul_sub,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single l₀]
    · rw [← Finset.sum_sub_distrib]
    · intro l _ hl
      rw [hEq l hl, sub_self]
    · simp
  rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m))),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m)))
  calc
    l1Norm (∑ j : Fin (m l₀),
        ((fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j i)) -
         (fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j i))))
      ≤ ∑ j : Fin (m l₀),
          l1Norm ((fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j i)) -
                  (fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j i))) :=
      l1Norm_sum_le Finset.univ _
    _ ≤ ∑ j : Fin (m l₀), (d : ℝ) * (P.b l₀ j - P.a l₀ j) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [l1Norm_def]
      calc
        ∑ i : Fin d, |intervalProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j i) -
            intervalProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j i)|
          ≤ ∑ _i : Fin d, (P.b l₀ j - P.a l₀ j) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := intervalProj_mem_Icc (P.a_le_b l₀ j) (D₁ l₀ j i)
            have h2 := intervalProj_mem_Icc (P.a_le_b l₀ j) (D₂ l₀ j i)
            rw [abs_le]
            exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        _ = (d : ℝ) * (P.b l₀ j - P.a l₀ j) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (d : ℝ) * ∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j) := by rw [← Finset.mul_sum]
    _ ≤ (d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
          ∑ j : Fin (m l), (P.b l j - P.a l j) :=
      mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
          (Finset.mem_univ l₀))
        (Nat.cast_nonneg d)

private lemma bddAbove_cubeSensitivity_cubeIntervalClipEstimator {L d : ℕ} [NeZero L]
    {m : Fin L → ℕ} {U : ℝ} (P : ClippingParams L m U) :
    BddAbove {r : ℝ | ∃ D₁ ∈ ValidCubeDataset L d m U, ∃ D₂ ∈ ValidCubeDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧
        r = l1Norm (cubeIntervalClipEstimator P D₁ - cubeIntervalClipEstimator P D₂)} := by
  refine ⟨((d : ℝ) * Finset.univ.sup' Finset.univ_nonempty fun l : Fin L ↦
    ∑ j : Fin (m l), (P.b l j - P.a l j)) / (totalSamples m : ℝ), ?_⟩
  rintro _ ⟨D₁, _, D₂, _, hNbr, rfl⟩
  exact l1Norm_cubeIntervalClipEstimator_sub_le P hNbr

/-- Exact user-level $\ell_1$-sensitivity of `cubeIntervalClipEstimator P` over $[0, U]^d$:
it equals $d \cdot \Delta_{\overline{f}}^{(1)}$. -/
theorem cubeUserLevelSensitivity_cubeIntervalClipEstimator {L d : ℕ} [NeZero L] [NeZero d]
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U : ℝ} (hU : 0 < U)
    (P : ClippingParams L m U) :
    cubeUserLevelSensitivity U (cubeIntervalClipEstimator (d := d) P) =
      (d : ℝ) * userLevelSensitivity U (clippedMeanEstimator (d := 1) P) := by
  classical
  rw [userLevelSensitivity_clippedMeanEstimator_dim_one hm hU P]
  have hBdd := bddAbove_cubeSensitivity_cubeIntervalClipEstimator (d := d) P
  have hNonempty :
      {r : ℝ | ∃ D₁ ∈ ValidCubeDataset L d m U, ∃ D₂ ∈ ValidCubeDataset L d m U,
        UserLevelNeighbours D₁ D₂ ∧
          r = l1Norm
            (cubeIntervalClipEstimator P D₁ - cubeIntervalClipEstimator P D₂)}.Nonempty := by
    let D₁ : Dataset L d m := 0
    let u : Fin (m 0) → (Fin d → ℝ) := fun _ _ ↦ U
    let D₂ : Dataset L d m := Function.update D₁ 0 u
    have hne : D₁ 0 ≠ u := by
      intro hEq
      have h0 : D₁ 0 ⟨0, hm 0⟩ 0 = u ⟨0, hm 0⟩ 0 := by rw [hEq]
      change (0 : ℝ) = U at h0
      linarith
    have hD₁ : D₁ ∈ ValidCubeDataset L d m U := zero_mem_validCubeDataset hU.le
    have hD₂ : D₂ ∈ ValidCubeDataset L d m U := by
      rw [mem_validCubeDataset_iff]
      intro l j i
      dsimp only [D₂]
      by_cases hl : l = 0
      · subst hl; rw [Function.update_self]; exact ⟨hU.le, le_rfl⟩
      · rw [Function.update_of_ne hl]; exact ⟨le_rfl, hU.le⟩
    exact ⟨_, D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ 0 u hne, rfl⟩
  apply le_antisymm
  · rw [cubeUserLevelSensitivity_def]
    refine csSup_le hNonempty ?_
    rintro _ ⟨_, _, _, _, hNbr, rfl⟩
    rw [← mul_div_assoc]
    exact l1Norm_cubeIntervalClipEstimator_sub_le P hNbr
  · rw [← mul_div_assoc]
    obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
    rw [hl₀]
    let D₁ : Dataset L d m := 0
    let u : Fin (m l₀) → (Fin d → ℝ) := fun _ _ ↦ U
    let D₂ : Dataset L d m := Function.update D₁ l₀ u
    have hne : D₁ l₀ ≠ u := by
      intro hEq
      have h0 : D₁ l₀ ⟨0, hm l₀⟩ 0 = u ⟨0, hm l₀⟩ 0 := by rw [hEq]
      change (0 : ℝ) = U at h0
      linarith
    have hD₁ : D₁ ∈ ValidCubeDataset L d m U := zero_mem_validCubeDataset hU.le
    have hD₂ : D₂ ∈ ValidCubeDataset L d m U := by
      rw [mem_validCubeDataset_iff]
      intro l j i
      dsimp only [D₂]
      by_cases hl : l = l₀
      · subst hl; rw [Function.update_self]; exact ⟨hU.le, le_rfl⟩
      · rw [Function.update_of_ne hl]; exact ⟨le_rfl, hU.le⟩
    have hval :
        l1Norm (cubeIntervalClipEstimator P D₁ - cubeIntervalClipEstimator P D₂) =
          ((d : ℝ) * ∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j)) / (totalSamples m : ℝ) := by
      have hsub :
          cubeIntervalClipEstimator P D₁ - cubeIntervalClipEstimator P D₂ =
            ((totalSamples m : ℝ)⁻¹) •
              ∑ j : Fin (m l₀),
                ((fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j i)) -
                 (fun i : Fin d ↦ intervalProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j i))) := by
        rw [cubeIntervalClipEstimator_def, cubeIntervalClipEstimator_def, ← smul_sub,
          ← Finset.sum_sub_distrib]
        congr 1
        rw [Finset.sum_eq_single l₀]
        · rw [← Finset.sum_sub_distrib]
        · intro l _ hl
          dsimp only [D₂]; rw [Function.update_of_ne hl, sub_self]
        · simp
      rw [hsub, l1Norm_smul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (totalSamples m))),
        div_eq_inv_mul]
      congr 1
      rw [l1Norm_def]
      have hcoord : ∀ i : Fin d,
          |∑ j : Fin (m l₀),
            (intervalProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j i) -
             intervalProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j i))| =
          ∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j) := by
        intro i
        have hsum :
            (∑ j : Fin (m l₀),
              (intervalProj (P.a l₀ j) (P.b l₀ j) (D₁ l₀ j i) -
               intervalProj (P.a l₀ j) (P.b l₀ j) (D₂ l₀ j i))) =
            -(∑ j : Fin (m l₀), (P.b l₀ j - P.a l₀ j)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [D₁, D₂, u]
          rw [Function.update_self]
          change intervalProj (P.a l₀ j) (P.b l₀ j) 0 -
            intervalProj (P.a l₀ j) (P.b l₀ j) U = -(P.b l₀ j - P.a l₀ j)
          rw [intervalProj_of_le_left (P.a_le_b l₀ j) (P.a_nonneg l₀ j),
            intervalProj_of_right_le (P.b_le_U l₀ j)]
          ring
        rw [hsum, abs_neg,
          abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b l₀ j))]
      simp only [Finset.sum_apply, Pi.sub_apply]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hval, cubeUserLevelSensitivity_def]
    exact le_csSup hBdd ⟨D₁, hD₁, D₂, hD₂, userLevelNeighbours_update D₁ l₀ u hne, rfl⟩

/-- For any clipping parameters `P`, applying `cubeIntervalClipEstimator P` coordinatewise on
$[0, U]^d$ yields worst-case error $d \cdot E_{\overline{f}}^{(1)}$. -/
theorem cubeWorstCaseError_cubeIntervalClipEstimator {L d : ℕ} [NeZero L] [NeZero d]
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    cubeWorstCaseError U ε (cubeIntervalClipEstimator (d := d) P) =
      (d : ℝ) * worstCaseError U ε (clippedMeanEstimator (d := 1) P) := by
  have hsens1_nonneg : 0 ≤ userLevelSensitivity U (clippedMeanEstimator (d := 1) P) := by
    rw [userLevelSensitivity_clippedMeanEstimator_dim_one hm hU P]
    refine div_nonneg ?_ (Nat.cast_nonneg (totalSamples m))
    have h0 : 0 ≤ ∑ j : Fin (m 0), (P.b 0 j - P.a 0 j) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b 0 j)
    exact h0.trans (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
      (Finset.mem_univ 0))
  have hsens_cube := cubeUserLevelSensitivity_cubeIntervalClipEstimator (d := d) hm hU P
  have hsens_cube_nonneg :
      0 ≤ cubeUserLevelSensitivity U (cubeIntervalClipEstimator (d := d) P) := by
    rw [hsens_cube]
    exact mul_nonneg (Nat.cast_nonneg d) hsens1_nonneg
  rw [cubeWorstCaseError_def, worstCaseError_def,
    cubeBiasError_cubeIntervalClipEstimator hU.le P,
    cubeNoiseError_eq hsens_cube_nonneg hε, hsens_cube,
    noiseError_eq hsens1_nonneg hε, Nat.cast_one, one_mul, mul_div_assoc, ← mul_add]

/-- **Hypercube $[0, U]^d$ remark (`bounding.tex:243`)**: applying the $1$-dimensional optimal
clipping strategy `optClippingParamsDimOne` independently to each coordinate of samples in
$[0, U]^d$ yields total worst-case error $d \cdot E^{\mathrm{OPT},(1)}(\varepsilon)$. -/
theorem cubeWorstCaseError_optDimOne_eq {L d : ℕ} [NeZero L] [NeZero d] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    cubeWorstCaseError U ε
        (cubeIntervalClipEstimator (d := d) (optClippingParamsDimOne m U ε hU.le)) =
      (d : ℝ) * optimalWorstCaseErrorDimOne m U ε := by
  rw [cubeWorstCaseError_cubeIntervalClipEstimator hm hU hε,
    worstCaseError_optClippingParamsDimOne_eq hm hU hε]

/-- Coordinatewise optimality on $[0, U]^d$ at per-coordinate budget $\varepsilon$:
`optClippingParamsDimOne m U ε` minimizes `cubeWorstCaseError U ε` over all `ClippingParams`. -/
theorem cubeWorstCaseError_optDimOne_le {L d : ℕ} [NeZero L] [NeZero d] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    cubeWorstCaseError U ε
        (cubeIntervalClipEstimator (d := d) (optClippingParamsDimOne m U ε hU.le)) ≤
      cubeWorstCaseError U ε (cubeIntervalClipEstimator (d := d) P) := by
  rw [cubeWorstCaseError_cubeIntervalClipEstimator hm hU hε,
    cubeWorstCaseError_cubeIntervalClipEstimator hm hU hε]
  exact mul_le_mul_of_nonneg_left (optimalClipping_dim_one hm hU hε P) (Nat.cast_nonneg d)

/-- User-level $\varepsilon$-differential privacy over hypercube datasets in
`ValidCubeDataset L d m U`. -/
def IsCubeUserLevelDP {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (M : Dataset L d m → MeasureTheory.Measure (Fin d → ℝ)) (ε : ℝ) : Prop :=
  ∀ D₁ ∈ ValidCubeDataset L d m U, ∀ D₂ ∈ ValidCubeDataset L d m U,
    UserLevelNeighbours D₁ D₂ →
      ∀ Y : Set (Fin d → ℝ), MeasurableSet Y →
        (M D₁).real Y ≤ Real.exp ε * (M D₂).real Y

/-- Unfolding formula for `IsCubeUserLevelDP`. -/
lemma isCubeUserLevelDP_def {L d : ℕ} {m : Fin L → ℕ} (U : ℝ)
    (M : Dataset L d m → MeasureTheory.Measure (Fin d → ℝ)) (ε : ℝ) :
    IsCubeUserLevelDP U M ε =
      (∀ D₁ ∈ ValidCubeDataset L d m U, ∀ D₂ ∈ ValidCubeDataset L d m U,
        UserLevelNeighbours D₁ D₂ →
          ∀ Y : Set (Fin d → ℝ), MeasurableSet Y →
            (M D₁).real Y ≤ Real.exp ε * (M D₂).real Y) := by
  unfold IsCubeUserLevelDP; rfl

/-- Vector Laplace mechanism on $[0, U]^d$ with scale `cubeUserLevelSensitivity U g / ε`
achieving overall user-level $\varepsilon$-DP on `ValidCubeDataset L d m U`. -/
noncomputable def cubeLaplaceDPMechanism {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) (D : Dataset L d m) :
    MeasureTheory.Measure (Fin d → ℝ) :=
  laplaceVecMeasure (g D) (cubeUserLevelSensitivity U g / ε)

/-- Unfolding formula for `cubeLaplaceDPMechanism`. -/
lemma cubeLaplaceDPMechanism_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) (D : Dataset L d m) :
    cubeLaplaceDPMechanism U ε g D =
      laplaceVecMeasure (g D) (cubeUserLevelSensitivity U g / ε) := by
  unfold cubeLaplaceDPMechanism; rfl

/-- `cubeLaplaceDPMechanism U ε g D` is always a probability measure on $\mathbb{R}^d$. -/
theorem isProbabilityMeasure_cubeLaplaceDPMechanism {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (g : Dataset L d m → (Fin d → ℝ)) (D : Dataset L d m) :
    MeasureTheory.IsProbabilityMeasure (cubeLaplaceDPMechanism U ε g D) :=
  isProbabilityMeasure_laplaceVecMeasure (g D) (cubeUserLevelSensitivity U g / ε)

/-- Overall user-level $\varepsilon$-DP of `cubeLaplaceDPMechanism` on `ValidCubeDataset`. -/
theorem isCubeUserLevelDP_cubeLaplaceDPMechanism {L d : ℕ} {m : Fin L → ℕ} {U ε : ℝ}
    {g : Dataset L d m → (Fin d → ℝ)}
    (hBdd : BddAbove {r : ℝ | ∃ D₁ ∈ ValidCubeDataset L d m U, ∃ D₂ ∈ ValidCubeDataset L d m U,
      UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)})
    (hε : 0 < ε) :
    IsCubeUserLevelDP U (cubeLaplaceDPMechanism U ε g) ε := by
  have hΔ_nonneg : 0 ≤ cubeUserLevelSensitivity U g := by
    rw [cubeUserLevelSensitivity_def]
    rcases Set.eq_empty_or_nonempty
        {r : ℝ | ∃ D₁ ∈ ValidCubeDataset L d m U, ∃ D₂ ∈ ValidCubeDataset L d m U,
          UserLevelNeighbours D₁ D₂ ∧ r = l1Norm (g D₁ - g D₂)} with hemp | hne
    · rw [hemp, Real.sSup_empty]
    · rcases hne with ⟨_, D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
      exact (l1Norm_nonneg _).trans (le_csSup hBdd ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩)
  rcases eq_or_lt_of_le hΔ_nonneg with h0 | hpos
  · intro D₁ hD₁ D₂ hD₂ hNbr Y _
    have hle : l1Norm (g D₁ - g D₂) ≤ 0 := by
      rw [h0, cubeUserLevelSensitivity_def]
      exact le_csSup hBdd ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
    have heq : g D₁ = g D₂ :=
      sub_eq_zero.mp ((l1Norm_eq_zero_iff (g D₁ - g D₂)).mp (le_antisymm hle (l1Norm_nonneg _)))
    rw [cubeLaplaceDPMechanism_def, cubeLaplaceDPMechanism_def, heq]
    exact le_mul_of_one_le_left MeasureTheory.measureReal_nonneg (Real.one_le_exp hε.le)
  · intro D₁ hD₁ D₂ hD₂ hNbr Y hY
    have hb : 0 < cubeUserLevelSensitivity U g / ε := div_pos hpos hε
    have hle : (∑ i : Fin d, |g D₁ i - g D₂ i|) / (cubeUserLevelSensitivity U g / ε) ≤ ε := by
      rw [div_le_iff₀ hb]
      have hsens : ∑ i : Fin d, |g D₁ i - g D₂ i| ≤ cubeUserLevelSensitivity U g := by
        have h1 : l1Norm (g D₁ - g D₂) ≤ cubeUserLevelSensitivity U g := by
          rw [cubeUserLevelSensitivity_def]
          exact le_csSup hBdd ⟨D₁, hD₁, D₂, hD₂, hNbr, rfl⟩
        simpa [l1Norm_def] using h1
      calc
        ∑ i : Fin d, |g D₁ i - g D₂ i| ≤ cubeUserLevelSensitivity U g := hsens
        _ = ε * (cubeUserLevelSensitivity U g / ε) := by field_simp [hε.ne']
    rw [cubeLaplaceDPMechanism_def, cubeLaplaceDPMechanism_def,
      laplaceVecMeasure_of_pos _ hb, laplaceVecMeasure_of_pos _ hb]
    have hInd :=
      (InformationTheory.isApproxIndistinguishable_laplacePiMeasure hb (g D₁) (g D₂)).mono
        hle le_rfl
    simpa [add_zero] using (hInd.approxIndistinguishableReal hY).1

/-- Overall user-level $\varepsilon$-differential privacy of `cubeLaplaceDPMechanism U ε
(cubeIntervalClipEstimator (d := d) P)` on `ValidCubeDataset L d m U` for any `P`. -/
theorem isCubeUserLevelDP_cubeIntervalClipEstimator {L d : ℕ} [NeZero L]
    {m : Fin L → ℕ} {U ε : ℝ} (hε : 0 < ε) (P : ClippingParams L m U) :
    IsCubeUserLevelDP U
      (cubeLaplaceDPMechanism U ε (cubeIntervalClipEstimator (d := d) P)) ε :=
  isCubeUserLevelDP_cubeLaplaceDPMechanism
    (bddAbove_cubeSensitivity_cubeIntervalClipEstimator P) hε

/-- Overall user-level $\varepsilon$-differential privacy of the optimal coordinatewise clipping
mechanism on $[0, U]^d$ using per-coordinate budget $\varepsilon / d$. -/
theorem isCubeUserLevelDP_optCubeMechanism {L d : ℕ} [NeZero L]
    {m : Fin L → ℕ} {U ε : ℝ} (hU : 0 ≤ U) (hε : 0 < ε) :
    IsCubeUserLevelDP U
      (cubeLaplaceDPMechanism U ε
        (cubeIntervalClipEstimator (d := d)
          (optClippingParamsDimOne m U (ε / (d : ℝ)) hU))) ε :=
  isCubeUserLevelDP_cubeIntervalClipEstimator hε _

/-- Expected $\ell_1$-norm of Laplace noise with scale `cubeUserLevelSensitivity U fBar / ε`
for overall user-level $\varepsilon$-DP on $[0, U]^d$. -/
noncomputable def cubeDPNoiseError {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  ∫ z : Fin d → ℝ,
    l1Norm z ∂laplaceVecMeasure 0 (cubeUserLevelSensitivity U fBar / ε)

/-- Unfolding formula for `cubeDPNoiseError`. -/
lemma cubeDPNoiseError_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    cubeDPNoiseError U ε fBar =
      ∫ z : Fin d → ℝ,
        l1Norm z ∂laplaceVecMeasure 0 (cubeUserLevelSensitivity U fBar / ε) := by
  unfold cubeDPNoiseError; rfl

/-- Total worst-case estimation error over $[0, U]^d$ under overall user-level $\varepsilon$-DP. -/
noncomputable def cubeDPWorstCaseError {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) : ℝ :=
  cubeBiasError U fBar + cubeDPNoiseError U ε fBar

/-- Unfolding formula for `cubeDPWorstCaseError`. -/
lemma cubeDPWorstCaseError_def {L d : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (fBar : Dataset L d m → (Fin d → ℝ)) :
    cubeDPWorstCaseError U ε fBar = cubeBiasError U fBar + cubeDPNoiseError U ε fBar := by
  unfold cubeDPWorstCaseError; rfl

/-- Under overall user-level $\varepsilon$-DP on $[0, U]^d$, `cubeIntervalClipEstimator P` has
worst-case error $d \cdot E_{\overline{f}}^{(1)}(\varepsilon / d)$. -/
theorem cubeDPWorstCaseError_cubeIntervalClipEstimator {L d : ℕ} [NeZero L] [NeZero d]
    {m : Fin L → ℕ} (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    cubeDPWorstCaseError U ε (cubeIntervalClipEstimator (d := d) P) =
      (d : ℝ) * worstCaseError U (ε / (d : ℝ)) (clippedMeanEstimator (d := 1) P) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hεd : 0 < ε / (d : ℝ) := div_pos hε hd
  have hsens1_nonneg : 0 ≤ userLevelSensitivity U (clippedMeanEstimator (d := 1) P) := by
    rw [userLevelSensitivity_clippedMeanEstimator_dim_one hm hU P]
    refine div_nonneg ?_ (Nat.cast_nonneg (totalSamples m))
    have h0 : 0 ≤ ∑ j : Fin (m 0), (P.b 0 j - P.a 0 j) :=
      Finset.sum_nonneg fun j _ ↦ sub_nonneg.mpr (P.a_le_b 0 j)
    exact h0.trans (Finset.le_sup' (fun l : Fin L ↦ ∑ j : Fin (m l), (P.b l j - P.a l j))
      (Finset.mem_univ 0))
  have hsens_cube := cubeUserLevelSensitivity_cubeIntervalClipEstimator (d := d) hm hU P
  have hsens_cube_nonneg :
      0 ≤ cubeUserLevelSensitivity U (cubeIntervalClipEstimator (d := d) P) := by
    rw [hsens_cube]
    exact mul_nonneg (Nat.cast_nonneg d) hsens1_nonneg
  rw [cubeDPWorstCaseError_def, worstCaseError_def,
    cubeBiasError_cubeIntervalClipEstimator hU.le P, cubeDPNoiseError_def,
    integral_l1Norm_laplaceVecMeasure (div_nonneg hsens_cube_nonneg hε.le),
    hsens_cube, noiseError_eq hsens1_nonneg hεd, Nat.cast_one, one_mul]
  field_simp [hd.ne', hε.ne']

/-- Exact overall user-level $\varepsilon$-DP worst-case error on $[0, U]^d$ using per-coordinate
budget $\varepsilon / d$: $d \cdot E^{\mathrm{OPT},(1)}(\varepsilon / d)$. -/
theorem cubeDPWorstCaseError_optDimOne_eq {L d : ℕ} [NeZero L] [NeZero d] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    cubeDPWorstCaseError U ε
        (cubeIntervalClipEstimator (d := d) (optClippingParamsDimOne m U (ε / (d : ℝ)) hU.le)) =
      (d : ℝ) * optimalWorstCaseErrorDimOne m U (ε / (d : ℝ)) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [cubeDPWorstCaseError_cubeIntervalClipEstimator hm hU hε,
    worstCaseError_optClippingParamsDimOne_eq hm hU (div_pos hε hd)]

/-- Optimality of `optClippingParamsDimOne m U (ε / d)` under overall user-level $\varepsilon$-DP
on $[0, U]^d$ over all coordinatewise interval clipping strategies `P : ClippingParams L m U`. -/
theorem cubeDPWorstCaseError_optDimOne_le {L d : ℕ} [NeZero L] [NeZero d] {m : Fin L → ℕ}
    (hm : ∀ l : Fin L, 0 < m l) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε)
    (P : ClippingParams L m U) :
    cubeDPWorstCaseError U ε
        (cubeIntervalClipEstimator (d := d) (optClippingParamsDimOne m U (ε / (d : ℝ)) hU.le)) ≤
      cubeDPWorstCaseError U ε (cubeIntervalClipEstimator (d := d) P) := by
  have hd : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [cubeDPWorstCaseError_cubeIntervalClipEstimator hm hU hε,
    cubeDPWorstCaseError_cubeIntervalClipEstimator hm hU hε]
  exact mul_le_mul_of_nonneg_left (optimalClipping_dim_one hm hU (div_pos hε hd) P)
    (Nat.cast_nonneg d)

end Papers.arxiv_2502_04749
