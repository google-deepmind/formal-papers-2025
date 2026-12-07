module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03922.TwoEdgeBounds


/-!
# Counterexample to the General-$l$ Lower Bound of Theorem `thm:bounds`

This module provides a compiling counterexample on the genuine two-edge percolation carrier showing
that the general-$l$ lower bound claimed in Theorem `thm:bounds` of Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Section 1, line 222) fails when $l \ge 2$ and $l \nmid (k - l)$, specifically
at $(d, l, k) = (2, 2, 3)$ and $p = 1/8$.

## Main declarations

- `Papers.arxiv_2510_03922.thm_bounds_lower_counterexample`: proof that at $(d, l, k) =
  (2, 2, 3)$ and $p = 1/8 \in [0, 1/4]$, $q_c(1/8) \le 19/300 < 4/63$.

## Source correspondence

- `multirange251208.tex`, Theorem `thm:bounds` (Section 1,
  line 222) and Section 2.2 (lines 560–575, 617–628).

## Formalization Notes

- For $l \ge 2$ and $l \nmid (k - l)$, Section 2.2 (line 566) asserts that a chain of length-$l$
  edges reaches depth $i - l$ from depth $i - k$, which is impossible unless $l \mid (k - l)$.
  At $(d, l, k) = (2, 2, 3)$ and $p = 1/8$, the Perron root of $Q(1/8, 19/300)$ strictly exceeds
  $1/2$, giving $q_c(1/8) \le 19/300 < 4/63$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

section Theorem2Counterexample

/-- **Counterexample to the general-$l$ lower bound in Theorem `thm:bounds` of `arXiv:2510.03922`**:
At $(d, l, k) = (2, 2, 3)$ and $p = 1/8 \in [0, 1/4]$, Theorem `thm:bounds` claims
$\frac{1 - p d^l}{d^k (1 - p^{k - l + 1})} = \frac{4}{63} \le q_c(1/8)$, whereas
$\rho_Q(1/8, 19/300) > 1/2$, so $\theta(1/8, 19/300) > 0$ and
$$q_c(1/8) \le \frac{19}{300} < \frac{4}{63}.$$ -/
theorem thm_bounds_lower_counterexample :
    let p : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
    (p : ℝ) ≤ 1 / (2 : ℝ) ^ 2 ∧
      qc 2 2 3 p < (1 - (p : ℝ) * (2 : ℝ) ^ 2) / ((2 : ℝ) ^ 3 * (1 - (p : ℝ) ^ (3 - 2 + 1))) := by
  let p : unitInterval := ⟨1 / 8, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨19 / 300, by norm_num, by norm_num⟩
  refine ⟨by dsimp [p]; norm_num, ?_⟩
  let len := twoEdgeLengths 2 3
  let prob := twoEdgeProb p q
  have hlen_def : len = ![2, 3] := rfl
  have hprob_def : prob = ![p, q] := rfl
  have hk_mono : StrictMono len := by
    intro a b hab; rw [hlen_def]; fin_cases a <;> fin_cases b <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < len j := fun j ↦ by
    rw [hlen_def]; fin_cases j <;> simp
  have hk_le : ∀ j : Fin 2, len j ≤ 3 := fun j ↦ by
    rw [hlen_def]; fin_cases j <;> simp
  -- Positive test vector v on the 7 nonzero states of {0, 1}^3
  let v : NonzeroState 3 → ℝ := fun x ↦
    if x.1 0 then
      if x.1 1 then (if x.1 2 then 23510 else 9170)
      else (if x.1 2 then 16795 else 1899)
    else
      if x.1 1 then (if x.1 2 then 21920 else 7501)
      else 15000
  have hv_pos : ∀ x : NonzeroState 3, 1899 ≤ v x := by
    intro x
    dsimp [v]
    split_ifs <;> norm_num
  have hv_le : ∀ x : NonzeroState 3, v x ≤ 23510 := by
    intro x
    dsimp [v]
    split_ifs <;> norm_num
  let r : ℝ := 15002 / 30000
  have hr_gt_half : (2 : ℝ)⁻¹ < r := by dsimp [r]; norm_num
  have hr_pos : 0 < r := by dsimp [r]; norm_num
  have extendZero_def : ∀ {km : ℕ} (f : NonzeroState km → ℝ) (x : State km),
      extendZero f x = if hx : x = zeroState km then 0 else f ⟨x, hx⟩ := fun _ _ ↦ rfl
  have hext_v : ∀ s : State 3, extendZero v s =
      if s 0 then
        if s 1 then (if s 2 then 23510 else 9170) else (if s 2 then 16795 else 1899)
      else
        if s 1 then (if s 2 then 21920 else 7501) else (if s 2 then 15000 else 0) := by
    intro s
    rw [extendZero_def]
    cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2
    · have hs : s = zeroState 3 := by ext i; fin_cases i <;> simp [hs0, hs1, hs2]
      simp [hs]
    all_goals
      have hne : s ≠ zeroState 3 := by
        intro h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp [hs0, hs1, hs2] at h0 h1 h2
      split
      · next hc => exact absurd hc hne
      · dsimp [v]
        simp [hs0, hs1, hs2]
  have hQv_ge : ∀ x : NonzeroState 3,
      r * v x ≤ Matrix.mulVec (transMatrix len prob (km := 3)) v x := by
    intro x
    rw [transMatrix_mulVec_apply len prob (by omega : 0 < 3) v x]
    have hsurv : surviveProb len prob x.1 =
        (if x.1 1 then (7 / 8 : ℝ) else 1) * (if x.1 0 then (281 / 300 : ℝ) else 1) := by
      rw [surviveProb_def, hlen_def, hprob_def, Fin.prod_univ_two]
      dsimp [p, q]
      norm_num
    have hs00 : shiftBoolVec x.1 false 0 = x.1 1 := rfl
    have hs01 : shiftBoolVec x.1 false 1 = x.1 2 := rfl
    have hs02 : shiftBoolVec x.1 false 2 = false := rfl
    have hs10 : shiftBoolVec x.1 true 0 = x.1 1 := rfl
    have hs11 : shiftBoolVec x.1 true 1 = x.1 2 := rfl
    have hs12 : shiftBoolVec x.1 true 2 = true := rfl
    rw [hsurv, hext_v, hext_v, hs00, hs01, hs02, hs10, hs11, hs12]
    dsimp [v, r]
    cases hx0 : x.1 0 <;> cases hx1 : x.1 1 <;> cases hx2 : x.1 2
    · exfalso; apply x.2; ext i; fin_cases i <;> simp [hx0, hx1, hx2]
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      norm_num
  have hpow_ge : ∀ (n : ℕ) (x : NonzeroState 3),
      r ^ n * v x ≤ Matrix.mulVec (transMatrix len prob (km := 3) ^ n) v x := by
    intro n
    induction n with
    | zero =>
      intro x
      simp
    | succ n ih =>
      intro x
      rw [pow_succ' (transMatrix len prob (km := 3)), ← Matrix.mulVec_mulVec]
      calc r ^ (n + 1) * v x
          = r ^ n * (r * v x) := by rw [pow_succ]; ring
        _ ≤ r ^ n * Matrix.mulVec (transMatrix len prob (km := 3)) v x :=
            mul_le_mul_of_nonneg_left (hQv_ge x) (pow_nonneg hr_pos.le n)
        _ ≤ Matrix.mulVec (transMatrix len prob (km := 3))
              (Matrix.mulVec (transMatrix len prob (km := 3) ^ n) v) x := by
            rw [transMatrix_mulVec_apply len prob (by omega : 0 < 3) v x,
              transMatrix_mulVec_apply len prob (by omega : 0 < 3)
                (Matrix.mulVec (transMatrix len prob (km := 3) ^ n) v) x]
            calc r ^ n * (surviveProb len prob x.1 *
                    extendZero v (shiftBoolVec x.1 false) +
                  (1 - surviveProb len prob x.1) *
                    extendZero v (shiftBoolVec x.1 true))
                = surviveProb len prob x.1 *
                    (r ^ n * extendZero v (shiftBoolVec x.1 false)) +
                  (1 - surviveProb len prob x.1) *
                    (r ^ n * extendZero v (shiftBoolVec x.1 true)) := by ring
              _ ≤ surviveProb len prob x.1 *
                    extendZero (Matrix.mulVec (transMatrix len prob (km := 3) ^ n) v)
                      (shiftBoolVec x.1 false) +
                  (1 - surviveProb len prob x.1) *
                    extendZero (Matrix.mulVec (transMatrix len prob (km := 3) ^ n) v)
                      (shiftBoolVec x.1 true) := by
                  refine add_le_add ?_ ?_
                  · refine mul_le_mul_of_nonneg_left ?_ (surviveProb_nonneg _ _ _)
                    rw [extendZero_def, extendZero_def]
                    split_ifs with h
                    · simp
                    · exact ih ⟨shiftBoolVec x.1 false, h⟩
                  · refine mul_le_mul_of_nonneg_left ?_
                      (sub_nonneg.mpr (surviveProb_le_one _ _ _))
                    rw [extendZero_def, extendZero_def]
                    split_ifs with h
                    · simp
                    · exact ih ⟨shiftBoolVec x.1 true, h⟩
  let x1 : NonzeroState 3 := ⟨oneState 3, oneState_ne_zeroState (by omega)⟩
  have h1_ge : ∀ n : ℕ, (1899 / 23510 : ℝ) * r ^ n ≤
      Matrix.mulVec (transMatrix len prob (km := 3) ^ n) (1 : NonzeroState 3 → ℝ) x1 := by
    intro n
    have hv_le1 : ∀ y : NonzeroState 3, v y ≤ 23510 * (1 : NonzeroState 3 → ℝ) y := fun y ↦ by
      simp [hv_le y]
    have hmat_mono : Matrix.mulVec (transMatrix len prob (km := 3) ^ n) v x1 ≤
        23510 * Matrix.mulVec (transMatrix len prob (km := 3) ^ n) (1 : NonzeroState 3 → ℝ) x1 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hnonneg := matrix_pow_nonneg (transMatrix_nonneg len prob (km := 3)) n x1 y
      have hy := hv_le1 y
      simp only [Pi.one_apply, mul_one] at hy ⊢
      nlinarith
    have h1 := hpow_ge n x1
    have hvx1 : (1899 : ℝ) ≤ v x1 := hv_pos x1
    have h2 : r ^ n * 1899 ≤ r ^ n * v x1 :=
      mul_le_mul_of_nonneg_left hvx1 (pow_nonneg hr_pos.le n)
    have h1899 : (1899 / 23510 : ℝ) * r ^ n = (r ^ n * 1899) / 23510 := by ring
    rw [h1899, div_le_iff₀ (by norm_num : (0 : ℝ) < 23510)]
    linarith
  have hlim := tendsto_transMatrix_pow_oneVec_rpow len prob (by omega : 0 < 3)
  have hc_tendsto : Tendsto (fun n : ℕ ↦ ((1899 / 23510 : ℝ) * r ^ (n + 1)) ^
      (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 r) := by
    have heq : (fun n : ℕ ↦ ((1899 / 23510 : ℝ) * r ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) =
        fun n : ℕ ↦ (1899 / 23510 : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) * r := by
      ext n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hr_pos.le _), ← Real.rpow_natCast r (n + 1),
        ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [heq]
    have hpow0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ((tendsto_const_nhds (x := (1899 / 23510 : ℝ))).rpow hpow0
      (Or.inl (by norm_num))).mul (tendsto_const_nhds (x := r))
  have hsub_lim : Tendsto (fun n : ℕ ↦ (Matrix.mulVec (transMatrix len prob (km := 3) ^ (n + 1))
      (1 : NonzeroState 3 → ℝ) x1) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 (rhoQ len prob (km := 3))) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hr_le_rho : r ≤ rhoQ len prob (km := 3) :=
    le_of_tendsto_of_tendsto hc_tendsto hsub_lim (Eventually.of_forall fun n ↦
      Real.rpow_le_rpow (by positivity) (h1_ge (n + 1)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have htheta : 0 < thetaTwo 2 2 3 p q :=
    theta_pos_of_inv_d_lt_rhoQ 2 (by omega) len hk_mono hk_pos hk_le prob (by omega : 0 < 3)
      (lt_of_lt_of_le hr_gt_half hr_le_rho)
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one (19 / 300 : ℝ) = q :=
    Set.projIcc_of_mem zero_le_one ⟨by norm_num, by norm_num⟩
  have hmem : (19 / 300 : ℝ) ∈
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo 2 2 3 p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨by norm_num, by norm_num, by rwa [hproj]⟩
  have hbdd : BddBelow
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo 2 2 3 p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  have hqc_le : qc 2 2 3 p ≤ 19 / 300 := csInf_le hbdd hmem
  have hnum_lt : (19 / 300 : ℝ) <
      (1 - (p : ℝ) * (2 : ℝ) ^ 2) / ((2 : ℝ) ^ 3 * (1 - (p : ℝ) ^ (3 - 2 + 1))) := by
    dsimp [p]
    norm_num
  exact lt_of_le_of_lt hqc_le hnum_lt

end Theorem2Counterexample

end Papers.arxiv_2510_03922
