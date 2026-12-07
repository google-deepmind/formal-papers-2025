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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Papers.arxiv_2510_03922.TwoEdgeRecursion


/-!
# Explicit Bounds on the Two-Edge Critical Curve

This module formalizes Proposition `prop:easybounds`, Theorem `thm:bounds`, the consequences at
line 229, and the monotonicity in $k$ remark at line 265 of Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Sections 1 and 2.2), building on the recursive bounds in
`TwoEdgeRecursion`.

## Main declarations

- `Papers.arxiv_2510_03922.thm_bounds_upper`: upper bound $q_c(p) \le \frac{1 - p d^l}{d^k -
  p d^l}$ of Theorem `thm:bounds` for all $1 \le l < k$.
- `Papers.arxiv_2510_03922.thm_bounds_lower_of_l_eq_one`: lower bound $\frac{1 - p d}{d^k(1 -
  p^k)} \le q_c(p)$ of Theorem `thm:bounds` for $l = 1, k \ge 2$.
- `Papers.arxiv_2510_03922.prop_easybounds_lower` and
  `Papers.arxiv_2510_03922.prop_easybounds_upper`: Proposition `prop:easybounds` for all
  $1 \le l < k$.
- `Papers.arxiv_2510_03922.qc_gt_line`,
  `Papers.arxiv_2510_03922.hasDerivWithinAt_qc_inv_d`, and
  `Papers.arxiv_2510_03922.qc_strictAnti_in_k`: line 229 and line 265 consequences.

## Source correspondence

- `multirange251208.tex`, Section 1 (lines 199–230, 265,
  Proposition `prop:easybounds`, Theorem `thm:bounds`) and Section 2.2 (lines 579–629).

## Formalization Notes

- In `multirange251208.tex`, Theorem `thm:bounds` (line 222) and
  Section 2.2 (line 566) claim $\frac{1 - p d^l}{d^k(1 - p^{k-l+1})} \le q_c(p)$ for all
  $1 \le l < k < \infty$. Line 566 asserts $\mathbb{P}(Y_{i-l} = 1 \mid Y_{i-k} = 1) \ge
  p^{k-l}$ by chaining short edges of length $l$ over distance $k - l$, which holds for $l = 1$
  (and for $l \mid (k - l)$ with exponent $(k - l)/l$) but fails when $l \ge 2$ and
  $l \nmid (k - l)$ (see `thm_bounds_lower_counterexample` in `TwoEdgeCounterexample.lean`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

/-! ### 1. Characteristic root comparison and `thm:bounds` / `prop:easybounds` -/

section BoundsProofs

private theorem exists_root_twoEdge_super (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hsuper : 1 < a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) :
    ∃ r : ℝ, (d : ℝ)⁻¹ < r ∧ r ^ k = a * r ^ (k - l) + b := by
  let g : ℝ → ℝ := fun x ↦ x ^ k - a * x ^ (k - l) - b
  have hcont : Continuous g :=
    (continuous_pow k).sub (continuous_const.mul (continuous_pow (k - l))) |>.sub continuous_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hinv_lt2 : (d : ℝ)⁻¹ ≤ 2 := by
    have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    have : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hg_inv : g ((d : ℝ)⁻¹) < 0 := by
    dsimp [g]
    have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
    have hpow_l : ((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k = (d : ℝ) ^ l := by
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hd_pos.ne'),
        ← pow_add, add_comm l (k - l), Nat.sub_add_cancel (le_of_lt hlk)]
    have hmul : g ((d : ℝ)⁻¹) * (d : ℝ) ^ k = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
      calc (((d : ℝ)⁻¹) ^ k - a * ((d : ℝ)⁻¹) ^ (k - l) - b) * (d : ℝ) ^ k
          = (((d : ℝ)⁻¹) * (d : ℝ)) ^ k - a * (((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k) -
              b * (d : ℝ) ^ k := by
              rw [mul_pow]; ring
        _ = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
              rw [inv_mul_cancel₀ hd_pos.ne', one_pow, hpow_l]; ring
    have hneg : g ((d : ℝ)⁻¹) * (d : ℝ) ^ k < 0 := by linarith
    exact (mul_neg_iff.mp hneg).resolve_left (fun h ↦ not_lt_of_ge hdk_pos.le h.2) |>.1
  have hg_two : 0 < g 2 := by
    dsimp [g]
    have h2kl : (2 : ℝ) ^ (k - l) ≤ (2 : ℝ) ^ (k - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have ha_le : a * (2 : ℝ) ^ (k - l) ≤ 1 * (2 : ℝ) ^ (k - 1) :=
      mul_le_mul ha1 h2kl (pow_nonneg (by norm_num) _) zero_le_one
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (g ((d : ℝ)⁻¹)) (g 2) := ⟨hg_inv.le, hg_two.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hinv_lt2 hcont.continuousOn hmem
  refine ⟨r, ?_, ?_⟩
  · by_contra hle
    have heq : r = (d : ℝ)⁻¹ := le_antisymm (not_lt.mp hle) hr_mem.1
    rw [heq] at hr_eq
    linarith
  · dsimp [g] at hr_eq
    linarith

private theorem exists_root_twoEdge_sub (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) {a b : ℝ} (hb0 : 0 < b)
    (hsub : a * (d : ℝ) ^ l + b * (d : ℝ) ^ k < 1) :
    ∃ r : ℝ, 0 < r ∧ r < (d : ℝ)⁻¹ ∧ r ^ k = a * r ^ (k - l) + b := by
  let g : ℝ → ℝ := fun x ↦ x ^ k - a * x ^ (k - l) - b
  have hcont : Continuous g :=
    (continuous_pow k).sub (continuous_const.mul (continuous_pow (k - l))) |>.sub continuous_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hg_zero : g 0 < 0 := by
    dsimp [g]
    rw [zero_pow (by omega), zero_pow (by omega)]
    linarith
  have hg_inv : 0 < g ((d : ℝ)⁻¹) := by
    dsimp [g]
    have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
    have hpow_l : ((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k = (d : ℝ) ^ l := by
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hd_pos.ne'),
        ← pow_add, add_comm l (k - l), Nat.sub_add_cancel (le_of_lt hlk)]
    have hmul : g ((d : ℝ)⁻¹) * (d : ℝ) ^ k = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
      calc (((d : ℝ)⁻¹) ^ k - a * ((d : ℝ)⁻¹) ^ (k - l) - b) * (d : ℝ) ^ k
          = (((d : ℝ)⁻¹) * (d : ℝ)) ^ k - a * (((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k) -
              b * (d : ℝ) ^ k := by
              rw [mul_pow]; ring
        _ = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
              rw [inv_mul_cancel₀ hd_pos.ne', one_pow, hpow_l]; ring
    have hpos : 0 < g ((d : ℝ)⁻¹) * (d : ℝ) ^ k := by linarith
    exact pos_of_mul_pos_left hpos hdk_pos.le
  have hmem : (0 : ℝ) ∈ Set.Icc (g 0) (g ((d : ℝ)⁻¹)) := ⟨hg_zero.le, hg_inv.le⟩
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hinv_pos.le hcont.continuousOn hmem
  refine ⟨r, ?_, ?_, ?_⟩
  · by_contra hle
    have heq : r = 0 := le_antisymm (not_lt.mp hle) hr_mem.1
    rw [heq] at hr_eq
    linarith
  · by_contra hge
    have heq : r = (d : ℝ)⁻¹ := le_antisymm hr_mem.2 (not_lt.mp hge)
    rw [heq] at hr_eq
    linarith
  · dsimp [g] at hr_eq
    linarith

/-- Supercritical criterion from `\eqref{eq:upper3}`: if $p(1 - q) d^l + q d^k > 1$ with
$q > 0$, then $\theta(p, q) > 0$. -/
theorem thetaTwo_pos_of_thm_bounds_gt (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hgt : 1 < (p : ℝ) * (1 - (q : ℝ)) * (d : ℝ) ^ l + (q : ℝ) * (d : ℝ) ^ k) :
    0 < thetaTwo d l k p q := by
  have ha0 : 0 ≤ (p : ℝ) * (1 - (q : ℝ)) := mul_nonneg p.2.1 (sub_nonneg.mpr q.2.2)
  have ha1 : (p : ℝ) * (1 - (q : ℝ)) ≤ 1 := by
    nlinarith [p.2.1, p.2.2, q.2.1, q.2.2]
  obtain ⟨r, hr_gt, hr_root⟩ :=
    exists_root_twoEdge_super d hd hl hlk ha1 q.2.2 hgt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := lt_trans (inv_pos.mpr hd_pos) hr_gt
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p q
  have hlen_def : len = ![l, k] := rfl
  have hk_mono : StrictMono len := by
    intro a b hab; rw [hlen_def]; fin_cases a <;> fin_cases b <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < len j := fun j ↦ by
    rw [hlen_def]; fin_cases j <;> simp [hl, lt_trans hl hlk]
  have hk_le : ∀ j : Fin 2, len j ≤ k := fun j ↦ by
    rw [hlen_def]; fin_cases j <;> simp [le_of_lt hlk]
  have huk_pos : 0 < rayReachProb d hd len prob k := by
    have h1 := rayReachProb_mul_ge_pow d hd len hk_mono prob 1 1
    have hk1 : 1 * len 1 = k := by simp [len, hlen_def]
    have hq1 : (prob 1 : ℝ) = (q : ℝ) := rfl
    rw [hk1, hq1, pow_one] at h1
    linarith
  let M : ℝ := max 1 (r ^ k)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := rayReachProb d hd len prob k / M
  have hc_pos : 0 < c := div_pos huk_pos hM_pos
  have hbase : ∀ i ≤ k, c * r ^ i ≤ rayReachProb d hd len prob i := by
    intro i hik
    have hri_le_M : r ^ i ≤ M := by
      by_cases hr1 : r ≤ 1
      · exact (pow_le_one₀ hr_pos.le hr1).trans (le_max_left _ _)
      · push Not at hr1
        exact (pow_le_pow_right₀ hr1.le hik).trans (le_max_right _ _)
    calc c * r ^ i = rayReachProb d hd len prob k * (r ^ i / M) := by ring
      _ ≤ rayReachProb d hd len prob k * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr hri_le_M)
            (rayReachProb_nonneg d hd len prob k)
      _ = rayReachProb d hd len prob k := mul_one _
      _ ≤ rayReachProb d hd len prob i := rayReachProb_antitone d hd len prob hik
  have hind : ∀ i : ℕ, c * r ^ i ≤ rayReachProb d hd len prob i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hik : i ≤ k
      · exact hbase i hik
      · push Not at hik
        have hik_ge : k ≤ i := le_of_lt hik
        have h1 := ih (i - l) (by omega)
        have h2 := ih (i - k) (by omega)
        have hrec := rayReachProb_twoEdge_ge d hd hl hlk p q hik_ge
        have hpow_l : r ^ i = r ^ (i - l) * r ^ l := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have hpow_k : r ^ i = r ^ (i - k) * r ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hik_ge]
        have hpow_kl : r ^ (i - l) = r ^ (i - k) * r ^ (k - l) := by
          rw [← pow_add]
          congr 1
          omega
        calc c * r ^ i = c * (r ^ (i - k) * r ^ k) := by rw [hpow_k]
          _ = c * r ^ (i - k) * ((p : ℝ) * (1 - (q : ℝ)) * r ^ (k - l) + (q : ℝ)) := by
              rw [hr_root]; ring
          _ = (p : ℝ) * (1 - (q : ℝ)) * (c * (r ^ (i - k) * r ^ (k - l))) +
                (q : ℝ) * (c * r ^ (i - k)) := by ring
          _ = (p : ℝ) * (1 - (q : ℝ)) * (c * r ^ (i - l)) +
                (q : ℝ) * (c * r ^ (i - k)) := by rw [← hpow_kl]
          _ ≤ (p : ℝ) * (1 - (q : ℝ)) * rayReachProb d hd len prob (i - l) +
                (q : ℝ) * rayReachProb d hd len prob (i - k) := by
              gcongr
          _ ≤ rayReachProb d hd len prob i := hrec
  have hlim := tendsto_rayReachProb_rpow d hd len hk_mono hk_pos hk_le prob (by omega : 0 < k)
  have hc_tendsto : Tendsto (fun n : ℕ ↦ (c * r ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 r) := by
    have heq : (fun n : ℕ ↦ (c * r ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) =
        fun n : ℕ ↦ c ^ (((n + 1 : ℕ) : ℝ)⁻¹) * r := by
      ext n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [Real.mul_rpow hc_pos.le (pow_nonneg hr_pos.le _), ← Real.rpow_natCast r (n + 1),
        ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [heq]
    have hpow0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ((tendsto_const_nhds (x := c)).rpow hpow0 (Or.inl hc_pos.ne')).mul
      (tendsto_const_nhds (x := r))
  have hsub_lim : Tendsto (fun n : ℕ ↦ (rayReachProb d hd len prob (n + 1)) ^
      (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (rhoQ len prob (km := k))) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hr_le_rho : r ≤ rhoQ len prob (km := k) :=
    le_of_tendsto_of_tendsto hc_tendsto hsub_lim (Eventually.of_forall fun n ↦
      Real.rpow_le_rpow (mul_nonneg hc_pos.le (pow_nonneg hr_pos.le _)) (hind (n + 1))
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
  exact theta_pos_of_inv_d_lt_rhoQ d hd len hk_mono hk_pos hk_le prob (by omega : 0 < k)
    (lt_of_lt_of_le hr_gt hr_le_rho)

/-- **Theorem `thm:bounds` (Upper Bound) of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $p \in [0, 1/d^l]$,
$$q_c(p) \le \frac{1 - p d^l}{d^k - p d^l}.$$ -/
theorem thm_bounds_upper (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) (hp : (p : ℝ) ≤ 1 / (d : ℝ) ^ l) :
    qc d l k p ≤ (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have h1_lt_dk : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
  have hdl_lt_dk : (d : ℝ) ^ l < (d : ℝ) ^ k :=
    pow_lt_pow_right₀ (by linarith) hlk
  have hpdl_le1 : (p : ℝ) * (d : ℝ) ^ l ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hp hdl_pos.le
    rwa [div_mul_cancel₀ 1 hdl_pos.ne'] at this
  have hden_pos : 0 < (d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l := by linarith
  let u : ℝ := (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l)
  have hu_nonneg : 0 ≤ u := div_nonneg (by linarith) hden_pos.le
  have hu_lt_one : u < 1 := by
    dsimp [u]
    rw [div_lt_one hden_pos]
    linarith [hdl_lt_dk]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let q_val : ℝ := min (u + ε) ((1 + u) / 2)
  have hq_gt_u : u < q_val := lt_min (by linarith) (by linarith)
  have hq_pos : 0 < q_val := lt_of_le_of_lt hu_nonneg hq_gt_u
  have hq_lt1 : q_val < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let q : unitInterval := ⟨q_val, hq_pos.le, hq_lt1.le⟩
  have hsuper : 1 < (p : ℝ) * (1 - (q : ℝ)) * (d : ℝ) ^ l + (q : ℝ) * (d : ℝ) ^ k := by
    have hq_mul : (1 - (p : ℝ) * (d : ℝ) ^ l) < q_val * ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) :=
      (div_lt_iff₀ hden_pos).mp hq_gt_u
    change 1 < (p : ℝ) * (1 - q_val) * (d : ℝ) ^ l + q_val * (d : ℝ) ^ k
    linarith
  have htheta : 0 < thetaTwo d l k p q :=
    thetaTwo_pos_of_thm_bounds_gt d hd hl hlk p q hq_pos hsuper
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one q_val = q :=
    Set.projIcc_of_mem zero_le_one ⟨hq_pos.le, hq_lt1.le⟩
  have hmem : q_val ∈
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨hq_pos, hq_lt1, by rwa [hproj]⟩
  have hbdd : BddBelow
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  calc qc d l k p ≤ q_val := csInf_le hbdd hmem
    _ ≤ u + ε := min_le_left _ _

/-- Subcritical criterion from a linear upper recurrence $u_i \le a u_{i-l} + b u_{i-k}$:
if $a \ge 0$, $b > 0$, $a d^l + b d^k < 1$, and $u_i \le a u_{i-l} + b u_{i-k}$ for all
$i \ge k$, then $\theta(p, q) = 0$. -/
theorem thetaTwo_eq_zero_of_rec_le (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 < b)
    (hsub : a * (d : ℝ) ^ l + b * (d : ℝ) ^ k < 1)
    (hrec_le : ∀ i ≥ k,
      rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i ≤
        a * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
          b * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k)) :
    thetaTwo d l k p q = 0 := by
  obtain ⟨r, hr_pos, hr_lt_inv, hr_root⟩ := exists_root_twoEdge_sub d hd hl hlk hb0 hsub
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_gt1 : (1 : ℝ) < d := Nat.one_lt_cast.mpr (by omega)
  have hr_lt1 : r < 1 := lt_trans hr_lt_inv (inv_lt_one_of_one_lt₀ hd_gt1)
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p q
  have hlen_def : len = ![l, k] := rfl
  have hk_mono : StrictMono len := by
    intro x y hab; rw [hlen_def]; fin_cases x <;> fin_cases y <;> simp_all
  have hk_pos : ∀ j : Fin 2, 0 < len j := fun j ↦ by
    rw [hlen_def]; fin_cases j <;> simp [hl, lt_trans hl hlk]
  have hk_le : ∀ j : Fin 2, len j ≤ k := fun j ↦ by
    rw [hlen_def]; fin_cases j <;> simp [le_of_lt hlk]
  let C : ℝ := (r ^ k)⁻¹
  have hrk_pos : 0 < r ^ k := pow_pos hr_pos k
  have hC_pos : 0 < C := inv_pos.mpr hrk_pos
  have hind : ∀ i : ℕ, rayReachProb d hd len prob i ≤ C * r ^ i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hik : i ≤ k
      · have hrk_le : r ^ k ≤ r ^ i := pow_le_pow_of_le_one hr_pos.le hr_lt1.le hik
        calc rayReachProb d hd len prob i ≤ 1 := rayReachProb_le_one d hd len prob i
          _ = C * r ^ k := (inv_mul_cancel₀ hrk_pos.ne').symm
          _ ≤ C * r ^ i := mul_le_mul_of_nonneg_left hrk_le hC_pos.le
      · push Not at hik
        have hik_ge : k ≤ i := le_of_lt hik
        have h1 := ih (i - l) (by omega)
        have h2 := ih (i - k) (by omega)
        have hpow_k : r ^ i = r ^ (i - k) * r ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hik_ge]
        have hpow_kl : r ^ (i - l) = r ^ (i - k) * r ^ (k - l) := by
          rw [← pow_add]; congr 1; omega
        calc rayReachProb d hd len prob i
            ≤ a * rayReachProb d hd len prob (i - l) +
                b * rayReachProb d hd len prob (i - k) := hrec_le i hik_ge
          _ ≤ a * (C * r ^ (i - l)) + b * (C * r ^ (i - k)) := by gcongr
          _ = C * r ^ (i - k) * (a * r ^ (k - l) + b) := by rw [hpow_kl]; ring
          _ = C * (r ^ (i - k) * r ^ k) := by rw [← hr_root]; ring
          _ = C * r ^ i := by rw [← hpow_k]
  have hlim := tendsto_rayReachProb_rpow d hd len hk_mono hk_pos hk_le prob (by omega : 0 < k)
  have hC_tendsto : Tendsto (fun n : ℕ ↦ (C * r ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 r) := by
    have heq : (fun n : ℕ ↦ (C * r ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) =
        fun n : ℕ ↦ C ^ (((n + 1 : ℕ) : ℝ)⁻¹) * r := by
      ext n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [Real.mul_rpow hC_pos.le (pow_nonneg hr_pos.le _), ← Real.rpow_natCast r (n + 1),
        ← Real.rpow_mul hr_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [heq]
    have hpow0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ((tendsto_const_nhds (x := C)).rpow hpow0 (Or.inl hC_pos.ne')).mul
      (tendsto_const_nhds (x := r))
  have hsub_lim : Tendsto (fun n : ℕ ↦ (rayReachProb d hd len prob (n + 1)) ^
      (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 (rhoQ len prob (km := k))) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hrho_le : rhoQ len prob (km := k) ≤ r :=
    le_of_tendsto_of_tendsto hsub_lim hC_tendsto (Eventually.of_forall fun n ↦
      Real.rpow_le_rpow (rayReachProb_nonneg d hd len prob (n + 1)) (hind (n + 1))
        (inv_nonneg.mpr (Nat.cast_nonneg _)))
  exact theta_eq_zero_of_rhoQ_lt_inv_d d hd len hk_mono hk_pos hk_le prob (by omega : 0 < k)
    (lt_of_le_of_lt hrho_le hr_lt_inv)

/-- **Proposition `prop:easybounds` (Lower Bound) of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $p \in [0, 1/d^l]$,
$$\frac{1 - p d^l}{d^k} \le q_c(p).$$ -/
theorem prop_easybounds_lower (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) (hp : (p : ℝ) ≤ 1 / (d : ℝ) ^ l) :
    (1 - (p : ℝ) * (d : ℝ) ^ l) / (d : ℝ) ^ k ≤ qc d l k p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have hpdl_le1 : (p : ℝ) * (d : ℝ) ^ l ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hp hdl_pos.le
    rwa [div_mul_cancel₀ 1 hdl_pos.ne'] at this
  have hlow_nonneg : 0 ≤ (1 - (p : ℝ) * (d : ℝ) ^ l) / (d : ℝ) ^ k :=
    div_nonneg (by linarith) hdk_pos.le
  refine le_csInf ?_ ?_
  · have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    have h1_lt_dk : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
    have hdl_lt_dk : (d : ℝ) ^ l < (d : ℝ) ^ k := pow_lt_pow_right₀ (by linarith) hlk
    have hden_pos : 0 < (d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l := by linarith
    have hu_nonneg : 0 ≤ (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) :=
      div_nonneg (by linarith) hden_pos.le
    have hu_lt1 : (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) < 1 := by
      rw [div_lt_one hden_pos]; linarith
    let q_val : ℝ := ((1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) + 1) / 2
    have hq_pos : 0 < q_val := by dsimp [q_val]; linarith
    have hq_lt1 : q_val < 1 := by dsimp [q_val]; linarith
    let q : unitInterval := ⟨q_val, hq_pos.le, hq_lt1.le⟩
    have hsuper : 1 < (p : ℝ) * (1 - (q : ℝ)) * (d : ℝ) ^ l + (q : ℝ) * (d : ℝ) ^ k := by
      have hq_gt : (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) < q_val := by
        dsimp [q_val]; linarith
      have hmul := (div_lt_iff₀ hden_pos).mp hq_gt
      change 1 < (p : ℝ) * (1 - q_val) * (d : ℝ) ^ l + q_val * (d : ℝ) ^ k
      linarith
    have htheta := thetaTwo_pos_of_thm_bounds_gt d hd hl hlk p q hq_pos hsuper
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one q_val = q :=
      Set.projIcc_of_mem zero_le_one ⟨hq_pos.le, hq_lt1.le⟩
    exact ⟨q_val, hq_pos, hq_lt1, by rwa [hproj]⟩
  · rintro q_val ⟨hq0, hq1, htheta⟩
    by_contra hlt
    push Not at hlt
    let q : unitInterval := ⟨q_val, hq0.le, hq1.le⟩
    have hsub : (p : ℝ) * (d : ℝ) ^ l + (q : ℝ) * (d : ℝ) ^ k < 1 := by
      have hmul := (lt_div_iff₀ hdk_pos).mp hlt
      change q_val * (d : ℝ) ^ k < 1 - (p : ℝ) * (d : ℝ) ^ l at hmul
      change (p : ℝ) * (d : ℝ) ^ l + q_val * (d : ℝ) ^ k < 1
      linarith
    have hzero := thetaTwo_eq_zero_of_rec_le d hd hl hlk p q p.2.1 hq0 hsub
      (fun i hik ↦ rayReachProb_twoEdge_le_easy d hd hl hlk p q hik)
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one q_val = q :=
      Set.projIcc_of_mem zero_le_one ⟨hq0.le, hq1.le⟩
    rw [hproj, hzero] at htheta
    exact lt_irrefl 0 htheta

/-- **Proposition `prop:easybounds` (Upper Bound) of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $p \in [0, 1/d^l]$,
$$q_c(p) \le \frac{1 - p d^l}{(1 - p) d^k}.$$ -/
theorem prop_easybounds_upper (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) (hp : (p : ℝ) ≤ 1 / (d : ℝ) ^ l) :
    qc d l k p ≤ (1 - (p : ℝ) * (d : ℝ) ^ l) / ((1 - (p : ℝ)) * (d : ℝ) ^ k) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have hdl_le_dk : (d : ℝ) ^ l ≤ (d : ℝ) ^ k := pow_le_pow_right₀ (by linarith) (le_of_lt hlk)
  have hpdl_le1 : (p : ℝ) * (d : ℝ) ^ l ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hp hdl_pos.le
    rwa [div_mul_cancel₀ 1 hdl_pos.ne'] at this
  have hdl_ge2 : (2 : ℝ) ≤ (d : ℝ) ^ l := by
    have h1 : (2 : ℝ) ^ l ≤ (d : ℝ) ^ l := pow_le_pow_left₀ (by norm_num) hd_ge2 l
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
    linarith
  have hp_lt1 : (p : ℝ) < 1 := by
    have : (p : ℝ) ≤ 1 / 2 := hp.trans (one_div_le_one_div_of_le (by norm_num) hdl_ge2)
    linarith
  have hden1_pos : 0 < (1 - (p : ℝ)) * (d : ℝ) ^ k := mul_pos (by linarith) hdk_pos
  have hden_le : (1 - (p : ℝ)) * (d : ℝ) ^ k ≤ (d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l := by
    have : (p : ℝ) * (d : ℝ) ^ l ≤ (p : ℝ) * (d : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hdl_le_dk p.2.1
    linarith
  exact (thm_bounds_upper d hd hl hlk p hp).trans
    (div_le_div_of_nonneg_left (by linarith) hden1_pos hden_le)

/-- **Remark at line 265 of `arXiv:2510.03922`**:
For $d \ge 2$, $1 \le l < k_1 < k_2$, and $p \in [0, 1/d^l)$, $q_c$ is strictly decreasing in $k$:
$q_c(p, d, l, k_2) < q_c(p, d, l, k_1)$. -/
theorem qc_strictAnti_in_k (d : ℕ) (hd : 2 ≤ d) {l k₁ k₂ : ℕ} (hl : 0 < l)
    (hlk1 : l < k₁) (hk12 : k₁ < k₂) (p : unitInterval) (hp : (p : ℝ) < 1 / (d : ℝ) ^ l) :
    qc d l k₂ p < qc d l k₁ p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
  have hdk1_pos : (0 : ℝ) < (d : ℝ) ^ k₁ := pow_pos hd_pos k₁
  have hpdl_lt1 : (p : ℝ) * (d : ℝ) ^ l < 1 := by
    have := mul_lt_mul_of_pos_right hp hdl_pos
    rwa [div_mul_cancel₀ 1 hdl_pos.ne'] at this
  have hgap : (d : ℝ) ^ k₁ < (1 - (p : ℝ)) * (d : ℝ) ^ k₂ := by
    have hdl_ge_d : (d : ℝ) ≤ (d : ℝ) ^ l := by
      simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ d) hl
    have hp_lt_inv : (p : ℝ) < (d : ℝ)⁻¹ :=
      lt_of_lt_of_le hp (by rw [one_div]; exact inv_anti₀ hd_pos hdl_ge_d)
    have h1p_gt : ((d : ℝ) - 1) / (d : ℝ) < 1 - (p : ℝ) := by
      have : (p : ℝ) * (d : ℝ) < 1 := by
        have := mul_lt_mul_of_pos_right hp_lt_inv hd_pos
        rwa [inv_mul_cancel₀ hd_pos.ne'] at this
      rw [div_lt_iff₀ hd_pos]
      linarith
    have hdk2_ge : (d : ℝ) * (d : ℝ) ^ k₁ ≤ (d : ℝ) ^ k₂ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ d) hk12
    have h1_le_dm1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    calc (d : ℝ) ^ k₁ = 1 * (d : ℝ) ^ k₁ := (one_mul _).symm
      _ ≤ ((d : ℝ) - 1) * (d : ℝ) ^ k₁ := mul_le_mul_of_nonneg_right h1_le_dm1 hdk1_pos.le
      _ = (((d : ℝ) - 1) / (d : ℝ)) * ((d : ℝ) * (d : ℝ) ^ k₁) := by
          field_simp [hd_pos.ne']
      _ ≤ (((d : ℝ) - 1) / (d : ℝ)) * (d : ℝ) ^ k₂ :=
          mul_le_mul_of_nonneg_left hdk2_ge (div_nonneg (by linarith) hd_pos.le)
      _ < (1 - (p : ℝ)) * (d : ℝ) ^ k₂ :=
          mul_lt_mul_of_pos_right h1p_gt (pow_pos hd_pos k₂)
  calc qc d l k₂ p
      ≤ (1 - (p : ℝ) * (d : ℝ) ^ l) / ((1 - (p : ℝ)) * (d : ℝ) ^ k₂) :=
          prop_easybounds_upper d hd hl (lt_trans hlk1 hk12) p hp.le
    _ < (1 - (p : ℝ) * (d : ℝ) ^ l) / (d : ℝ) ^ k₁ :=
          div_lt_div_of_pos_left (by linarith) hdk1_pos hgap
    _ ≤ qc d l k₁ p :=
          prop_easybounds_lower d hd hl hlk1 p hp.le

/-- **Theorem `thm:bounds` (Lower Bound for $l = 1$) of `arXiv:2510.03922`**:
For every $d \ge 2$, $k \ge 2$, and $p \in [0, 1/d]$,
$$\frac{1 - p d}{d^k (1 - p^k)} \le q_c(p).$$ -/
theorem thm_bounds_lower_of_l_eq_one (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (p : unitInterval) (hp : (p : ℝ) ≤ 1 / (d : ℝ)) :
    (1 - (p : ℝ) * (d : ℝ)) / ((d : ℝ) ^ k * (1 - (p : ℝ) ^ k)) ≤ qc d 1 k p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have h1_lt_dk : (1 : ℝ) < (d : ℝ) ^ k := one_lt_pow₀ (by linarith) (by omega)
  have hpd_le1 : (p : ℝ) * (d : ℝ) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hp hd_pos.le
    rwa [div_mul_cancel₀ 1 hd_pos.ne'] at this
  have hp_lt1 : (p : ℝ) < 1 := by
    have : (p : ℝ) ≤ 1 / 2 := hp.trans (one_div_le_one_div_of_le (by norm_num) hd_ge2)
    linarith
  have hpk_lt1 : (p : ℝ) ^ k < 1 := pow_lt_one₀ p.2.1 hp_lt1 (by omega)
  have hden_pos : 0 < (d : ℝ) ^ k * (1 - (p : ℝ) ^ k) := mul_pos hdk_pos (by linarith)
  have hne : { q : ℝ | 0 < q ∧ q < 1 ∧
      0 < thetaTwo d 1 k p (Set.projIcc 0 1 zero_le_one q) }.Nonempty := by
    have hpd1_le1 : (p : ℝ) * (d : ℝ) ^ 1 ≤ 1 := by simpa using hpd_le1
    have hdl_lt_dk : (d : ℝ) ^ 1 < (d : ℝ) ^ k := pow_lt_pow_right₀ (by linarith) (by omega)
    have hden' : 0 < (d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ 1 := by linarith
    have hu_nonneg : 0 ≤ (1 - (p : ℝ) * (d : ℝ) ^ 1) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ 1) :=
      div_nonneg (by linarith) hden'.le
    have hu_lt1 : (1 - (p : ℝ) * (d : ℝ) ^ 1) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ 1) < 1 := by
      rw [div_lt_one hden']; linarith
    let q_val : ℝ := ((1 - (p : ℝ) * (d : ℝ) ^ 1) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ 1) + 1) / 2
    have hq_pos : 0 < q_val := by dsimp [q_val]; linarith
    have hq_lt1 : q_val < 1 := by dsimp [q_val]; linarith
    let q : unitInterval := ⟨q_val, hq_pos.le, hq_lt1.le⟩
    have hsuper : 1 < (p : ℝ) * (1 - (q : ℝ)) * (d : ℝ) ^ 1 + (q : ℝ) * (d : ℝ) ^ k := by
      have hq_gt : (1 - (p : ℝ) * (d : ℝ) ^ 1) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ 1) < q_val := by
        dsimp [q_val]; linarith
      have hmul := (div_lt_iff₀ hden').mp hq_gt
      change 1 < (p : ℝ) * (1 - q_val) * (d : ℝ) ^ 1 + q_val * (d : ℝ) ^ k
      linarith
    have htheta := thetaTwo_pos_of_thm_bounds_gt d hd zero_lt_one (by omega) p q hq_pos hsuper
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one q_val = q :=
      Set.projIcc_of_mem zero_le_one ⟨hq_pos.le, hq_lt1.le⟩
    exact ⟨q_val, hq_pos, hq_lt1, by rwa [hproj]⟩
  refine le_csInf hne ?_
  rintro q_val ⟨hq0, hq1, htheta⟩
  by_contra hlt
  push Not at hlt
  let q : unitInterval := ⟨q_val, hq0.le, hq1.le⟩
  have hsub : (p : ℝ) * (d : ℝ) ^ 1 + (q : ℝ) * (1 - (p : ℝ) ^ k) * (d : ℝ) ^ k < 1 := by
    have hmul := (lt_div_iff₀ hden_pos).mp hlt
    change q_val * ((d : ℝ) ^ k * (1 - (p : ℝ) ^ k)) < 1 - (p : ℝ) * (d : ℝ) at hmul
    change (p : ℝ) * (d : ℝ) ^ 1 + q_val * (1 - (p : ℝ) ^ k) * (d : ℝ) ^ k < 1
    rw [pow_one]
    linarith
  have hzero := thetaTwo_eq_zero_of_rec_le d hd zero_lt_one (by omega : 1 < k) p q p.2.1
    (mul_pos hq0 (by linarith)) hsub
    (fun i hik ↦ rayReachProb_twoEdge_le_of_l_eq_one d hd hk p q hik)
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one q_val = q :=
    Set.projIcc_of_mem zero_le_one ⟨hq0.le, hq1.le⟩
  rw [hproj, hzero] at htheta
  exact lt_irrefl 0 htheta

end BoundsProofs

/-! ### 3. Consequences at line 229: strict convexity above the chord and slope at $p = 1/d$ -/

section Line229Consequences

/-- **First consequence at lines 229 and 270 of `arXiv:2510.03922`**:
For every $d \ge 2$, $1 \le l < k$, and $0 < p < 1/d^l$, the critical curve $q_c(p)$ lies
strictly above the straight line $\frac{1 - p d^l}{d^k}$ connecting $(d^{-l}, 0)$ to
$(0, d^{-k})$. -/
theorem qc_gt_line (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l) (hlk : l < k)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / (d : ℝ) ^ l) :
    (1 - (p : ℝ) * (d : ℝ) ^ l) / (d : ℝ) ^ k < qc d l k p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdl_pos : (0 : ℝ) < (d : ℝ) ^ l := pow_pos hd_pos l
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have hdl_ge2 : (2 : ℝ) ≤ (d : ℝ) ^ l := by
    have h1 : (2 : ℝ) ^ l ≤ (d : ℝ) ^ l := pow_le_pow_left₀ (by norm_num) hd_ge2 l
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl
    linarith
  have hdk_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ k ≤ (d : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hd_ge2 k
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hpdl_lt1 : (p : ℝ) * (d : ℝ) ^ l < 1 := by
    have := mul_lt_mul_of_pos_right hp1 hdl_pos
    rwa [div_mul_cancel₀ 1 hdl_pos.ne'] at this
  have hp_lt_half : (p : ℝ) < 1 / 2 :=
    lt_of_lt_of_le hp1 (one_div_le_one_div_of_le (by norm_num) hdl_ge2)
  let q_star : ℝ := (1 - (p : ℝ) * (d : ℝ) ^ l) / (d : ℝ) ^ k
  have hqs_pos : 0 < q_star := div_pos (by linarith) hdk_pos
  have hqs_le_quarter : q_star ≤ 1 / 4 := by
    dsimp [q_star]
    rw [div_le_iff₀ hdk_pos]
    have h1 : 1 - (p : ℝ) * (d : ℝ) ^ l ≤ 1 := by nlinarith [hdl_pos.le, p.2.1]
    linarith
  have hqs_lt1 : q_star < 1 := by linarith
  have hpoly_strict :
      (p : ℝ) * (d : ℝ) ^ l + q_star * (1 - (p : ℝ) ^ 2 * q_star) * (d : ℝ) ^ k < 1 := by
    have hq_mul : q_star * (d : ℝ) ^ k = 1 - (p : ℝ) * (d : ℝ) ^ l :=
      div_mul_cancel₀ _ hdk_pos.ne'
    have hrem_pos : 0 < (p : ℝ) ^ 2 * q_star * (1 - (p : ℝ) * (d : ℝ) ^ l) :=
      mul_pos (mul_pos (pow_pos hp0 2) hqs_pos) (by linarith)
    calc (p : ℝ) * (d : ℝ) ^ l + q_star * (1 - (p : ℝ) ^ 2 * q_star) * (d : ℝ) ^ k
        = (p : ℝ) * (d : ℝ) ^ l + (q_star * (d : ℝ) ^ k) * (1 - (p : ℝ) ^ 2 * q_star) := by ring
      _ = 1 - (p : ℝ) ^ 2 * q_star * (1 - (p : ℝ) * (d : ℝ) ^ l) := by rw [hq_mul]; ring
      _ < 1 := by linarith
  let f : ℝ → ℝ := fun x ↦ (p : ℝ) * (d : ℝ) ^ l + x * (1 - (p : ℝ) ^ 2 * x) * (d : ℝ) ^ k
  have hf_cont : Continuous f := by
    refine continuous_const.add ?_
    exact (continuous_id.mul (continuous_const.sub (continuous_const.mul continuous_id))).mul
      continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hf_cont continuous_const)
    q_star hpoly_strict
  let q_hi : ℝ := min (q_star + δ / 2) ((q_star + 1) / 2)
  have hq_gt_star : q_star < q_hi := lt_min (by linarith) (by linarith)
  have hq_pos : 0 < q_hi := lt_trans hqs_pos hq_gt_star
  have hq_lt1 : q_hi < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub_at_q : ∀ (q_val : ℝ), q_star < q_val → q_val ≤ q_hi →
      (p : ℝ) * (d : ℝ) ^ l + q_val * (1 - (p : ℝ) ^ 2 * q_val) * (d : ℝ) ^ k < 1 := by
    intro q_val hgt hle
    have hdist : dist q_val q_star < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : q_val ≤ q_star + δ / 2 := hle.trans (min_le_left _ _)
      constructor <;> linarith
    exact hball hdist
  have hne : { q : ℝ | 0 < q ∧ q < 1 ∧
      0 < thetaTwo d l k p (Set.projIcc 0 1 zero_le_one q) }.Nonempty := by
    have hdl_lt_dk : (d : ℝ) ^ l < (d : ℝ) ^ k := pow_lt_pow_right₀ (by linarith) hlk
    have hden : 0 < (d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l := by linarith
    have hu_lt1 : (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) < 1 := by
      rw [div_lt_one hden]; linarith
    let u_val : ℝ := ((1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) + 1) / 2
    have hu_pos : 0 < u_val := by
      have : 0 ≤ (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) :=
        div_nonneg (by linarith) hden.le
      dsimp [u_val]; linarith
    have hu_lt1' : u_val < 1 := by dsimp [u_val]; linarith
    let uq : unitInterval := ⟨u_val, hu_pos.le, hu_lt1'.le⟩
    have hsuper : 1 < (p : ℝ) * (1 - (uq : ℝ)) * (d : ℝ) ^ l + (uq : ℝ) * (d : ℝ) ^ k := by
      have hu_gt : (1 - (p : ℝ) * (d : ℝ) ^ l) / ((d : ℝ) ^ k - (p : ℝ) * (d : ℝ) ^ l) < u_val := by
        dsimp [u_val]; linarith
      have hmul := (div_lt_iff₀ hden).mp hu_gt
      change 1 < (p : ℝ) * (1 - u_val) * (d : ℝ) ^ l + u_val * (d : ℝ) ^ k
      linarith
    have htheta := thetaTwo_pos_of_thm_bounds_gt d hd hl hlk p uq hu_pos hsuper
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one u_val = uq :=
      Set.projIcc_of_mem zero_le_one ⟨hu_pos.le, hu_lt1'.le⟩
    exact ⟨u_val, hu_pos, hu_lt1', by rwa [hproj]⟩
  refine lt_of_lt_of_le hq_gt_star (le_csInf hne ?_)
  rintro q_val ⟨hq0, hq1, htheta⟩
  by_contra hlt
  push Not at hlt
  let q : unitInterval := ⟨q_val, hq0.le, hq1.le⟩
  have hsub : (p : ℝ) * (d : ℝ) ^ l + (q : ℝ) * (1 - (p : ℝ) ^ 2 * (q : ℝ)) * (d : ℝ) ^ k < 1 := by
    by_cases hgt : q_star < q_val
    · exact hsub_at_q q_val hgt hlt.le
    · push Not at hgt
      have hquad : q_val * (1 - (p : ℝ) ^ 2 * q_val) ≤ q_star * (1 - (p : ℝ) ^ 2 * q_star) := by
        have hdiff : q_star * (1 - (p : ℝ) ^ 2 * q_star) - q_val * (1 - (p : ℝ) ^ 2 * q_val) =
            (q_star - q_val) * (1 - (p : ℝ) ^ 2 * (q_star + q_val)) := by ring
        have hp2_sum : (p : ℝ) ^ 2 * (q_star + q_val) ≤ 1 := by
          nlinarith [hp_lt_half, hqs_le_quarter]
        linarith [mul_nonneg (sub_nonneg.mpr hgt) (sub_nonneg.mpr hp2_sum)]
      have hle_lhs : (p : ℝ) * (d : ℝ) ^ l + q_val * (1 - (p : ℝ) ^ 2 * q_val) * (d : ℝ) ^ k ≤
          (p : ℝ) * (d : ℝ) ^ l + q_star * (1 - (p : ℝ) ^ 2 * q_star) * (d : ℝ) ^ k := by
        gcongr
      exact lt_of_le_of_lt hle_lhs hpoly_strict
  have hb0 : 0 < (q : ℝ) * (1 - (p : ℝ) ^ 2 * (q : ℝ)) := by
    have : (p : ℝ) ^ 2 * (q : ℝ) < 1 := by nlinarith [hp_lt_half, q.2.1, q.2.2]
    exact mul_pos hq0 (by linarith)
  have hzero := thetaTwo_eq_zero_of_rec_le d hd hl hlk p q p.2.1 hb0 hsub
    (fun i hik ↦ rayReachProb_twoEdge_le_general d hd hl hlk p q hik)
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one q_val = q :=
    Set.projIcc_of_mem zero_le_one ⟨hq0.le, hq1.le⟩
  rw [hproj, hzero] at htheta
  exact lt_irrefl 0 htheta

/-- Value of $q_c(1/d) = 0$ for $l = 1, k \ge 2$. -/
theorem qc_inv_d_eq_zero (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (pinv : unitInterval) (hpinv : (pinv : ℝ) = (d : ℝ)⁻¹) :
    qc d 1 k pinv = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hp1 : (pinv : ℝ) ≤ 1 / (d : ℝ) ^ 1 := by rw [pow_one, one_div]; exact hpinv.le
  have hub := thm_bounds_upper d hd zero_lt_one (by omega : 1 < k) pinv hp1
  rw [pow_one, hpinv, inv_mul_cancel₀ hd_pos.ne', sub_self, zero_div] at hub
  exact le_antisymm hub (qc_nonneg d 1 k pinv)

/-- **Second consequence at line 229 of `arXiv:2510.03922`**:
When $l = 1$ and $k \ge 2$, the function $p \mapsto q_c(p)$ on $[0, 1/d]$ is differentiable at
$p = 1/d$ (within $[0, 1/d]$) with derivative $\frac{-d}{d^k - 1}$. -/
theorem hasDerivWithinAt_qc_inv_d (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k) :
    HasDerivWithinAt (fun x : ℝ ↦ qc d 1 k (Set.projIcc 0 1 zero_le_one x))
      (-(d : ℝ) / ((d : ℝ) ^ k - 1)) (Set.Icc 0 ((d : ℝ)⁻¹)) ((d : ℝ)⁻¹) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hinv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hdk_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ k ≤ (d : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hd_ge2 k
    have h2 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    linarith
  have hdk1_pos : 0 < (d : ℝ) ^ k - 1 := by linarith
  have hdk1_ne : (d : ℝ) ^ k - 1 ≠ 0 := hdk1_pos.ne'
  have hpinv_val : ((Set.projIcc 0 1 zero_le_one ((d : ℝ)⁻¹) : unitInterval) : ℝ) = (d : ℝ)⁻¹ :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hinv_pos.le, hinv_le1⟩)
  have hqc_inv : qc d 1 k (Set.projIcc 0 1 zero_le_one ((d : ℝ)⁻¹)) = 0 :=
    qc_inv_d_eq_zero d hd hk _ hpinv_val
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hnhds : 𝓝[Set.Icc (0 : ℝ) ((d : ℝ)⁻¹) \ {(d : ℝ)⁻¹}] ((d : ℝ)⁻¹) =
      𝓝[Set.Ico (0 : ℝ) ((d : ℝ)⁻¹)] ((d : ℝ)⁻¹) := by
    congr 1
    ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ico]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hne⟩; exact ⟨hx0, lt_of_le_of_ne hx1 hne⟩
    · rintro ⟨hx0, hx1⟩; exact ⟨⟨hx0, hx1.le⟩, hx1.ne⟩
  rw [hnhds]
  let slopeL : ℝ → ℝ := fun x ↦ -(d : ℝ) / ((d : ℝ) ^ k * (1 - x ^ k))
  let slopeU : ℝ → ℝ := fun x ↦ -(d : ℝ) / ((d : ℝ) ^ k - x * (d : ℝ))
  have hlimL : Tendsto slopeL (𝓝[Set.Ico (0 : ℝ) ((d : ℝ)⁻¹)] ((d : ℝ)⁻¹))
      (𝓝 (-(d : ℝ) / ((d : ℝ) ^ k - 1))) := by
    have hcont : ContinuousAt slopeL ((d : ℝ)⁻¹) := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.mul (continuousAt_const.sub (continuous_pow k).continuousAt)) ?_
      have hpow_inv : ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hd_pos.ne', one_pow]
      have heq : (d : ℝ) ^ k * (1 - ((d : ℝ)⁻¹) ^ k) = (d : ℝ) ^ k - 1 := by
        linear_combination -hpow_inv
      rw [heq]
      exact hdk1_ne
    have hval : slopeL ((d : ℝ)⁻¹) = -(d : ℝ) / ((d : ℝ) ^ k - 1) := by
      dsimp [slopeL]
      have hpow_inv : ((d : ℝ)⁻¹) ^ k * (d : ℝ) ^ k = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hd_pos.ne', one_pow]
      have heq : (d : ℝ) ^ k * (1 - ((d : ℝ)⁻¹) ^ k) = (d : ℝ) ^ k - 1 := by
        linear_combination -hpow_inv
      rw [heq]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hlimU : Tendsto slopeU (𝓝[Set.Ico (0 : ℝ) ((d : ℝ)⁻¹)] ((d : ℝ)⁻¹))
      (𝓝 (-(d : ℝ) / ((d : ℝ) ^ k - 1))) := by
    have hcont : ContinuousAt slopeU ((d : ℝ)⁻¹) := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.sub (continuous_id.continuousAt.mul continuousAt_const)) ?_
      rw [inv_mul_cancel₀ hd_pos.ne']
      exact hdk1_ne
    have hval : slopeU ((d : ℝ)⁻¹) = -(d : ℝ) / ((d : ℝ) ^ k - 1) := by
      dsimp [slopeU]
      rw [inv_mul_cancel₀ hd_pos.ne']
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlimU hlimL ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx with ⟨hx0, hx_lt⟩
    have hx_le1 : x ≤ 1 := hx_lt.le.trans hinv_le1
    let px : unitInterval := Set.projIcc 0 1 zero_le_one x
    have hpx_val : (px : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0, hx_le1⟩)
    have hpx_le : (px : ℝ) ≤ 1 / (d : ℝ) ^ 1 := by
      rw [hpx_val, pow_one, one_div]; exact hx_lt.le
    have hub := thm_bounds_upper d hd zero_lt_one (by omega : 1 < k) px hpx_le
    rw [pow_one, hpx_val] at hub
    have hneg_sub : x - (d : ℝ)⁻¹ < 0 := sub_neg.mpr hx_lt
    have hlt1 : (d : ℝ) * x < 1 := by
      calc (d : ℝ) * x < (d : ℝ) * (d : ℝ)⁻¹ := mul_lt_mul_of_pos_left hx_lt hd_pos
        _ = 1 := mul_inv_cancel₀ hd_pos.ne'
    have hne1 : (d : ℝ) * x - 1 ≠ 0 := by linarith
    have hne1' : x * (d : ℝ) - 1 ≠ 0 := by linarith
    have hnum_eq : 1 - x * (d : ℝ) = -(d : ℝ) * (x - (d : ℝ)⁻¹) := by
      have h := mul_inv_cancel₀ hd_pos.ne'
      linear_combination -h
    simp only [slope, smul_eq_mul, vsub_eq_sub, hqc_inv, sub_zero]
    change slopeU x ≤ (x - (d : ℝ)⁻¹)⁻¹ * qc d 1 k px
    calc slopeU x
        = (x - (d : ℝ)⁻¹)⁻¹ * ((1 - x * (d : ℝ)) / ((d : ℝ) ^ k - x * (d : ℝ))) := by
            dsimp [slopeU]
            rw [hnum_eq]
            field_simp [hneg_sub.ne, hne1, hne1']
      _ ≤ (x - (d : ℝ)⁻¹)⁻¹ * qc d 1 k px :=
            mul_le_mul_of_nonpos_left hub (inv_nonpos.mpr hneg_sub.le)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx with ⟨hx0, hx_lt⟩
    have hx_le1 : x ≤ 1 := hx_lt.le.trans hinv_le1
    let px : unitInterval := Set.projIcc 0 1 zero_le_one x
    have hpx_val : (px : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0, hx_le1⟩)
    have hpx_le : (px : ℝ) ≤ 1 / (d : ℝ) := by
      rw [hpx_val, one_div]; exact hx_lt.le
    have hlb := thm_bounds_lower_of_l_eq_one d hd hk px hpx_le
    rw [hpx_val] at hlb
    have hneg_sub : x - (d : ℝ)⁻¹ < 0 := sub_neg.mpr hx_lt
    have hlt1 : (d : ℝ) * x < 1 := by
      calc (d : ℝ) * x < (d : ℝ) * (d : ℝ)⁻¹ := mul_lt_mul_of_pos_left hx_lt hd_pos
        _ = 1 := mul_inv_cancel₀ hd_pos.ne'
    have hne1 : (d : ℝ) * x - 1 ≠ 0 := by linarith
    have hne1' : x * (d : ℝ) - 1 ≠ 0 := by linarith
    have hnum_eq : 1 - x * (d : ℝ) = -(d : ℝ) * (x - (d : ℝ)⁻¹) := by
      have h := mul_inv_cancel₀ hd_pos.ne'
      linear_combination -h
    simp only [slope, smul_eq_mul, vsub_eq_sub, hqc_inv, sub_zero]
    change (x - (d : ℝ)⁻¹)⁻¹ * qc d 1 k px ≤ slopeL x
    calc (x - (d : ℝ)⁻¹)⁻¹ * qc d 1 k px
        ≤ (x - (d : ℝ)⁻¹)⁻¹ * ((1 - x * (d : ℝ)) / ((d : ℝ) ^ k * (1 - x ^ k))) :=
            mul_le_mul_of_nonpos_left hlb (inv_nonpos.mpr hneg_sub.le)
      _ = slopeL x := by
            dsimp [slopeL]
            rw [hnum_eq]
            field_simp [hneg_sub.ne, hne1, hne1']

end Line229Consequences

end Papers.arxiv_2510_03922
