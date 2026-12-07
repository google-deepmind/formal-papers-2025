module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Kim, James R. Luedtke, "On Integer
   Programming for the Binarized Neural Network Verification Problem", arXiv:2510.01525 (v1),
   https://arxiv.org/abs/2510.01525v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01525.Network

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Input-Layer Variable-Fixing Subproblems

Formalization of the closed-form and reduced characterizations for the input-layer (`ℓ = 1`)
variable-fixing subproblem over `X^0` under $\ell_1$, $\ell_\infty$, and $\ell_2$ perturbation
balls from `section3.tex` (Section 3.1) and
`appendix.tex` (Appendix A.4).

## Main declarations

- **$\ell_1$ closed form**: `greedyInputBoxMax`, `greedyInputBoxMax_mem_quantizedBox`,
  `dot_le_greedyInputBoxMax`, `l1_varFix_le_floor`, `exists_l1_varFix_attains_floor`,
  `sSup_l1_varFix_eq`, `BinarizedNetwork.sSup_l1_varFix_eq`.
- **$\ell_\infty$ repaired closed form & counterexample**: `linftyLiteralSol`, `linftyOptSol`,
  `linftyOptSol_mem_quantizedBox`, `linftyOptSol_lpNorm_top_le`, `linftyOptSol_maximizes`,
  `sSup_linfty_varFix_eq`, `BinarizedNetwork.sSup_linfty_varFix_eq`, `linftyCounterexampleNet`,
  `linfty_literal_formula_infeasible_counterexample`.
- **$\ell_2$ two-stage balanced characterization**: `l2DirSol`, `l2UnsatSet`,
  `l2DirSol_mem_quantizedBox`, `l2DirSol_mono`, `exists_l2DirSol_dominating`,
  `exists_balanced_l2_optimal`, `exists_twoStage_l2_optimal`,
  `twoStage_l2_maximal_subset_optimal`, `BinarizedNetwork.exists_twoStage_l2_optimal`,
  `BinarizedNetwork.twoStage_l2_maximal_subset_optimal`.

## Source correspondence

Corresponds to `section3.tex` (Section 3.1, $\ell_1$ input-layer
subproblem) and `appendix.tex` (Appendix A.4, $\ell_\infty$ and
$\ell_2$ input-layer subproblems) of `arXiv:2510.01525v1`. In the $\ell_1$ construction
`exists_l1_varFix_attains_floor`, componentwise monotonicity is stated non-strictly
(`xbar j ≤ xStar j` and `xStar j ≤ xbar j`) to handle boundary coordinates
$\bar{x}_j \in \{0, 1\}$ and small perturbation budgets $\lfloor q\varepsilon \rfloor$.

## Formalization Notes

In `arXiv:2510.01525v1`, Appendix A.4 (`appendix.tex`, $\ell_\infty$ case) states that setting
$x_j^0$ to $\min(\bar{x}_j + \varepsilon, 1)$ when $c_i W_{ij}^1 = 1$ and
$\max(\bar{x}_j - \varepsilon, 0)$ when $c_i W_{ij}^1 = -1$ is feasible in $X^0$, omitting the
quantization constraint $x^0 \in \frac{1}{q}\mathbb{Z}_+^{n^0}$. When
$q\varepsilon \notin \mathbb{Z}$, the literal formula `linftyLiteralSol` can leave `quantizedBox`
and overestimate the subproblem optimum (`linfty_literal_formula_infeasible_counterexample`).
`linftyOptSol` and `sSup_linfty_varFix_eq` formalize the repaired closed form using
$\lfloor q\varepsilon \rfloor / q$.
-/

public section

namespace Papers.arxiv_2510_01525

open Matrix
open scoped ENNReal

/-! ### Auxiliary lemmas for `SignType`, `quantizedBox`, and $\ell_p$ norms -/

section Helpers

private lemma cw_trichotomy {n : ℕ} (w : Fin n → SignType) {c : ℝ} (hc : c = -1 ∨ c = 1)
    (j : Fin n) :
    c * ((w j : ℤ) : ℝ) = 1 ∨ c * ((w j : ℤ) : ℝ) = -1 ∨
      (w j = 0 ∧ c * ((w j : ℤ) : ℝ) = 0) := by
  rcases hc with rfl | rfl <;> cases w j <;> simp

private lemma mul_cw_eq_of_one {c w a : ℝ} (h : c * w = 1) : c * (w * a) = a := by
  rw [← mul_assoc, h, one_mul]

private lemma mul_cw_eq_of_neg_one {c w a : ℝ} (h : c * w = -1) : c * (w * a) = -a := by
  rw [← mul_assoc, h]; ring

private lemma mul_cw_eq_zero {c w a : ℝ} (h : c * w = 0) : c * (w * a) = 0 := by
  rw [← mul_assoc, h, zero_mul]

private lemma cw_mul_sub_le_abs {n : ℕ} (w : Fin n → SignType) {c : ℝ} (hc : c = -1 ∨ c = 1)
    (j : Fin n) (a : ℝ) :
    c * ((w j : ℤ) : ℝ) * a ≤ |a| := by
  rcases cw_trichotomy w hc j with h1 | hm1 | ⟨_, h0⟩
  · rw [h1, one_mul]; exact le_abs_self a
  · rw [hm1]; linarith [neg_le_abs a]
  · rw [h0, zero_mul]; exact abs_nonneg a

private lemma nat_abs_div_q {k₁ k₂ q : ℕ} (hq : 0 < q) :
    |(k₁ : ℝ) / (q : ℝ) - (k₂ : ℝ) / (q : ℝ)| =
      ((Int.natAbs ((k₁ : ℤ) - (k₂ : ℤ)) : ℕ) : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← sub_div, abs_div, abs_of_pos hqpos]
  congr 1
  have hcast : (k₁ : ℝ) - (k₂ : ℝ) = (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma min_add_div_q_one {q k m : ℕ} (hq : 0 < q) :
    min ((k : ℝ) / (q : ℝ) + (m : ℝ) / (q : ℝ)) 1 =
      ((min (k + m) q : ℕ) : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← add_div, ← Nat.cast_add]
  rcases le_total (k + m) q with hle | hge
  · rw [min_eq_left hle, min_eq_left (div_le_one_of_le₀ (Nat.cast_le.mpr hle) hqpos.le)]
  · rw [min_eq_right hge, min_eq_right ((one_le_div hqpos).mpr (Nat.cast_le.mpr hge)),
      div_self hqpos.ne']

private lemma max_sub_div_q_zero {q k m : ℕ} (hq : 0 < q) :
    max ((k : ℝ) / (q : ℝ) - (m : ℝ) / (q : ℝ)) 0 = ((k - m : ℕ) : ℝ) / (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← sub_div]
  rcases le_total m k with hle | hge
  · rw [Nat.cast_sub hle, max_eq_left]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle)) hqpos.le
  · rw [Nat.sub_eq_zero_of_le hge, Nat.cast_zero, zero_div, max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hge)) hqpos.le

private lemma dirSol_mem_quantizedBox {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (c : ℝ)
    {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q) (z : Fin n → ℕ) :
    (fun j ↦
      if c * ((w j : ℤ) : ℝ) = 1 then min (xbar j + (z j : ℝ) / (q : ℝ)) 1
      else if c * ((w j : ℤ) : ℝ) = -1 then max (xbar j - (z j : ℝ) / (q : ℝ)) 0
      else xbar j) ∈ quantizedBox n q := by
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  refine (mem_quantizedBox_iff_div hq).mpr fun j ↦ ?_
  split_ifs
  · exact ⟨min (kbar j + z j) q, min_le_right _ _,
      by rw [(hkbar j).2]; exact min_add_div_q_one hq⟩
  · exact ⟨kbar j - z j, (Nat.sub_le _ _).trans (hkbar j).1,
      by rw [(hkbar j).2]; exact max_sub_div_q_zero hq⟩
  · exact ⟨kbar j, (hkbar j).1, (hkbar j).2⟩

private lemma lpNorm_top_le_iff {n : ℕ} {y : Fin n → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    lpNorm ⊤ y ≤ a ↔ ∀ j, |y j| ≤ a := by
  rw [lpNorm_top_eq]
  rcases isEmpty_or_nonempty (Fin n) with hem | hne
  · rw [Real.iSup_of_isEmpty]
    exact ⟨fun _ j ↦ isEmptyElim j, fun _ ↦ ha⟩
  · exact ciSup_le_iff (Set.Finite.bddAbove (Set.finite_range fun j ↦ |y j|))

private lemma abs_le_lpNorm_top {n : ℕ} (y : Fin n → ℝ) (j : Fin n) :
    |y j| ≤ lpNorm ⊤ y := by
  rw [lpNorm_top_eq]
  exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j ↦ |y j|)) j

private lemma lpNorm_two_le_lpNorm_two_iff {n : ℕ} (y₁ y₂ : Fin n → ℝ) :
    lpNorm 2 y₁ ≤ lpNorm 2 y₂ ↔ ∑ j, y₁ j ^ 2 ≤ ∑ j, y₂ j ^ 2 := by
  rw [lpNorm_two_eq, lpNorm_two_eq,
    Real.sqrt_le_sqrt_iff (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma quantized_lpNorm_one_eq_nat_sum_div {n q : ℕ} (hq : 0 < q)
    {kx kbar : Fin n → ℕ} {x xbar : Fin n → ℝ}
    (hx : ∀ j, x j = (kx j : ℝ) / (q : ℝ)) (hxbar : ∀ j, xbar j = (kbar j : ℝ) / (q : ℝ)) :
    lpNorm 1 (x - xbar) =
      ((∑ j, Int.natAbs ((kx j : ℤ) - (kbar j : ℤ)) : ℕ) : ℝ) / (q : ℝ) := by
  rw [lpNorm_one_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.sub_apply, hx j, hxbar j, nat_abs_div_q hq]

private lemma exists_nat_steps_of_le_sum {n : ℕ} (g : Fin n → ℕ) :
    ∀ m : ℕ, m ≤ ∑ j, g j → ∃ s : Fin n → ℕ, (∀ j, s j ≤ g j) ∧ ∑ j, s j = m
  | 0, _ => ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, by simp⟩
  | m + 1, hm => by
    obtain ⟨s, hle, hsum⟩ := exists_nat_steps_of_le_sum g m (Nat.le_of_succ_le hm)
    have hex : ∃ j₀ : Fin n, s j₀ < g j₀ := by
      by_contra hno
      push Not at hno
      have hge : ∑ j, g j ≤ ∑ j, s j := Finset.sum_le_sum fun j _ ↦ hno j
      omega
    obtain ⟨j₀, hj₀⟩ := hex
    refine ⟨fun j ↦ if j = j₀ then s j₀ + 1 else s j, fun j ↦ ?_, ?_⟩
    · dsimp only
      split_ifs with hj
      · subst hj; exact hj₀
      · exact hle j
    · have hadd :
          ∑ j : Fin n, (if j = j₀ then s j₀ + 1 else s j) =
            ∑ j : Fin n, (s j + if j = j₀ then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · subst hj; ring
        · ring
      rw [hadd, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hsum]

private lemma sum_update_pair {n : ℕ} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (f g : Fin n → ℕ)
    (hrest : ∀ j, j ≠ j₁ → j ≠ j₂ → g j = f j) :
    ∑ j, g j + f j₁ + f j₂ = ∑ j, f j + g j₁ + g j₂ := by
  have hj₂_mem : j₂ ∈ Finset.univ.erase j₁ :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hsplit : ∀ h : Fin n → ℕ,
      ∑ j, h j = h j₁ + h j₂ + ∑ j ∈ (Finset.univ.erase j₁).erase j₂, h j := by
    intro h
    rw [← Finset.add_sum_erase Finset.univ h (Finset.mem_univ j₁),
      ← Finset.add_sum_erase (Finset.univ.erase j₁) h hj₂_mem]
    ring
  have hrest_sum :
      ∑ j ∈ (Finset.univ.erase j₁).erase j₂, g j =
        ∑ j ∈ (Finset.univ.erase j₁).erase j₂, f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ j₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    exact hrest j hj1 hj2
  rw [hsplit g, hsplit f, hrest_sum]
  ring

end Helpers

/-! ### Case $p = 1$: closed-form input-layer subproblem -/

section L1Subproblem

/-- Box-maximizing vector $\hat{x}$ for the input-layer variable-fixing objective
$c \sum_j w_j x_j$ over $[0, 1]^n$, preserving nominal coordinates where $c w_j \notin \{-1, 1\}$.
-/
@[expose]
noncomputable def greedyInputBoxMax {n : ℕ} (w : Fin n → SignType) (c : ℝ)
    (xbar : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦
    if c * ((w j : ℤ) : ℝ) = 1 then 1
    else if c * ((w j : ℤ) : ℝ) = -1 then 0
    else xbar j

lemma greedyInputBoxMax_def {n : ℕ} (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ) :
    greedyInputBoxMax w c xbar =
      fun j ↦
        if c * ((w j : ℤ) : ℝ) = 1 then 1
        else if c * ((w j : ℤ) : ℝ) = -1 then 0
        else xbar j :=
  rfl

@[simp, grind =]
lemma greedyInputBoxMax_apply {n : ℕ} (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (j : Fin n) :
    greedyInputBoxMax w c xbar j =
      if c * ((w j : ℤ) : ℝ) = 1 then 1
      else if c * ((w j : ℤ) : ℝ) = -1 then 0
      else xbar j :=
  rfl

/-- `greedyInputBoxMax` lies in `quantizedBox n q` whenever `0 < q` and `xbar` does. -/
theorem greedyInputBoxMax_mem_quantizedBox {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType)
    (c : ℝ) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q) :
    greedyInputBoxMax w c xbar ∈ quantizedBox n q := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  refine (mem_quantizedBox_iff_div hq).mpr fun j ↦ ?_
  rw [greedyInputBoxMax_apply]
  split_ifs
  · exact ⟨q, le_rfl, by simp [hqne]⟩
  · exact ⟨0, Nat.zero_le q, by simp⟩
  · exact ⟨kbar j, (hkbar j).1, (hkbar j).2⟩

/-- Pointwise and box upper bound on $c \sum_j w_j x_j$ over $x \in [0, 1]^n$, attained by
`greedyInputBoxMax` whenever $c \in \{-1, 1\}$. -/
theorem dot_le_greedyInputBoxMax {n : ℕ} (w : Fin n → SignType) {c : ℝ} (hc : c = -1 ∨ c = 1)
    (xbar : Fin n → ℝ) {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) :
    c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ ∑ j, max (c * ((w j : ℤ) : ℝ)) 0 ∧
      ∑ j, max (c * ((w j : ℤ) : ℝ)) 0 =
        c * ∑ j, ((w j : ℤ) : ℝ) * greedyInputBoxMax w c xbar j := by
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hx0, hx1⟩ := hx j
    rcases le_total 0 (c * ((w j : ℤ) : ℝ)) with hpos | hneg
    · calc
        c * (((w j : ℤ) : ℝ) * x j) = (c * ((w j : ℤ) : ℝ)) * x j := by ring
        _ ≤ (c * ((w j : ℤ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left hx1 hpos
        _ = c * ((w j : ℤ) : ℝ) := mul_one _
        _ ≤ max (c * ((w j : ℤ) : ℝ)) 0 := le_max_left _ _
    · calc
        c * (((w j : ℤ) : ℝ) * x j) = (c * ((w j : ℤ) : ℝ)) * x j := by ring
        _ ≤ (c * ((w j : ℤ) : ℝ)) * 0 := mul_le_mul_of_nonpos_left hx0 hneg
        _ = 0 := mul_zero _
        _ ≤ max (c * ((w j : ℤ) : ℝ)) 0 := le_max_right _ _
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [greedyInputBoxMax_apply]
    split_ifs with h1 hm1
    · rw [mul_cw_eq_of_one h1, h1]; norm_num
    · rw [mul_zero, hm1]; norm_num
    · rcases cw_trichotomy w hc j with h | h | ⟨_, h0⟩
      · exact False.elim (h1 h)
      · exact False.elim (hm1 h)
      · rw [mul_cw_eq_zero h0, h0, max_self]

/-- Floor upper bound on the $\ell_1$ input-layer variable-fixing objective for quantized points
`x ∈ quantizedBox n q` within $\ell_1$ distance `ε` of `xbar`. -/
theorem l1_varFix_le_floor {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} {x : Fin n → ℝ} (hx : x ∈ quantizedBox n q) (hnorm : lpNorm 1 (x - xbar) ≤ ε) :
    c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
      (Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ) + c * ∑ j, ((w j : ℤ) : ℝ) * xbar j := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  obtain ⟨kx, hkx⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hx)
  let M : ℕ := ∑ j, Int.natAbs ((kx j : ℤ) - (kbar j : ℤ))
  have hnorm_eq : lpNorm 1 (x - xbar) = (M : ℝ) / (q : ℝ) :=
    quantized_lpNorm_one_eq_nat_sum_div hq (fun j ↦ (hkx j).2) (fun j ↦ (hkbar j).2)
  have hM_le_mul : (M : ℝ) ≤ (q : ℝ) * ε := by
    have h1 : (M : ℝ) / (q : ℝ) ≤ ε := by rwa [← hnorm_eq]
    calc
      (M : ℝ) = (q : ℝ) * ((M : ℝ) / (q : ℝ)) := by field_simp
      _ ≤ (q : ℝ) * ε := mul_le_mul_of_nonneg_left h1 hqpos.le
  have hM_le_floor : M ≤ Nat.floor ((q : ℝ) * ε) := Nat.le_floor hM_le_mul
  have hnorm_le_floor : lpNorm 1 (x - xbar) ≤ (Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ) := by
    rw [hnorm_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hM_le_floor) hqpos.le
  have hdiff :
      c * ∑ j, ((w j : ℤ) : ℝ) * x j =
        ∑ j, c * ((w j : ℤ) : ℝ) * (x j - xbar j) + c * ∑ j, ((w j : ℤ) : ℝ) * xbar j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_le : ∑ j, c * ((w j : ℤ) : ℝ) * (x j - xbar j) ≤ lpNorm 1 (x - xbar) := by
    rw [lpNorm_one_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact cw_mul_sub_le_abs w hc j (x j - xbar j)
  linarith

/-- When `ε < lpNorm 1 (greedyInputBoxMax w c xbar - xbar)`, the quantized $\ell_1$ floor bound is
attained by a constructive feasible vector `xStar ∈ quantizedBox n q` whose coordinates move
monotonically toward `greedyInputBoxMax`. -/
theorem exists_l1_varFix_attains_floor {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} (hε : 0 ≤ ε) (hlt : ε < lpNorm 1 (greedyInputBoxMax w c xbar - xbar)) :
    ∃ xStar ∈ quantizedBox n q,
      lpNorm 1 (xStar - xbar) = (Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ) ∧
        lpNorm 1 (xStar - xbar) ≤ ε ∧
        (∀ j, w j = 0 → xStar j = xbar j) ∧
        (∀ j, c * ((w j : ℤ) : ℝ) = 1 → xbar j ≤ xStar j) ∧
        (∀ j, c * ((w j : ℤ) : ℝ) = -1 → xStar j ≤ xbar j) ∧
        c * ∑ j, ((w j : ℤ) : ℝ) * xStar j =
          (Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ) + c * ∑ j, ((w j : ℤ) : ℝ) * xbar j := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  let g : Fin n → ℕ := fun j ↦
    if c * ((w j : ℤ) : ℝ) = 1 then q - kbar j
    else if c * ((w j : ℤ) : ℝ) = -1 then kbar j else 0
  have hgreedy_norm :
      lpNorm 1 (greedyInputBoxMax w c xbar - xbar) = ((∑ j, g j : ℕ) : ℝ) / (q : ℝ) := by
    rw [lpNorm_one_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Pi.sub_apply, greedyInputBoxMax_apply]; dsimp only [g]
    have hk_le : kbar j ≤ q := (hkbar j).1
    split_ifs
    · rw [(hkbar j).2, show 1 - (kbar j : ℝ) / (q : ℝ) = ((q - kbar j : ℕ) : ℝ) / (q : ℝ) by
        rw [Nat.cast_sub hk_le]; field_simp, abs_of_nonneg (by positivity)]
    · rw [(hkbar j).2, zero_sub, abs_neg, abs_div, Nat.abs_cast, abs_of_pos hqpos]
    · rw [sub_self, abs_zero, Nat.cast_zero, zero_div]
  let m : ℕ := Nat.floor ((q : ℝ) * ε)
  have hm_le_sum : m ≤ ∑ j, g j := by
    have hm_lt_real : (m : ℝ) < ((∑ j, g j : ℕ) : ℝ) := calc
      (m : ℝ) ≤ (q : ℝ) * ε := Nat.floor_le (mul_nonneg hqpos.le hε)
      _ < (q : ℝ) * lpNorm 1 (greedyInputBoxMax w c xbar - xbar) := mul_lt_mul_of_pos_left hlt hqpos
      _ = ((∑ j, g j : ℕ) : ℝ) := by rw [hgreedy_norm]; field_simp
    exact Nat.le_of_lt (Nat.cast_lt.mp hm_lt_real)
  obtain ⟨s, hs_le, hs_sum⟩ := exists_nat_steps_of_le_sum g m hm_le_sum
  let kStar : Fin n → ℕ := fun j ↦
    if c * ((w j : ℤ) : ℝ) = 1 then kbar j + s j
    else if c * ((w j : ℤ) : ℝ) = -1 then kbar j - s j else kbar j
  let xStar : Fin n → ℝ := fun j ↦ (kStar j : ℝ) / (q : ℝ)
  have hxStar_mem : xStar ∈ quantizedBox n q := (mem_quantizedBox_iff_div hq).mpr fun j ↦
    ⟨kStar j, (by have hk_le := (hkbar j).1; have hsj := hs_le j; dsimp only [kStar, g] at hsj ⊢
                  split_ifs at hsj ⊢ <;> omega), rfl⟩
  have habs_coord : ∀ j, |xStar j - xbar j| = (s j : ℝ) / (q : ℝ) := fun j ↦ by
    have hsj := hs_le j; dsimp only [xStar, kStar, g] at hsj ⊢; split_ifs at hsj ⊢
    · rw [(hkbar j).2, Nat.cast_add, add_div, add_sub_cancel_left]
      exact abs_of_nonneg (by positivity)
    · rw [(hkbar j).2, Nat.cast_sub hsj, sub_div, sub_sub_cancel_left, abs_neg]
      exact abs_of_nonneg (by positivity)
    · have hs0 : s j = 0 := Nat.eq_zero_of_le_zero hsj
      rw [(hkbar j).2, sub_self, abs_zero, hs0, Nat.cast_zero, zero_div]
  have hnorm_eq : lpNorm 1 (xStar - xbar) = (m : ℝ) / (q : ℝ) := by
    rw [lpNorm_one_eq]
    simp only [Pi.sub_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ habs_coord j, ← Finset.sum_div, ← Nat.cast_sum, hs_sum]
  have hnorm_le : lpNorm 1 (xStar - xbar) ≤ ε := by
    rw [hnorm_eq]
    calc (m : ℝ) / (q : ℝ) ≤ ((q : ℝ) * ε) / (q : ℝ) :=
          div_le_div_of_nonneg_right (Nat.floor_le (mul_nonneg hqpos.le hε)) hqpos.le
      _ = ε := by field_simp
  have hw0 : ∀ j, w j = 0 → xStar j = xbar j := fun j hj ↦ by
    have hcw0 : c * ((w j : ℤ) : ℝ) = 0 := by simp [hj]
    dsimp only [xStar, kStar]; split_ifs <;> [linarith; linarith; exact (hkbar j).2.symm]
  have hpos : ∀ j, c * ((w j : ℤ) : ℝ) = 1 → xbar j ≤ xStar j := fun j hj ↦ by
    dsimp only [xStar, kStar]; split_ifs; rw [(hkbar j).2]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hqpos.le
  have hneg : ∀ j, c * ((w j : ℤ) : ℝ) = -1 → xStar j ≤ xbar j := fun j hj ↦ by
    dsimp only [xStar, kStar]; split_ifs
    · linarith
    · rw [(hkbar j).2]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hqpos.le
  have hobj : c * ∑ j, ((w j : ℤ) : ℝ) * xStar j =
      (m : ℝ) / (q : ℝ) + c * ∑ j, ((w j : ℤ) : ℝ) * xbar j := by
    have hterm : ∀ j, c * ((w j : ℤ) : ℝ) * (xStar j - xbar j) = (s j : ℝ) / (q : ℝ) := fun j ↦ by
      have hsj := hs_le j; dsimp only [xStar, kStar, g] at hsj ⊢; split_ifs at hsj ⊢ with h1 hm1
      · rw [(hkbar j).2, h1, one_mul, Nat.cast_add, add_div, add_sub_cancel_left]
      · rw [(hkbar j).2, hm1, Nat.cast_sub hsj, sub_div, sub_sub_cancel_left]; ring
      · rcases cw_trichotomy w hc j with h | h | ⟨_, h0⟩
        · exact False.elim (h1 h)
        · exact False.elim (hm1 h)
        · have hs0 : s j = 0 := Nat.eq_zero_of_le_zero hsj
          rw [h0, zero_mul, hs0, Nat.cast_zero, zero_div]
    have hdiff_sum : ∑ j, c * ((w j : ℤ) : ℝ) * (xStar j - xbar j) = (m : ℝ) / (q : ℝ) := by
      rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_div, ← Nat.cast_sum, hs_sum]
    have hlin : c * ∑ j, ((w j : ℤ) : ℝ) * xStar j =
        ∑ j, c * ((w j : ℤ) : ℝ) * (xStar j - xbar j) + c * ∑ j, ((w j : ℤ) : ℝ) * xbar j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  exact ⟨xStar, hxStar_mem, hnorm_eq, hnorm_le, hw0, hpos, hneg, hobj⟩

/-- Exact closed-form optimal value of the $\ell_1$ input-layer variable-fixing subproblem over
`{x ∈ quantizedBox n q | lpNorm 1 (x - xbar) ≤ ε}`. -/
theorem sSup_l1_varFix_eq {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j) ''
        {x ∈ quantizedBox n q | lpNorm 1 (x - xbar) ≤ ε}) =
      min (∑ j, max (c * ((w j : ℤ) : ℝ)) 0)
        ((Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ) + c * ∑ j, ((w j : ℤ) : ℝ) * xbar j) := by
  let S : Set (Fin n → ℝ) := {x ∈ quantizedBox n q | lpNorm 1 (x - xbar) ≤ ε}
  let obj : (Fin n → ℝ) → ℝ := fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j
  have hS_ne : S.Nonempty := ⟨xbar, hxbar, by simpa only [sub_self, lpNorm_zero] using hε⟩
  have hS_fin : S.Finite := (quantizedBox_finite n hq).subset fun _ hx ↦ hx.1
  have hImg_ne : (obj '' S).Nonempty := hS_ne.image obj
  have hImg_bdd : BddAbove (obj '' S) := (hS_fin.image obj).bddAbove
  refine le_antisymm ?_ ?_
  · refine csSup_le hImg_ne ?_
    rintro _ ⟨x, ⟨hxbox, hxnorm⟩, rfl⟩
    refine le_min ?_ ?_
    · exact (dot_le_greedyInputBoxMax w hc xbar hxbox.1).1
    · exact l1_varFix_le_floor hq w hc hxbar hxbox hxnorm
  · by_cases hcase : lpNorm 1 (greedyInputBoxMax w c xbar - xbar) ≤ ε
    · have hmem : greedyInputBoxMax w c xbar ∈ S :=
        ⟨greedyInputBoxMax_mem_quantizedBox hq w c hxbar, hcase⟩
      have hval : obj (greedyInputBoxMax w c xbar) = ∑ j, max (c * ((w j : ℤ) : ℝ)) 0 :=
        (dot_le_greedyInputBoxMax w hc xbar (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).2.symm
      refine (min_le_left _ _).trans ?_
      rw [← hval]
      exact le_csSup hImg_bdd ⟨greedyInputBoxMax w c xbar, hmem, rfl⟩
    · obtain ⟨xStar, hxStar_mem, _, hxStar_le, _, _, _, hxStar_obj⟩ :=
        exists_l1_varFix_attains_floor hq w hc hxbar hε (lt_of_not_ge hcase)
      refine (min_le_right _ _).trans ?_
      rw [← hxStar_obj]
      exact le_csSup hImg_bdd ⟨xStar, ⟨hxStar_mem, hxStar_le⟩, rfl⟩

/-- `BinarizedNetwork` specialization of `sSup_l1_varFix_eq` over `net.perturbedInputs q 1 xbar ε`
for an input-layer neuron `i`. -/
theorem BinarizedNetwork.sSup_l1_varFix_eq {L q : ℕ} (net : BinarizedNetwork (L + 1))
    (hq : 0 < q) (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun x ↦ c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x j) ''
        net.perturbedInputs q 1 xbar ε) =
      min (∑ j, max (c * ((net.weight 0 i j : ℤ) : ℝ)) 0)
        ((Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ) +
          c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * xbar j) :=
  _root_.Papers.arxiv_2510_01525.sSup_l1_varFix_eq hq (net.weight 0 i) hc hxbar hε

end L1Subproblem

/-! ### Case $p = \infty$: repaired closed form and literal-formula counterexample -/

section LinftySubproblem

/-- Unrounded $\ell_\infty$ input-layer coordinate formula using the radius `ε` directly without
quantizing steps to `1 / q`. -/
@[expose]
noncomputable def linftyLiteralSol {n : ℕ} (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (ε : ℝ) : Fin n → ℝ :=
  fun j ↦
    if c * ((w j : ℤ) : ℝ) = 1 then min (xbar j + ε) 1
    else if c * ((w j : ℤ) : ℝ) = -1 then max (xbar j - ε) 0
    else xbar j

lemma linftyLiteralSol_def {n : ℕ} (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (ε : ℝ) :
    linftyLiteralSol w c xbar ε =
      fun j ↦
        if c * ((w j : ℤ) : ℝ) = 1 then min (xbar j + ε) 1
        else if c * ((w j : ℤ) : ℝ) = -1 then max (xbar j - ε) 0
        else xbar j :=
  rfl

@[simp, grind =]
lemma linftyLiteralSol_apply {n : ℕ} (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (ε : ℝ) (j : Fin n) :
    linftyLiteralSol w c xbar ε j =
      if c * ((w j : ℤ) : ℝ) = 1 then min (xbar j + ε) 1
      else if c * ((w j : ℤ) : ℝ) = -1 then max (xbar j - ε) 0
      else xbar j :=
  rfl

/-- Repaired $\ell_\infty$ optimal solution using the quantized radius
$\lfloor q\varepsilon \rfloor / q$ so that every coordinate lies in `quantizedBox n q`. -/
@[expose]
noncomputable def linftyOptSol {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ)
    (xbar : Fin n → ℝ) (ε : ℝ) : Fin n → ℝ :=
  linftyLiteralSol w c xbar ((Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ))

lemma linftyOptSol_def {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (ε : ℝ) :
    linftyOptSol q w c xbar ε =
      linftyLiteralSol w c xbar ((Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ)) :=
  rfl

@[simp, grind =]
lemma linftyOptSol_apply {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (ε : ℝ) (j : Fin n) :
    linftyOptSol q w c xbar ε j =
      linftyLiteralSol w c xbar ((Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ)) j :=
  rfl

/-- `linftyOptSol` always lies in `quantizedBox n q` when `0 < q` and `xbar ∈ quantizedBox n q`. -/
theorem linftyOptSol_mem_quantizedBox {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (c : ℝ)
    {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q) (ε : ℝ) :
    linftyOptSol q w c xbar ε ∈ quantizedBox n q :=
  dirSol_mem_quantizedBox hq w c hxbar (fun _ ↦ Nat.floor ((q : ℝ) * ε))

/-- `linftyOptSol` satisfies the $\ell_\infty$ perturbation bound `lpNorm ⊤ (sol - xbar) ≤ ε`
whenever `0 < q`, `xbar ∈ quantizedBox n q`, and `0 ≤ ε`. -/
theorem linftyOptSol_lpNorm_top_le {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (c : ℝ)
    {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q) {ε : ℝ} (hε : 0 ≤ ε) :
    lpNorm ⊤ (linftyOptSol q w c xbar ε - xbar) ≤ ε := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let δ : ℝ := (Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ ε := by
    have hqε : 0 ≤ (q : ℝ) * ε := mul_nonneg hqpos.le hε
    calc
      δ ≤ ((q : ℝ) * ε) / (q : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hqε) hqpos.le
      _ = ε := by field_simp
  refine (lpNorm_top_le_iff hε).mpr fun j ↦ ?_
  obtain ⟨hx0, hx1⟩ := hxbar.1 j
  rw [Pi.sub_apply, linftyOptSol_apply, linftyLiteralSol_apply]
  split_ifs
  · have hge : xbar j ≤ min (xbar j + δ) 1 := le_min (by linarith) hx1
    have hle : min (xbar j + δ) 1 - xbar j ≤ δ := by linarith [min_le_left (xbar j + δ) 1]
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    exact hle.trans hδ_le
  · have hle : max (xbar j - δ) 0 ≤ xbar j := max_le (by linarith) hx0
    have hge : xbar j - max (xbar j - δ) 0 ≤ δ := by linarith [le_max_left (xbar j - δ) 0]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
    exact hge.trans hδ_le
  · rw [sub_self, abs_zero]
    exact hε

/-- `linftyOptSol` maximizes $c \sum_j w_j x_j$ over all quantized points `x ∈ quantizedBox n q`
satisfying `lpNorm ⊤ (x - xbar) ≤ ε`. -/
theorem linftyOptSol_maximizes {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} {x : Fin n → ℝ} (hx : x ∈ quantizedBox n q) (hnorm : lpNorm ⊤ (x - xbar) ≤ ε) :
    c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
      c * ∑ j, ((w j : ℤ) : ℝ) * linftyOptSol q w c xbar ε j := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  obtain ⟨kx, hkx⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hx)
  let δ : ℝ := (Nat.floor ((q : ℝ) * ε) : ℝ) / (q : ℝ)
  have hcoord_le : ∀ j, |x j - xbar j| ≤ δ := by
    intro j
    let d : ℕ := Int.natAbs ((kx j : ℤ) - (kbar j : ℤ))
    have habs_eq : |x j - xbar j| = (d : ℝ) / (q : ℝ) := by
      rw [(hkx j).2, (hkbar j).2]
      exact nat_abs_div_q hq
    have habs_le : |x j - xbar j| ≤ ε := (abs_le_lpNorm_top (x - xbar) j).trans hnorm
    have hd_le_mul : (d : ℝ) ≤ (q : ℝ) * ε := by
      have h1 : (d : ℝ) / (q : ℝ) ≤ ε := by rwa [← habs_eq]
      calc
        (d : ℝ) = (q : ℝ) * ((d : ℝ) / (q : ℝ)) := by field_simp
        _ ≤ (q : ℝ) * ε := mul_le_mul_of_nonneg_left h1 hqpos.le
    rw [habs_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_floor hd_le_mul)) hqpos.le
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have habs_j := abs_le.mp (hcoord_le j)
  obtain ⟨hx0, hx1⟩ := hx.1 j
  rw [linftyOptSol_apply, linftyLiteralSol_apply]
  split_ifs with h1 hm1
  · have hx_le : x j ≤ min (xbar j + δ) 1 := le_min (by linarith [habs_j.2]) hx1
    rw [mul_cw_eq_of_one h1, mul_cw_eq_of_one h1]
    exact hx_le
  · have hx_ge : max (xbar j - δ) 0 ≤ x j := max_le (by linarith [habs_j.1]) hx0
    rw [mul_cw_eq_of_neg_one hm1, mul_cw_eq_of_neg_one hm1]
    linarith
  · rcases cw_trichotomy w hc j with h | h | ⟨_, h0⟩
    · exact False.elim (h1 h)
    · exact False.elim (hm1 h)
    · rw [mul_cw_eq_zero h0, mul_cw_eq_zero h0]

/-- Exact closed-form optimal value of the $\ell_\infty$ input-layer variable-fixing subproblem over
`{x ∈ quantizedBox n q | lpNorm ⊤ (x - xbar) ≤ ε}`. -/
theorem sSup_linfty_varFix_eq {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j) ''
        {x ∈ quantizedBox n q | lpNorm ⊤ (x - xbar) ≤ ε}) =
      c * ∑ j, ((w j : ℤ) : ℝ) * linftyOptSol q w c xbar ε j := by
  let S : Set (Fin n → ℝ) := {x ∈ quantizedBox n q | lpNorm ⊤ (x - xbar) ≤ ε}
  let obj : (Fin n → ℝ) → ℝ := fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j
  have hS_ne : S.Nonempty := ⟨xbar, hxbar, by simpa only [sub_self, lpNorm_zero] using hε⟩
  have hS_fin : S.Finite := (quantizedBox_finite n hq).subset fun _ hx ↦ hx.1
  refine le_antisymm ?_ ?_
  · refine csSup_le (hS_ne.image obj) ?_
    rintro _ ⟨x, ⟨hxbox, hxnorm⟩, rfl⟩
    exact linftyOptSol_maximizes hq w hc hxbar hxbox hxnorm
  · refine le_csSup (hS_fin.image obj).bddAbove ?_
    exact ⟨linftyOptSol q w c xbar ε,
      ⟨linftyOptSol_mem_quantizedBox hq w c hxbar ε,
        linftyOptSol_lpNorm_top_le hq w c hxbar hε⟩, rfl⟩

/-- `BinarizedNetwork` specialization of `sSup_linfty_varFix_eq` over
`net.perturbedInputs q ⊤ xbar ε`. -/
theorem BinarizedNetwork.sSup_linfty_varFix_eq {L q : ℕ} (net : BinarizedNetwork (L + 1))
    (hq : 0 < q) (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    sSup ((fun x ↦ c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x j) ''
        net.perturbedInputs q ⊤ xbar ε) =
      c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * linftyOptSol q (net.weight 0 i) c xbar ε j :=
  _root_.Papers.arxiv_2510_01525.sSup_linfty_varFix_eq hq (net.weight 0 i) hc hxbar hε

/-- Concrete 1-hidden-layer BNN witnessing the $\ell_\infty$ rounding discrepancy: hidden neuron `0`
has weights `![1, 1]` and bias `0`. -/
@[expose]
def linftyCounterexampleNet : BinarizedNetwork 1 where
  width := ![2, 2, 2]
  weight
    | ⟨0, _⟩ => ![![1, 1], ![-1, 1]]
    | ⟨1, _⟩ => ![![1, -1], ![-1, 1]]
  bias
    | ⟨0, _⟩ => ![0, 1]
    | ⟨1, _⟩ => ![1, -1]

/-- Counterexample showing that the literal $\ell_\infty$ formula `linftyLiteralSol` can leave
`quantizedBox 2 2` and fail the variable-fixing threshold test when `q * ε ∉ ℤ`, whereas
`linftyOptSol` remains feasible and certifies the valid fixing on `linftyCounterexampleNet`. -/
theorem linfty_literal_formula_infeasible_counterexample :
    let w : Fin 2 → SignType := ![1, 1]
    let xbar : Fin 2 → ℝ := ![1 / 2, 0]
    let c : ℝ := 1
    let ε : ℝ := 1 / 4
    xbar ∈ quantizedBox 2 2 ∧
      linftyLiteralSol w c xbar ε ∉ quantizedBox 2 2 ∧
      c * refThresholdInput 2 w 0 / 2 <
        c * ∑ j, ((w j : ℤ) : ℝ) * linftyLiteralSol w c xbar ε j ∧
      c * ∑ j, ((w j : ℤ) : ℝ) * linftyOptSol 2 w c xbar ε j ≤
        c * refThresholdInput 2 w 0 / 2 ∧
      (∀ x ∈ linftyCounterexampleNet.perturbedInputs 2 ⊤ xbar ε,
        linftyCounterexampleNet.evalLayer x (0 : Fin 1).succ
          ⟨0, by simp [linftyCounterexampleNet]⟩ = 0) := by
  intro w xbar c ε
  have hxbar_mem : xbar ∈ quantizedBox 2 2 :=
    (mem_quantizedBox_iff_div (by norm_num)).mpr fun j ↦ by
      fin_cases j <;> [exact ⟨1, by decide, by dsimp [xbar]; norm_num⟩;
        exact ⟨0, by decide, by dsimp [xbar]; norm_num⟩]
  have hcw0 : c * ((w 0 : ℤ) : ℝ) = 1 := by simp [c, w]
  have hcw1 : c * ((w 1 : ℤ) : ℝ) = 1 := by simp [c, w]
  have hlit0 : linftyLiteralSol w c xbar ε 0 = 3 / 4 := by
    rw [linftyLiteralSol_apply, ite_eq_left_of_eq_true _ _ (eq_true hcw0)]
    dsimp [xbar, ε]; norm_num
  have hlit1 : linftyLiteralSol w c xbar ε 1 = 1 / 4 := by
    rw [linftyLiteralSol_apply, ite_eq_left_of_eq_true _ _ (eq_true hcw1)]
    dsimp [xbar, ε]; norm_num
  have hlit_not_mem : linftyLiteralSol w c xbar ε ∉ quantizedBox 2 2 := by
    intro hmem
    obtain ⟨k, _, hk_eq⟩ := (mem_quantizedBox_iff_div (by norm_num)).mp hmem 0
    rw [hlit0] at hk_eq; norm_num at hk_eq
    have hk_int : (3 : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
    omega
  have href : refThresholdInput 2 w 0 = 3 / 2 := by
    rw [refThresholdInput_def, Fin.sum_univ_two]
    have : ((w 0 : ℤ) : ℝ) + ((w 1 : ℤ) : ℝ) = 2 := by simp [w]; norm_num
    rw [this]; norm_num
  have hlit_obj : c * ∑ j, ((w j : ℤ) : ℝ) * linftyLiteralSol w c xbar ε j = 1 := by
    rw [Fin.sum_univ_two, hlit0, hlit1]; dsimp only [c, w]; norm_num
  have hfloor : Nat.floor (((2 : ℕ) : ℝ) * ε) = 0 :=
    Nat.floor_eq_zero.mpr (by dsimp only [ε]; norm_num)
  have hopt_eq : linftyOptSol 2 w c xbar ε = xbar := by
    funext j
    rw [linftyOptSol_apply, hfloor, Nat.cast_zero, zero_div, linftyLiteralSol_apply]
    fin_cases j <;> dsimp [w, c, xbar] <;> norm_num
  have hopt_obj : c * ∑ j, ((w j : ℤ) : ℝ) * linftyOptSol 2 w c xbar ε j = 1 / 2 := by
    rw [hopt_eq, Fin.sum_univ_two]
    change (1 : ℝ) * (((w 0 : ℤ) : ℝ) * (![1 / 2, 0] : Fin 2 → ℝ) 0 +
      ((w 1 : ℤ) : ℝ) * (![1 / 2, 0] : Fin 2 → ℝ) 1) = 1 / 2
    simp only [w]; norm_num
  have hlit_gt : c * refThresholdInput 2 w 0 / 2 <
      c * ∑ j, ((w j : ℤ) : ℝ) * linftyLiteralSol w c xbar ε j := by
    rw [href, hlit_obj]; dsimp only [c]; norm_num
  have hopt_le : c * ∑ j, ((w j : ℤ) : ℝ) * linftyOptSol 2 w c xbar ε j ≤
      c * refThresholdInput 2 w 0 / 2 := by
    rw [href, hopt_obj]; dsimp only [c]; norm_num
  have hfix : ∀ x ∈ linftyCounterexampleNet.perturbedInputs 2 ⊤ xbar ε,
      linftyCounterexampleNet.evalLayer x (0 : Fin 1).succ
        ⟨0, by simp [linftyCounterexampleNet]⟩ = 0 := by
    intro x hx
    have hdot_le : 2 * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ refThresholdInput 2 w 0 := by
      have h1 := (linftyOptSol_maximizes (by norm_num) w (Or.inr rfl) hxbar_mem hx.1 hx.2).trans
        hopt_le
      dsimp only [c] at h1; linarith
    have hq_coords : ∀ j, ∃ k : ℤ, (k : ℝ) = ((2 : ℕ) : ℝ) * x j := fun j ↦ by
      obtain ⟨k, _, hxk⟩ := (mem_quantizedBox_iff_div (by norm_num)).mp hx.1 j
      exact ⟨(k : ℤ), by rw [hxk]; push_cast; field_simp⟩
    have hlt_aff : ∑ j, ((w j : ℤ) : ℝ) * (2 * x j - 1) + ((0 : ℤ) : ℝ) < 0 := by
      refine (two_mul_dot_le_refThresholdInput_sub_iff (by norm_num) w 0 hq_coords).mp ?_
      rw [href] at hdot_le ⊢
      choose y hy using hq_coords
      have hY : ((∑ j, (w j : ℤ) * y j : ℤ) : ℝ) = ((2 : ℕ) : ℝ) * ∑ j, ((w j : ℤ) : ℝ) * x j := by
        simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hy j]; ring
      have h2Y : (2 * (∑ j, (w j : ℤ) * y j) : ℤ) ≤ 3 := by
        have : (2 : ℝ) * ((∑ j, (w j : ℤ) * y j : ℤ) : ℝ) ≤ 3 := by
          rw [hY]; norm_num at hdot_le ⊢; linarith
        exact_mod_cast this
      have hY1 : ((∑ j, (w j : ℤ) * y j : ℤ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : _ ≤ (1 : ℤ))
      norm_num at hY hY1 ⊢; linarith
    rw [BinarizedNetwork.evalLayer_succ]
    change binaryStep (linftyCounterexampleNet.layerAffine 0 x
      ⟨0, by simp [linftyCounterexampleNet]⟩) = 0
    rw [BinarizedNetwork.layerAffine_apply]
    exact binaryStep_neg hlt_aff
  exact ⟨hxbar_mem, hlit_not_mem, hlit_gt, hopt_le, hfix⟩

end LinftySubproblem

/-! ### Case $p = 2$: two-stage balanced characterization -/

section L2Subproblem

/-- Parameterized candidate vector $\hat{x}^0(z)$ for the $\ell_2$ input-layer subproblem,
moving each coordinate by up to $z_j / q$ in the objective-improving direction clipped to $[0, 1]$.
-/
@[expose]
noncomputable def l2DirSol {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (z : Fin n → ℕ) : Fin n → ℝ :=
  fun j ↦
    if c * ((w j : ℤ) : ℝ) = 1 then min (xbar j + (z j : ℝ) / (q : ℝ)) 1
    else if c * ((w j : ℤ) : ℝ) = -1 then max (xbar j - (z j : ℝ) / (q : ℝ)) 0
    else xbar j

lemma l2DirSol_def {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (z : Fin n → ℕ) :
    l2DirSol q w c xbar z =
      fun j ↦
        if c * ((w j : ℤ) : ℝ) = 1 then min (xbar j + (z j : ℝ) / (q : ℝ)) 1
        else if c * ((w j : ℤ) : ℝ) = -1 then max (xbar j - (z j : ℝ) / (q : ℝ)) 0
        else xbar j :=
  rfl

@[simp, grind =]
lemma l2DirSol_apply {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (z : Fin n → ℕ) (j : Fin n) :
    l2DirSol q w c xbar z j =
      if c * ((w j : ℤ) : ℝ) = 1 then min (xbar j + (z j : ℝ) / (q : ℝ)) 1
      else if c * ((w j : ℤ) : ℝ) = -1 then max (xbar j - (z j : ℝ) / (q : ℝ)) 0
      else xbar j :=
  rfl

/-- Active non-saturated coordinate set $N_0^S(z)$ where `l2DirSol` is at least $1 / q$ away
from the box boundary in the improving direction. -/
@[expose]
noncomputable def l2UnsatSet {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ)
    (xbar : Fin n → ℝ) (z : Fin n → ℕ) : Finset (Fin n) :=
  let := Classical.propDecidable
  Finset.univ.filter fun j ↦
    w j ≠ 0 ∧
      ((c * ((w j : ℤ) : ℝ) = 1 ∧ l2DirSol q w c xbar z j ≤ 1 - 1 / (q : ℝ)) ∨
        (c * ((w j : ℤ) : ℝ) = -1 ∧ 1 / (q : ℝ) ≤ l2DirSol q w c xbar z j))

lemma mem_l2UnsatSet_iff {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ) (xbar : Fin n → ℝ)
    (z : Fin n → ℕ) (j : Fin n) :
    j ∈ l2UnsatSet q w c xbar z ↔
      w j ≠ 0 ∧
        ((c * ((w j : ℤ) : ℝ) = 1 ∧ l2DirSol q w c xbar z j ≤ 1 - 1 / (q : ℝ)) ∨
          (c * ((w j : ℤ) : ℝ) = -1 ∧ 1 / (q : ℝ) ≤ l2DirSol q w c xbar z j)) := by
  classical
  simp [l2UnsatSet]

/-- `l2DirSol` always belongs to `quantizedBox n q` when `0 < q` and `xbar ∈ quantizedBox n q`. -/
theorem l2DirSol_mem_quantizedBox {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) (c : ℝ)
    {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q) (z : Fin n → ℕ) :
    l2DirSol q w c xbar z ∈ quantizedBox n q :=
  dirSol_mem_quantizedBox hq w c hxbar z

/-- Monotonicity of both the linear objective and the $\ell_2$ distance of `l2DirSol` in `z`. -/
theorem l2DirSol_mono {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ) {xbar : Fin n → ℝ}
    (hxbar : ∀ j, 0 ≤ xbar j ∧ xbar j ≤ 1) {z₁ z₂ : Fin n → ℕ} (hz : z₁ ≤ z₂) :
    c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z₁ j ≤
        c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z₂ j ∧
      lpNorm 2 (l2DirSol q w c xbar z₁ - xbar) ≤
        lpNorm 2 (l2DirSol q w c xbar z₂ - xbar) := by
  have hstep : ∀ j, (z₁ j : ℝ) / (q : ℝ) ≤ (z₂ j : ℝ) / (q : ℝ) := fun j ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hz j)) (Nat.cast_nonneg q)
  constructor
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [l2DirSol_apply, l2DirSol_apply]
    split_ifs with h1 hm1
    · rw [mul_cw_eq_of_one h1, mul_cw_eq_of_one h1]
      exact min_le_min (add_le_add le_rfl (hstep j)) le_rfl
    · rw [mul_cw_eq_of_neg_one hm1, mul_cw_eq_of_neg_one hm1]
      linarith [max_le_max (sub_le_sub (le_rfl : xbar j ≤ xbar j) (hstep j)) (le_refl (0 : ℝ))]
    · exact le_rfl
  · rw [lpNorm_two_le_lpNorm_two_iff]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hx0, hx1⟩ := hxbar j
    rw [Pi.sub_apply, Pi.sub_apply, l2DirSol_apply, l2DirSol_apply]
    split_ifs
    · have h0 : 0 ≤ min (xbar j + (z₁ j : ℝ) / (q : ℝ)) 1 - xbar j :=
        sub_nonneg.mpr (le_min (le_add_of_nonneg_right (by positivity)) hx1)
      have hle : min (xbar j + (z₁ j : ℝ) / (q : ℝ)) 1 - xbar j ≤
          min (xbar j + (z₂ j : ℝ) / (q : ℝ)) 1 - xbar j :=
        sub_le_sub_right (min_le_min (add_le_add le_rfl (hstep j)) le_rfl) _
      nlinarith
    · have h0 : max (xbar j - (z₁ j : ℝ) / (q : ℝ)) 0 - xbar j ≤ 0 :=
        sub_nonpos.mpr (max_le (sub_le_self _ (by positivity)) hx0)
      have hle : max (xbar j - (z₂ j : ℝ) / (q : ℝ)) 0 - xbar j ≤
          max (xbar j - (z₁ j : ℝ) / (q : ℝ)) 0 - xbar j :=
        sub_le_sub_right (max_le_max (sub_le_sub le_rfl (hstep j)) le_rfl) _
      nlinarith
    · rw [sub_self]

private noncomputable def l2Cap {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ)
    (kbar : Fin n → ℕ) (j : Fin n) : ℕ :=
  let := Classical.propDecidable
  if c * ((w j : ℤ) : ℝ) = 1 then q - kbar j
  else if c * ((w j : ℤ) : ℝ) = -1 then kbar j
  else 0

private lemma l2Cap_le_q {n q : ℕ} (w : Fin n → SignType) (c : ℝ) {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q) (j : Fin n) :
    l2Cap q w c kbar j ≤ q := by
  classical
  dsimp only [l2Cap]
  split_ifs
  · exact Nat.sub_le _ _
  · exact hkbar j
  · exact Nat.zero_le _

private lemma l2Cap_eq_zero_of_w0 {n : ℕ} (q : ℕ) (w : Fin n → SignType) (c : ℝ)
    (kbar : Fin n → ℕ) {j : Fin n} (hj : w j = 0) :
    l2Cap q w c kbar j = 0 := by
  classical
  have hcw0 : c * ((w j : ℤ) : ℝ) = 0 := by simp [hj]
  dsimp only [l2Cap]
  split_ifs <;> linarith

private lemma l2DirSol_eq_min_cap {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q ∧ xbar j = (kbar j : ℝ) / (q : ℝ)) (z : Fin n → ℕ) (j : Fin n) :
    (l2DirSol q w c xbar z j - xbar j) ^ 2 =
        ((min (z j) (l2Cap q w c kbar j) : ℕ) : ℝ) ^ 2 / (q : ℝ) ^ 2 ∧
      c * ((w j : ℤ) : ℝ) * (l2DirSol q w c xbar z j - xbar j) =
        ((min (z j) (l2Cap q w c kbar j) : ℕ) : ℝ) / (q : ℝ) ∧
      (j ∈ l2UnsatSet q w c xbar z ↔ z j < l2Cap q w c kbar j) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [l2DirSol_apply, mem_l2UnsatSet_iff, l2DirSol_apply]
  dsimp only [l2Cap]
  split_ifs with h1 hm1
  · have hwne : w j ≠ 0 := by intro h; simp [h] at h1
    have hk := (hkbar j).1
    have hsub_eq :
        ((min (kbar j + z j) q : ℕ) : ℝ) / (q : ℝ) - (kbar j : ℝ) / (q : ℝ) =
          ((min (z j) (q - kbar j) : ℕ) : ℝ) / (q : ℝ) := by
      have hk_le : kbar j ≤ min (kbar j + z j) q := le_min (Nat.le_add_right _ _) hk
      rw [← sub_div, ← Nat.cast_sub hk_le]
      congr 2
      omega
    rw [(hkbar j).2, min_add_div_q_one hq, hsub_eq]
    have hiff1 :
        ((min (kbar j + z j) q : ℕ) : ℝ) / (q : ℝ) ≤ 1 - 1 / (q : ℝ) ↔ z j < q - kbar j := by
      have hq1 : (1 : ℝ) - 1 / (q : ℝ) = ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by
        rw [Nat.cast_sub hq, Nat.cast_one]
        field_simp
      rw [hq1, div_le_div_iff_of_pos_right hqpos, Nat.cast_le]
      omega
    refine ⟨by ring, by rw [h1, one_mul], ?_⟩
    have hfalse : ¬ (c * ((w j : ℤ) : ℝ) = -1) := by linarith
    constructor
    · rintro ⟨_, ⟨_, hle⟩ | ⟨hm1', _⟩⟩
      · exact hiff1.mp hle
      · exact False.elim (hfalse hm1')
    · exact fun hlt ↦ ⟨hwne, Or.inl ⟨h1, hiff1.mpr hlt⟩⟩
  · have hwne : w j ≠ 0 := by intro h; simp [h] at hm1
    have hsub_eq :
        ((kbar j - z j : ℕ) : ℝ) / (q : ℝ) - (kbar j : ℝ) / (q : ℝ) =
          -(((min (z j) (kbar j) : ℕ) : ℝ) / (q : ℝ)) := by
      have hle : kbar j - z j ≤ kbar j := Nat.sub_le _ _
      have hnat : kbar j - (kbar j - z j) = min (z j) (kbar j) := by omega
      rw [← sub_div, ← neg_div]
      congr 1
      have hsub_r : ((kbar j - z j : ℕ) : ℝ) - (kbar j : ℝ) =
          -((kbar j : ℝ) - ((kbar j - z j : ℕ) : ℝ)) := by ring
      rw [hsub_r, ← Nat.cast_sub hle, hnat]
    rw [(hkbar j).2, max_sub_div_q_zero hq, hsub_eq]
    have hiff2 :
        1 / (q : ℝ) ≤ ((kbar j - z j : ℕ) : ℝ) / (q : ℝ) ↔ z j < kbar j := by
      rw [← Nat.cast_one (R := ℝ), div_le_div_iff_of_pos_right hqpos, Nat.cast_le]
      omega
    refine ⟨by ring, by rw [hm1]; ring, ?_⟩
    constructor
    · rintro ⟨_, ⟨h1', _⟩ | ⟨_, hle⟩⟩
      · exact False.elim (h1 h1')
      · exact hiff2.mp hle
    · exact fun hlt ↦ ⟨hwne, Or.inr ⟨hm1, hiff2.mpr hlt⟩⟩
  · rcases cw_trichotomy w hc j with h | h | ⟨hw0, _⟩
    · exact False.elim (h1 h)
    · exact False.elim (hm1 h)
    · simp [hw0]

private lemma l2DirSol_eq_of_min_cap_eq {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    {xbar : Fin n → ℝ} {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q ∧ xbar j = (kbar j : ℝ) / (q : ℝ)) {z₁ z₂ : Fin n → ℕ}
    (hmin : ∀ j, min (z₁ j) (l2Cap q w c kbar j) = min (z₂ j) (l2Cap q w c kbar j)) :
    l2DirSol q w c xbar z₁ = l2DirSol q w c xbar z₂ := by
  funext j
  have hm := hmin j
  dsimp only [l2Cap] at hm
  rw [l2DirSol_apply, l2DirSol_apply]
  split_ifs at hm ⊢
  · rw [(hkbar j).2, min_add_div_q_one hq, min_add_div_q_one hq]
    have hk := (hkbar j).1
    have hnat : min (kbar j + z₁ j) q = min (kbar j + z₂ j) q := by omega
    rw [hnat]
  · rw [(hkbar j).2, max_sub_div_q_zero hq, max_sub_div_q_zero hq]
    have hnat : kbar j - z₁ j = kbar j - z₂ j := by omega
    rw [hnat]
  · rfl

private lemma l2DirSol_sum_sq_eq {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q ∧ xbar j = (kbar j : ℝ) / (q : ℝ)) (z : Fin n → ℕ) :
    ∑ j, (l2DirSol q w c xbar z j - xbar j) ^ 2 =
      ((∑ j, min (z j) (l2Cap q w c kbar j) ^ 2 : ℕ) : ℝ) / (q : ℝ) ^ 2 := by
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(l2DirSol_eq_min_cap hq w hc hkbar z j).1]
  push_cast
  rfl

private lemma l2DirSol_obj_eq {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q ∧ xbar j = (kbar j : ℝ) / (q : ℝ)) (z : Fin n → ℕ) :
    c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j =
      ((∑ j, min (z j) (l2Cap q w c kbar j) : ℕ) : ℝ) / (q : ℝ) +
        c * ∑ j, ((w j : ℤ) : ℝ) * xbar j := by
  have hdiff :
      c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j -
          c * ∑ j, ((w j : ℤ) : ℝ) * xbar j =
        ((∑ j, min (z j) (l2Cap q w c kbar j) : ℕ) : ℝ) / (q : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul :
        c * (((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j) -
            c * (((w j : ℤ) : ℝ) * xbar j) =
          c * ((w j : ℤ) : ℝ) * (l2DirSol q w c xbar z j - xbar j) := by ring
    rw [hmul]
    exact (l2DirSol_eq_min_cap hq w hc hkbar z j).2.1
  linarith

private lemma exists_l2DirSol_dominating_cap {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType)
    {c : ℝ} (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q ∧ xbar j = (kbar j : ℝ) / (q : ℝ))
    {x : Fin n → ℝ} (hx : x ∈ quantizedBox n q) :
    ∃ z : Fin n → ℕ,
      (∀ j, z j ≤ l2Cap q w c kbar j) ∧
      lpNorm 2 (l2DirSol q w c xbar z - xbar) ≤ lpNorm 2 (x - xbar) ∧
      c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨kx, hkx⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hx)
  let z : Fin n → ℕ := fun j ↦
    if c * ((w j : ℤ) : ℝ) = 1 then kx j - kbar j
    else if c * ((w j : ℤ) : ℝ) = -1 then kbar j - kx j
    else 0
  have hz_cap : ∀ j, z j ≤ l2Cap q w c kbar j := by
    intro j
    dsimp only [z, l2Cap]
    split_ifs
    · have := (hkx j).1; omega
    · exact Nat.sub_le _ _
    · exact le_rfl
  have hcoord : ∀ j,
      (l2DirSol q w c xbar z j - xbar j) ^ 2 ≤ (x j - xbar j) ^ 2 ∧
        c * ((w j : ℤ) : ℝ) * x j ≤ c * ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j := by
    intro j
    dsimp only [z]
    rw [l2DirSol_apply]
    split_ifs with h1 hm1
    · rw [(hkbar j).2, (hkx j).2, min_add_div_q_one hq]
      rcases le_total (kbar j) (kx j) with hle | hge
      · have hmin : min (kbar j + (kx j - kbar j)) q = kx j := by
          have := (hkx j).1; omega
        rw [hmin]
        exact ⟨le_rfl, le_rfl⟩
      · have hmin : min (kbar j + (kx j - kbar j)) q = kbar j := by
          have := (hkbar j).1; omega
        rw [hmin, sub_self, sq_eq_zero_iff.mpr rfl]
        refine ⟨sq_nonneg _, ?_⟩
        rw [h1, one_mul, one_mul]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) hqpos.le
    · rw [(hkbar j).2, (hkx j).2, max_sub_div_q_zero hq]
      rcases le_total (kx j) (kbar j) with hle | hge
      · rw [Nat.sub_sub_self hle]
        exact ⟨le_rfl, le_rfl⟩
      · have hsub : kbar j - (kbar j - kx j) = kbar j := by omega
        rw [hsub, sub_self, sq_eq_zero_iff.mpr rfl]
        refine ⟨sq_nonneg _, ?_⟩
        have hL : c * ((w j : ℤ) : ℝ) * ((kx j : ℝ) / (q : ℝ)) = -((kx j : ℝ) / (q : ℝ)) := by
          rw [hm1]; ring
        have hR : c * ((w j : ℤ) : ℝ) * ((kbar j : ℝ) / (q : ℝ)) = -((kbar j : ℝ) / (q : ℝ)) := by
          rw [hm1]; ring
        rw [hL, hR]
        linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr hge) hqpos.le]
    · rcases cw_trichotomy w hc j with h | h | ⟨_, h0⟩
      · exact False.elim (h1 h)
      · exact False.elim (hm1 h)
      · rw [sub_self, zero_pow two_ne_zero]
        exact ⟨sq_nonneg _, by rw [h0, zero_mul, zero_mul]⟩
  refine ⟨z, hz_cap, ?_, ?_⟩
  · rw [lpNorm_two_le_lpNorm_two_iff]
    exact Finset.sum_le_sum fun j _ ↦ (hcoord j).1
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc, ← mul_assoc]
    exact (hcoord j).2

/-- Every quantized point `x ∈ quantizedBox n q` is dominated (both in $\ell_2$ distance to
`xbar` and in objective value) by `l2DirSol q w c xbar z` for a coordinate-bounded vector
`z : Fin n → ℕ`. -/
theorem exists_l2DirSol_dominating {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {x : Fin n → ℝ} (hx : x ∈ quantizedBox n q) :
    ∃ z : Fin n → ℕ,
      (∀ j, z j ≤ q) ∧
      (∀ j, w j = 0 → z j = 0) ∧
      lpNorm 2 (l2DirSol q w c xbar z - xbar) ≤ lpNorm 2 (x - xbar) ∧
      c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j := by
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  obtain ⟨z, hz_cap, hnorm, hobj⟩ := exists_l2DirSol_dominating_cap hq w hc hkbar hx
  exact ⟨z, fun j ↦ (hz_cap j).trans (l2Cap_le_q w c (fun j ↦ (hkbar j).1) j),
    fun j hj ↦ Nat.eq_zero_of_le_zero ((hz_cap j).trans_eq (l2Cap_eq_zero_of_w0 q w c kbar hj)),
    hnorm, hobj⟩

private lemma exists_minSq_l2_optimal {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q ∧ xbar j = (kbar j : ℝ) / (q : ℝ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ z : Fin n → ℕ,
      (∀ j, z j ≤ l2Cap q w c kbar j) ∧
      lpNorm 2 (l2DirSol q w c xbar z - xbar) ≤ ε ∧
      (∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j) ∧
      (∀ j₁, ∀ j₂ ∈ l2UnsatSet q w c xbar z, z j₁ ≤ z j₂ + 1) := by
  classical
  have hxbar_mem : xbar ∈ quantizedBox n q :=
    (mem_quantizedBox_iff_div hq).mpr fun j ↦ ⟨kbar j, (hkbar j).1, (hkbar j).2⟩
  let S : Set (Fin n → ℝ) := {x ∈ quantizedBox n q | lpNorm 2 (x - xbar) ≤ ε}
  have hS_fin : S.Finite := (quantizedBox_finite n hq).subset fun _ hx ↦ hx.1
  have hS_ne : hS_fin.toFinset.Nonempty :=
    ⟨xbar, hS_fin.mem_toFinset.mpr ⟨hxbar_mem, by simpa only [sub_self, lpNorm_zero] using hε⟩⟩
  obtain ⟨xMax, hxMax_mem, hxMax_max⟩ :=
    hS_fin.toFinset.exists_max_image (fun x ↦ c * ∑ j, ((w j : ℤ) : ℝ) * x j) hS_ne
  rw [hS_fin.mem_toFinset] at hxMax_mem
  obtain ⟨z₀, hz₀_cap, hz₀_norm, hz₀_obj⟩ :=
    exists_l2DirSol_dominating_cap hq w hc hkbar hxMax_mem.1
  have hz₀_feas : lpNorm 2 (l2DirSol q w c xbar z₀ - xbar) ≤ ε := hz₀_norm.trans hxMax_mem.2
  let C : Finset (Fin n → Fin (q + 1)) :=
    Finset.univ.filter fun f ↦
      (∀ j, (f j : ℕ) ≤ l2Cap q w c kbar j) ∧
      lpNorm 2 (l2DirSol q w c xbar (fun j ↦ (f j : ℕ)) - xbar) ≤ ε ∧
      ∑ j, (f j : ℕ) = ∑ j, z₀ j
  let f₀ : Fin n → Fin (q + 1) := fun j ↦
    ⟨z₀ j, Nat.lt_succ_of_le ((hz₀_cap j).trans (l2Cap_le_q w c (fun j ↦ (hkbar j).1) j))⟩
  have hf₀_mem : f₀ ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀_cap, hz₀_feas, rfl⟩
  obtain ⟨fMin, hfMin_mem, hfMin_min⟩ :=
    C.exists_min_image (fun f ↦ ∑ j, (f j : ℕ) ^ 2) ⟨f₀, hf₀_mem⟩
  obtain ⟨hz_cap, hz_norm, hz_sum⟩ := (Finset.mem_filter.mp hfMin_mem).2
  let z : Fin n → ℕ := fun j ↦ (fMin j : ℕ)
  have hz_max :
      ∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j := by
    intro x hx hnorm
    have hx_le_xMax :
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * xMax j :=
      hxMax_max x (hS_fin.mem_toFinset.mpr ⟨hx, hnorm⟩)
    have hz_eq_z₀ :
        c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j =
          c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z₀ j := by
      rw [l2DirSol_obj_eq hq w hc hkbar z, l2DirSol_obj_eq hq w hc hkbar z₀]
      have hmin1 : ∑ j, min (z j) (l2Cap q w c kbar j) = ∑ j, z j :=
        Finset.sum_congr rfl fun j _ ↦ min_eq_left (hz_cap j)
      have hmin2 : ∑ j, min (z₀ j) (l2Cap q w c kbar j) = ∑ j, z₀ j :=
        Finset.sum_congr rfl fun j _ ↦ min_eq_left (hz₀_cap j)
      rw [hmin1, hmin2, hz_sum]
    exact hx_le_xMax.trans (hz₀_obj.trans_eq hz_eq_z₀.symm)
  have hz_bal : ∀ j₁, ∀ j₂ ∈ l2UnsatSet q w c xbar z, z j₁ ≤ z j₂ + 1 := by
    intro j₁ j₂ hj₂
    by_contra hnot
    have hj₂_lt : z j₂ < l2Cap q w c kbar j₂ :=
      (l2DirSol_eq_min_cap hq w hc hkbar z j₂).2.2.mp hj₂
    have hj_ineq : z j₂ + 2 ≤ z j₁ := by omega
    have hj_ne : j₁ ≠ j₂ := by
      intro heq
      subst heq
      omega
    let z' : Fin n → ℕ := fun j ↦
      if j = j₁ then z j₁ - 1 else if j = j₂ then z j₂ + 1 else z j
    have hz'_cap : ∀ j, z' j ≤ l2Cap q w c kbar j := by
      intro j
      dsimp only [z']
      split_ifs with h₁ h₂
      · subst h₁; exact (Nat.sub_le _ _).trans (hz_cap j)
      · subst h₂; omega
      · exact hz_cap j
    have hz'1 : z' j₁ = z j₁ - 1 := by simp [z']
    have hz'2 : z' j₂ = z j₂ + 1 := by simp [z', hj_ne.symm]
    have hz_sum' : ∑ j, z j = ∑ j, z₀ j := hz_sum
    have hz'_sum : ∑ j, z' j = ∑ j, z₀ j := by
      have hpair := sum_update_pair hj_ne z z' fun j hj1 hj2 ↦ by simp [z', hj1, hj2]
      rw [hz'1, hz'2, hz_sum'] at hpair
      omega
    have hz'_sq_lt : ∑ j, z' j ^ 2 < ∑ j, z j ^ 2 := by
      have hpair := sum_update_pair hj_ne (fun j ↦ z j ^ 2) (fun j ↦ z' j ^ 2)
        fun j hj1 hj2 ↦ by simp [z', hj1, hj2]
      rw [hz'1, hz'2] at hpair
      have hsq_pair : (z j₁ - 1) ^ 2 + (z j₂ + 1) ^ 2 < z j₁ ^ 2 + z j₂ ^ 2 := by
        zify [show 1 ≤ z j₁ by omega]
        nlinarith [show ((z j₂ : ℤ) + 2 ≤ (z j₁ : ℤ)) by exact_mod_cast hj_ineq]
      omega
    have hz'_norm : lpNorm 2 (l2DirSol q w c xbar z' - xbar) ≤ ε := by
      have hle_z : lpNorm 2 (l2DirSol q w c xbar z' - xbar) ≤
          lpNorm 2 (l2DirSol q w c xbar z - xbar) := by
        rw [lpNorm_two_le_lpNorm_two_iff]
        simp only [Pi.sub_apply]
        rw [l2DirSol_sum_sq_eq hq w hc hkbar z', l2DirSol_sum_sq_eq hq w hc hkbar z]
        have hmin1 : ∑ j, min (z' j) (l2Cap q w c kbar j) ^ 2 = ∑ j, z' j ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [min_eq_left (hz'_cap j)]
        have hmin2 : ∑ j, min (z j) (l2Cap q w c kbar j) ^ 2 = ∑ j, z j ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [min_eq_left (hz_cap j)]
        rw [hmin1, hmin2]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hz'_sq_lt.le) (by positivity)
      exact hle_z.trans hz_norm
    let f' : Fin n → Fin (q + 1) := fun j ↦
      ⟨z' j, Nat.lt_succ_of_le ((hz'_cap j).trans (l2Cap_le_q w c (fun j ↦ (hkbar j).1) j))⟩
    have hf'_mem : f' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz'_cap, hz'_norm, hz'_sum⟩
    have hf'_ge := hfMin_min f' hf'_mem
    change ∑ j, z j ^ 2 ≤ ∑ j, z' j ^ 2 at hf'_ge
    omega
  exact ⟨z, hz_cap, hz_norm, hz_max, hz_bal⟩

/-- Balanced optimal characterization for the $\ell_2$ input-layer variable-fixing subproblem:
there exists a bounded step vector `z` whose `l2DirSol` is optimal over
`{x ∈ quantizedBox n q | lpNorm 2 (x - xbar) ≤ ε}` and satisfies either `l2UnsatSet = ∅` or
`z j₁ ≤ z j₂ + 1` for all `j₁, j₂ ∈ l2UnsatSet`. -/
theorem exists_balanced_l2_optimal {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ z : Fin n → ℕ,
      (∀ j, z j ≤ q) ∧
      (∀ j, w j = 0 → z j = 0) ∧
      lpNorm 2 (l2DirSol q w c xbar z - xbar) ≤ ε ∧
      (∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j) ∧
      (l2UnsatSet q w c xbar z = ∅ ∨
        ∀ j₁ ∈ l2UnsatSet q w c xbar z, ∀ j₂ ∈ l2UnsatSet q w c xbar z, z j₁ ≤ z j₂ + 1) := by
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  obtain ⟨z, hz_cap, hz_norm, hz_max, hz_bal⟩ := exists_minSq_l2_optimal hq w hc hkbar hε
  refine ⟨z, fun j ↦ (hz_cap j).trans (l2Cap_le_q w c (fun j ↦ (hkbar j).1) j),
    fun j hj ↦ Nat.eq_zero_of_le_zero ((hz_cap j).trans_eq (l2Cap_eq_zero_of_w0 q w c kbar hj)),
    hz_norm, hz_max, Or.inr fun j₁ _ j₂ hj₂ ↦ hz_bal j₁ j₂ hj₂⟩

private lemma twoStage_l2_card_mono {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} {kbar : Fin n → ℕ}
    (hkbar : ∀ j, kbar j ≤ q ∧ xbar j = (kbar j : ℝ) / (q : ℝ)) (m : ℕ)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁ ⊆ l2UnsatSet q w c xbar (fun _ ↦ m))
    (hS₂ : S₂ ⊆ l2UnsatSet q w c xbar (fun _ ↦ m)) (hcard : S₁.card ≤ S₂.card) :
    let z₁ := fun j ↦ if w j = 0 then 0 else if j ∈ S₁ then m + 1 else m
    let z₂ := fun j ↦ if w j = 0 then 0 else if j ∈ S₂ then m + 1 else m
    lpNorm 2 (l2DirSol q w c xbar z₁ - xbar) ≤ lpNorm 2 (l2DirSol q w c xbar z₂ - xbar) ∧
      c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z₁ j ≤
        c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z₂ j := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsum : ∀ (S : Finset (Fin n)), S ⊆ l2UnsatSet q w c xbar (fun _ ↦ m) →
      ∑ j, min (if w j = 0 then 0 else if j ∈ S then m + 1 else m) (l2Cap q w c kbar j) =
          ∑ j, min m (l2Cap q w c kbar j) + S.card ∧
        ∑ j, min (if w j = 0 then 0 else if j ∈ S then m + 1 else m) (l2Cap q w c kbar j) ^ 2 =
          ∑ j, min m (l2Cap q w c kbar j) ^ 2 + S.card * (2 * m + 1) := by
    intro S hS
    have hpt : ∀ j,
        min (if w j = 0 then 0 else if j ∈ S then m + 1 else m) (l2Cap q w c kbar j) =
          min m (l2Cap q w c kbar j) + (if j ∈ S then 1 else 0) ∧
        min (if w j = 0 then 0 else if j ∈ S then m + 1 else m) (l2Cap q w c kbar j) ^ 2 =
          min m (l2Cap q w c kbar j) ^ 2 + (if j ∈ S then 2 * m + 1 else 0) := by
      intro j
      by_cases hw0 : w j = 0
      · have hjS : j ∉ S := fun h ↦ ((mem_l2UnsatSet_iff q w c xbar (fun _ ↦ m) j).mp (hS h)).1 hw0
        simp [hw0, hjS, l2Cap_eq_zero_of_w0 q w c kbar hw0]
      · by_cases hjS : j ∈ S
        · have hmlt : m < l2Cap q w c kbar j :=
            (l2DirSol_eq_min_cap hq w hc hkbar (fun _ ↦ m) j).2.2.mp (hS hjS)
          simp only [hw0, ↓reduceIte, hjS,
            min_eq_left (by omega : m + 1 ≤ l2Cap q w c kbar j), min_eq_left hmlt.le]
          exact ⟨trivial, by ring⟩
        · simp [hw0, hjS]
    refine ⟨?_, ?_⟩
    · simp_rw [fun j ↦ (hpt j).1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_one]
    · simp_rw [fun j ↦ (hpt j).2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul]
  rcases hsum S₁ hS₁ with ⟨h1_lin, h1_sq⟩
  rcases hsum S₂ hS₂ with ⟨h2_lin, h2_sq⟩
  refine ⟨?_, ?_⟩
  · rw [lpNorm_two_le_lpNorm_two_iff]
    simp only [Pi.sub_apply]
    rw [l2DirSol_sum_sq_eq hq w hc hkbar _, l2DirSol_sum_sq_eq hq w hc hkbar _, h1_sq, h2_sq]
    gcongr
  · rw [l2DirSol_obj_eq hq w hc hkbar _, l2DirSol_obj_eq hq w hc hkbar _, h1_lin, h2_lin]
    gcongr

/-- Two-stage optimal characterization for the $\ell_2$ input-layer variable-fixing subproblem:
first choose the largest uniform step `m ≤ q` keeping `l2DirSol ... (fun _ ↦ m)` within the
$\ell_2$ ball of radius `ε`, and then increment coordinates in `l2UnsatSet ... (fun _ ↦ m)` by `1`;
every maximal feasible subset `S' ⊆ l2UnsatSet ... (fun _ ↦ m)` achieves optimality. -/
theorem exists_twoStage_l2_optimal {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ m : ℕ, ∃ S ⊆ l2UnsatSet q w c xbar (fun _ ↦ m),
      m ≤ q ∧
      lpNorm 2 (l2DirSol q w c xbar (fun _ ↦ m) - xbar) ≤ ε ∧
      (∀ m' ≤ q, lpNorm 2 (l2DirSol q w c xbar (fun _ ↦ m') - xbar) ≤ ε → m' ≤ m) ∧
      let z := fun j ↦ if w j = 0 then 0 else if j ∈ S then m + 1 else m
      lpNorm 2 (l2DirSol q w c xbar z - xbar) ≤ ε ∧
      (∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j) ∧
      (∀ S' ⊆ l2UnsatSet q w c xbar (fun _ ↦ m),
        lpNorm 2 (l2DirSol q w c xbar
          (fun j ↦ if w j = 0 then 0 else if j ∈ S' then m + 1 else m) - xbar) ≤ ε →
        (∀ j₀ ∈ l2UnsatSet q w c xbar (fun _ ↦ m), j₀ ∉ S' →
          ε < lpNorm 2 (l2DirSol q w c xbar
            (fun j ↦ if w j = 0 then 0 else if j ∈ insert j₀ S' then m + 1 else m) - xbar)) →
        ∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
          c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
            c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar
              (fun j ↦ if w j = 0 then 0 else if j ∈ S' then m + 1 else m) j) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨kbar, hkbar⟩ := Classical.axiomOfChoice ((mem_quantizedBox_iff_div hq).mp hxbar)
  obtain ⟨z, hz_cap, hz_norm, hz_max, hz_bal⟩ := exists_minSq_l2_optimal hq w hc hkbar hε
  have hmax_of : ∀ m : ℕ, ∀ S ⊆ l2UnsatSet q w c xbar (fun _ ↦ m),
      lpNorm 2 (l2DirSol q w c xbar
        (fun j ↦ if w j = 0 then 0 else if j ∈ S then m + 1 else m) - xbar) ≤ ε →
      (∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
          c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar
            (fun j ↦ if w j = 0 then 0 else if j ∈ S then m + 1 else m) j) →
      ∀ S' ⊆ l2UnsatSet q w c xbar (fun _ ↦ m),
        lpNorm 2 (l2DirSol q w c xbar
          (fun j ↦ if w j = 0 then 0 else if j ∈ S' then m + 1 else m) - xbar) ≤ ε →
        (∀ j₀ ∈ l2UnsatSet q w c xbar (fun _ ↦ m), j₀ ∉ S' →
          ε < lpNorm 2 (l2DirSol q w c xbar
            (fun j ↦ if w j = 0 then 0 else if j ∈ insert j₀ S' then m + 1 else m) - xbar)) →
        ∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
          c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
            c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar
              (fun j ↦ if w j = 0 then 0 else if j ∈ S' then m + 1 else m) j := by
    intro m S hS hSn hSm S' hS' _ hS'm x hx hxε
    have hcard : S.card ≤ S'.card := by
      by_contra hlt
      have hdiff_ne : (l2UnsatSet q w c xbar (fun _ ↦ m) \ S').Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hS']
        have := Finset.card_le_card hS
        omega
      obtain ⟨j₀, hj₀⟩ := hdiff_ne
      obtain ⟨hj₀U, hj₀S'⟩ := Finset.mem_sdiff.mp hj₀
      have hcard_ins : (insert j₀ S').card ≤ S.card := by
        rw [Finset.card_insert_of_notMem hj₀S']; omega
      have hle_ins := (twoStage_l2_card_mono hq w hc hkbar m
        (Finset.insert_subset_iff.mpr ⟨hj₀U, hS'⟩) hS hcard_ins).1
      linarith [hS'm j₀ hj₀U hj₀S', hle_ins.trans hSn]
    exact (hSm x hx hxε).trans (twoStage_l2_card_mono hq w hc hkbar m hS hS' hcard).2
  by_cases hU : (l2UnsatSet q w c xbar z).Nonempty
  · obtain ⟨jmin, hjmin_mem, hjmin_min⟩ :=
      Finset.exists_min_image (l2UnsatSet q w c xbar z) z hU
    let m : ℕ := z jmin
    have hjmin_lt : m < l2Cap q w c kbar jmin :=
      (l2DirSol_eq_min_cap hq w hc hkbar z jmin).2.2.mp hjmin_mem
    have hm_le_q : m ≤ q := (hjmin_lt.trans_le (l2Cap_le_q w c (fun j ↦ (hkbar j).1) jmin)).le
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ w j ≠ 0 ∧ z j = m + 1
    have hS_sub : S ⊆ l2UnsatSet q w c xbar (fun _ ↦ m) := fun j hj ↦ by
      obtain ⟨_, hzj⟩ := (Finset.mem_filter.mp hj).2
      exact (l2DirSol_eq_min_cap hq w hc hkbar (fun _ ↦ m) j).2.2.mpr (by have := hz_cap j; omega)
    let z' : Fin n → ℕ := fun j ↦ if w j = 0 then 0 else if j ∈ S then m + 1 else m
    have hdir_eq : l2DirSol q w c xbar z' = l2DirSol q w c xbar z := by
      refine l2DirSol_eq_of_min_cap_eq hq w hkbar fun j ↦ ?_
      dsimp only [z']
      by_cases hw0 : w j = 0
      · simp [hw0, l2Cap_eq_zero_of_w0 q w c kbar hw0]
      · simp only [hw0, ↓reduceIte]
        by_cases hjS : j ∈ S
        · simp [hjS, ((Finset.mem_filter.mp hjS).2).2]
        · have hle_m1 : z j ≤ m + 1 := hz_bal j jmin hjmin_mem
          have hne_m1 : z j ≠ m + 1 :=
            fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0, h⟩)
          rcases eq_or_lt_of_le (show z j ≤ m by omega) with hzeq | hzlt
          · simp [hjS, hzeq]
          · have hnot_lt : ¬ z j < l2Cap q w c kbar j := by
              rw [← (l2DirSol_eq_min_cap hq w hc hkbar z j).2.2]
              exact fun hjU ↦ Nat.not_lt.mpr (hjmin_min j hjU) hzlt
            have hz_eq_cap : z j = l2Cap q w c kbar j :=
              le_antisymm (hz_cap j) (Nat.le_of_not_lt hnot_lt)
            simp only [hjS, ↓reduceIte]
            rw [← hz_eq_cap, min_eq_right hzlt.le, min_self]
    have hm_feas : lpNorm 2 (l2DirSol q w c xbar (fun _ ↦ m) - xbar) ≤ ε := by
      refine le_trans ?_ hz_norm
      rw [lpNorm_two_le_lpNorm_two_iff]
      simp only [Pi.sub_apply]
      rw [l2DirSol_sum_sq_eq hq w hc hkbar _, l2DirSol_sum_sq_eq hq w hc hkbar z]
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.sum_le_sum fun j _ ↦ Nat.pow_le_pow_left ?_ 2)) (by positivity)
      by_cases hjU : j ∈ l2UnsatSet q w c xbar z
      · exact min_le_min (hjmin_min j hjU) le_rfl
      · have hnot_lt : ¬ z j < l2Cap q w c kbar j := by
          rwa [← (l2DirSol_eq_min_cap hq w hc hkbar z j).2.2]
        rw [le_antisymm (hz_cap j) (Nat.le_of_not_lt hnot_lt), min_self]
        exact min_le_right _ _
    have hm_max : ∀ m' ≤ q, lpNorm 2 (l2DirSol q w c xbar (fun _ ↦ m') - xbar) ≤ ε → m' ≤ m := by
      intro m' hm'_q hm'_feas
      by_contra hlt_m
      have hstrict :
          ∑ j, min (z j) (l2Cap q w c kbar j) < ∑ j, min m' (l2Cap q w c kbar j) := by
        refine Finset.sum_lt_sum
          (fun j _ ↦ min_le_min ((hz_bal j jmin hjmin_mem).trans (by omega)) le_rfl)
          ⟨jmin, Finset.mem_univ _, ?_⟩
        have := min_eq_left hjmin_lt.le
        have : m + 1 ≤ min m' (l2Cap q w c kbar jmin) := le_min (by omega) hjmin_lt
        omega
      have hobj_lt : c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z j <
          c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar (fun _ ↦ m') j := by
        rw [l2DirSol_obj_eq hq w hc hkbar z, l2DirSol_obj_eq hq w hc hkbar (fun _ ↦ m')]
        gcongr
      linarith [hz_max (l2DirSol q w c xbar (fun _ ↦ m'))
        (l2DirSol_mem_quantizedBox hq w c hxbar _) hm'_feas]
    have hS_norm : lpNorm 2 (l2DirSol q w c xbar z' - xbar) ≤ ε := by
      simpa only [z', hdir_eq] using hz_norm
    have hS_max : ∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤ c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar z' j :=
      fun x hx hnorm ↦ by simpa only [z', hdir_eq] using hz_max x hx hnorm
    exact ⟨m, S, hS_sub, hm_le_q, hm_feas, hm_max, hS_norm, hS_max,
      hmax_of m S hS_sub hS_norm hS_max⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hU
    have hz_eq_cap : ∀ j, z j = l2Cap q w c kbar j := fun j ↦ by
      have hnot_lt : ¬ z j < l2Cap q w c kbar j := by
        rw [← (l2DirSol_eq_min_cap hq w hc hkbar z j).2.2, hU]
        exact Finset.notMem_empty j
      exact le_antisymm (hz_cap j) (Nat.le_of_not_lt hnot_lt)
    have hdir_q : l2DirSol q w c xbar (fun _ ↦ q) = l2DirSol q w c xbar z :=
      l2DirSol_eq_of_min_cap_eq hq w hkbar fun j ↦ by
        rw [hz_eq_cap j, min_self, min_eq_right (l2Cap_le_q w c (fun j ↦ (hkbar j).1) j)]
    let zEmpty : Fin n → ℕ :=
      fun j ↦ if w j = 0 then 0 else if j ∈ (∅ : Finset (Fin n)) then q + 1 else q
    have hdir_z' : l2DirSol q w c xbar zEmpty = l2DirSol q w c xbar z :=
      l2DirSol_eq_of_min_cap_eq hq w hkbar fun j ↦ by
        dsimp only [zEmpty]
        by_cases hw0 : w j = 0
        · simp [hw0, l2Cap_eq_zero_of_w0 q w c kbar hw0]
        · simp only [hw0, ↓reduceIte, Finset.notMem_empty]
          rw [hz_eq_cap j, min_self, min_eq_right (l2Cap_le_q w c (fun j ↦ (hkbar j).1) j)]
    have hS_norm : lpNorm 2 (l2DirSol q w c xbar zEmpty - xbar) ≤ ε := by
      simpa only [zEmpty, hdir_z'] using hz_norm
    have hS_max : ∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
        c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
          c * ∑ j, ((w j : ℤ) : ℝ) * l2DirSol q w c xbar zEmpty j :=
      fun x hx hnorm ↦ by simpa only [zEmpty, hdir_z'] using hz_max x hx hnorm
    exact ⟨q, ∅, Finset.empty_subset _, le_rfl, by simpa only [hdir_q] using hz_norm,
      fun m' hm' _ ↦ hm', hS_norm, hS_max, hmax_of q ∅ (Finset.empty_subset _) hS_norm hS_max⟩

/-- Every maximal greedy Stage-2 subset `S ⊆ l2UnsatSet q w c xbar (fun _ ↦ m)` (relative to the
largest feasible uniform step `m ≤ q`) achieves the optimal objective value over
`{x ∈ quantizedBox n q | lpNorm 2 (x - xbar) ≤ ε}`. -/
theorem twoStage_l2_maximal_subset_optimal {n q : ℕ} (hq : 0 < q) (w : Fin n → SignType) {c : ℝ}
    (hc : c = -1 ∨ c = 1) {xbar : Fin n → ℝ} (hxbar : xbar ∈ quantizedBox n q)
    {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (hm_le : m ≤ q)
    (hm_feas : lpNorm 2 (l2DirSol q w c xbar (fun _ ↦ m) - xbar) ≤ ε)
    (hm_max : ∀ m' ≤ q, lpNorm 2 (l2DirSol q w c xbar (fun _ ↦ m') - xbar) ≤ ε → m' ≤ m)
    {S : Finset (Fin n)} (hS_sub : S ⊆ l2UnsatSet q w c xbar (fun _ ↦ m))
    (hS_feas : lpNorm 2 (l2DirSol q w c xbar
      (fun j ↦ if w j = 0 then 0 else if j ∈ S then m + 1 else m) - xbar) ≤ ε)
    (hS_maximal : ∀ j₀ ∈ l2UnsatSet q w c xbar (fun _ ↦ m), j₀ ∉ S →
      ε < lpNorm 2 (l2DirSol q w c xbar
        (fun j ↦ if w j = 0 then 0 else if j ∈ insert j₀ S then m + 1 else m) - xbar)) :
    ∀ x ∈ quantizedBox n q, lpNorm 2 (x - xbar) ≤ ε →
      c * ∑ j, ((w j : ℤ) : ℝ) * x j ≤
        c * ∑ j, ((w j : ℤ) : ℝ) *
          l2DirSol q w c xbar (fun j ↦ if w j = 0 then 0 else if j ∈ S then m + 1 else m) j := by
  obtain ⟨m₀, _, _, hm₀_le, hm₀_feas, hm₀_max, _, _, huniv⟩ :=
    exists_twoStage_l2_optimal hq w hc hxbar hε
  have hm_eq : m = m₀ := le_antisymm (hm₀_max m hm_le hm_feas) (hm_max m₀ hm₀_le hm₀_feas)
  subst hm_eq
  exact huniv S hS_sub hS_feas hS_maximal

/-- `BinarizedNetwork` specialization of `exists_twoStage_l2_optimal` over
`net.perturbedInputs q 2 xbar ε`. -/
theorem BinarizedNetwork.exists_twoStage_l2_optimal {L q : ℕ} (net : BinarizedNetwork (L + 1))
    (hq : 0 < q) (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ m : ℕ, ∃ S ⊆ l2UnsatSet (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m),
      m ≤ q ∧
      lpNorm 2 (l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m) - xbar) ≤ ε ∧
      (∀ m' ≤ q,
        lpNorm 2 (l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m') - xbar) ≤ ε →
          m' ≤ m) ∧
      let z : Fin (net.width 0) → ℕ :=
        fun j ↦ if net.weight 0 i j = 0 then 0 else if j ∈ S then m + 1 else m
      l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar z ∈ net.perturbedInputs q 2 xbar ε ∧
      (∀ x ∈ net.perturbedInputs q 2 xbar ε,
        c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x j ≤
          c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) *
            l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar z j) ∧
      (∀ S' ⊆ l2UnsatSet (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m),
        l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar
            (fun j ↦ if net.weight 0 i j = 0 then 0 else if j ∈ S' then m + 1 else m) ∈
          net.perturbedInputs q 2 xbar ε →
        (∀ j₀ ∈ l2UnsatSet (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m), j₀ ∉ S' →
          ε < lpNorm 2 (l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar
            (fun j ↦ if net.weight 0 i j = 0 then 0
              else if j ∈ insert j₀ S' then m + 1 else m) - xbar)) →
        ∀ x ∈ net.perturbedInputs q 2 xbar ε,
          c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x j ≤
            c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) *
              l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar
                (fun j ↦ if net.weight 0 i j = 0 then 0 else if j ∈ S' then m + 1 else m) j) := by
  let w₀ : Fin (net.width 0) → SignType := net.weight 0 i
  obtain ⟨m, S, hS_sub, hm_le, hm_feas, hm_max, hz_feas, hz_max, huniv⟩ :=
    _root_.Papers.arxiv_2510_01525.exists_twoStage_l2_optimal hq w₀ hc hxbar hε
  refine ⟨m, S, hS_sub, hm_le, hm_feas, hm_max,
    ⟨l2DirSol_mem_quantizedBox hq w₀ c hxbar _, hz_feas⟩, fun x hx ↦ hz_max x hx.1 hx.2, ?_⟩
  intro S' hS'_sub hS'_mem hS'_max x hx
  exact huniv S' hS'_sub hS'_mem.2 hS'_max x hx.1 hx.2

/-- `BinarizedNetwork` specialization of `twoStage_l2_maximal_subset_optimal`. -/
theorem BinarizedNetwork.twoStage_l2_maximal_subset_optimal {L q : ℕ}
    (net : BinarizedNetwork (L + 1)) (hq : 0 < q)
    (i : Fin (net.width (0 : Fin (L + 2)).succ)) {c : ℝ} (hc : c = -1 ∨ c = 1)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {ε : ℝ} (hε : 0 ≤ ε) {m : ℕ} (hm_le : m ≤ q)
    (hm_feas : lpNorm 2
      (l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m) - xbar) ≤ ε)
    (hm_max : ∀ m' ≤ q, lpNorm 2
      (l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m') - xbar) ≤ ε → m' ≤ m)
    {S : Finset (Fin (net.width 0))}
    (hS_sub : S ⊆ l2UnsatSet (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m))
    (hS_feas : lpNorm 2 (l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar
      (fun j ↦ if net.weight 0 i j = 0 then 0 else if j ∈ S then m + 1 else m) - xbar) ≤ ε)
    (hS_maximal : ∀ j₀ ∈ l2UnsatSet (n := net.width 0) q (net.weight 0 i) c xbar (fun _ ↦ m),
      j₀ ∉ S →
      ε < lpNorm 2 (l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar
        (fun j ↦ if net.weight 0 i j = 0 then 0
          else if j ∈ insert j₀ S then m + 1 else m) - xbar)) :
    ∀ x ∈ net.perturbedInputs q 2 xbar ε,
      c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) * x j ≤
        c * ∑ j, ((net.weight 0 i j : ℤ) : ℝ) *
          l2DirSol (n := net.width 0) q (net.weight 0 i) c xbar
            (fun j ↦ if net.weight 0 i j = 0 then 0 else if j ∈ S then m + 1 else m) j :=
  fun x hx ↦ _root_.Papers.arxiv_2510_01525.twoStage_l2_maximal_subset_optimal hq (net.weight 0 i)
    hc hxbar hε hm_le hm_feas hm_max hS_sub hS_feas hS_maximal x hx.1 hx.2

end L2Subproblem

end Papers.arxiv_2510_01525
