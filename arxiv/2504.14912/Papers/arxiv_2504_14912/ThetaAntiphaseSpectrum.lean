module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samali Ghosh, Kevin O'Keeffe, Gourab Kumar
   Sar, Dibakar Ghosh, "Dynamics of pulsating swarmalators on a ring", arXiv:2504.14912 (v1),
   https://arxiv.org/abs/2504.14912v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Papers.arxiv_2504_14912.ThetaAntiphase

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pulsating Swarmalators on a Ring: $\theta$-Antiphase Stability Spectrum

Formalizes the closed-form stability coefficients $C_i(2m)$ for even $N = 2m$, strict positivity
$C_i(N) > 0$ for all $N \ge 2$, the general linear stability characterization ($K > 0$), and
exact Table II characteristic polynomial evaluations for $N \in \{2, 3, 4, 6, 8\}$ (including
the $N = 3$ sign-typo counterexample), under standard Lean axioms.

## Main declarations

- `thetaAntiphaseCoeff_even`, `thetaAntiphaseCoeff_even_symm`: closed-form formula and
  cluster-shift symmetry of $C_i(2m)$ for even $N = 2m$.
- `thetaAntiphaseCoeff_pos`: strict positivity $C_i(N) > 0$ for all $N \ge 2$ and
  $i \in \mathrm{Fin}\,N$.
- `thetaAntiphaseJacobian_stable_iff`: linear stability characterization at $J = 0$ ($K > 0$).
- `charpoly_thetaAntiphaseJacobian_two`, `charpoly_thetaAntiphaseJacobian_three`,
  `charpoly_thetaAntiphaseJacobian_four`, `charpoly_thetaAntiphaseJacobian_six`,
  `charpoly_thetaAntiphaseJacobian_eight`, `not_isRoot_charpoly_thetaAntiphaseJacobian_three`:
  exact Table II characteristic polynomials and $N = 3$ sign-typo counterexample.

## Source correspondence

- `main_v2-arxiv.tex` (`arXiv:2504.14912v1`), Section III.B.6
  (lines 494–526, Table II).

## Formalization Notes

- Table II (row $N = 3$, line 513) prints $(+K/3, 2)$ instead of $(-K/3, 2)$; at
  $N = 3$ the characteristic polynomial is $X^3 (X + 2K/3)(X + K/3)^2$, so $+K/3$ is not an
  eigenvalue whenever $K \ne 0$ (`not_isRoot_charpoly_thetaAntiphaseJacobian_three`).
-/

public section

namespace Papers.arxiv_2504_14912

open scoped BigOperators
open Polynomial

/-! ### Closed-Form Formula for Even $N = 2m$, General Positivity, and Linear Stability -/

private lemma sum_cos_arith_prog (m : ℕ) (a d : ℝ) (hd : Real.sin (d / 2) ≠ 0) :
    ∑ k ∈ Finset.range m, Real.cos (a + k * d) =
      (Real.sin (a + ((m : ℝ) - 1 / 2) * d) - Real.sin (a - d / 2)) /
        (2 * Real.sin (d / 2)) := by
  have htel : ∀ k : ℕ, 2 * Real.sin (d / 2) * Real.cos (a + (k : ℝ) * d) =
      Real.sin (a + ((k : ℝ) + 1 / 2) * d) - Real.sin (a + ((k : ℝ) - 1 / 2) * d) := by
    intro k
    have h1 : a + ((k : ℝ) + 1 / 2) * d = (a + (k : ℝ) * d) + d / 2 := by ring
    have h2 : a + ((k : ℝ) - 1 / 2) * d = (a + (k : ℝ) * d) - d / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hsum : (2 * Real.sin (d / 2)) * ∑ k ∈ Finset.range m, Real.cos (a + (k : ℝ) * d) =
      Real.sin (a + ((m : ℝ) - 1 / 2) * d) - Real.sin (a - d / 2) := by
    rw [Finset.mul_sum]
    induction m with
    | zero =>
      simp
      ring_nf
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, htel n]
      push_cast
      ring_nf
  rw [eq_div_iff (mul_ne_zero (by norm_num) hd)]
  linarith [hsum]

private lemma sum_first_half_cos {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ∑ k ∈ Finset.range (N / 2),
        Real.cos (2 * Real.pi * ((k : ℝ) - (i.1 : ℝ)) / N) =
      (Real.sin (Real.pi * (2 * ((N / 2 : ℕ) : ℝ) - 2 * (i.1 : ℝ) - 1) / N) +
        Real.sin (Real.pi * (2 * (i.1 : ℝ) + 1) / N)) /
        (2 * Real.sin (Real.pi / N)) := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have harg_pos : 0 < Real.pi / N := by positivity
  have harg_lt : Real.pi / N < Real.pi := by
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    exact div_lt_self Real.pi_pos hN1
  have hsin_ne : Real.sin (Real.pi / N) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  let a : ℝ := -(2 * Real.pi * (i.1 : ℝ) / N)
  let d : ℝ := 2 * Real.pi / N
  have hd2 : d / 2 = Real.pi / N := by
    dsimp [d]
    ring
  have hd_ne : Real.sin (d / 2) ≠ 0 := by
    rw [hd2]
    exact hsin_ne
  have hcongr : ∑ k ∈ Finset.range (N / 2),
      Real.cos (2 * Real.pi * ((k : ℝ) - (i.1 : ℝ)) / N) =
      ∑ k ∈ Finset.range (N / 2), Real.cos (a + (k : ℝ) * d) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [a, d]
    congr 1
    field_simp [hNne]
    ring
  rw [hcongr, sum_cos_arith_prog (N / 2) a d hd_ne, hd2]
  have ha1 : a + (((N / 2 : ℕ) : ℝ) - 1 / 2) * d =
      Real.pi * (2 * ((N / 2 : ℕ) : ℝ) - 2 * (i.1 : ℝ) - 1) / N := by
    dsimp [a, d]
    field_simp [hNne]
    ring
  have ha2 : a - Real.pi / N = -(Real.pi * (2 * (i.1 : ℝ) + 1) / N) := by
    dsimp [a]
    field_simp [hNne]
    ring
  rw [ha1, ha2, Real.sin_neg, sub_neg_eq_add]

private lemma thetaAntiphaseCoeff_eq_sum_range {N : ℕ} (i : Fin N) :
    thetaAntiphaseCoeff N i =
      (2 / (N : ℝ)) * (if i.1 < N / 2 then 1 else -1) *
        ∑ k ∈ Finset.range (N / 2),
          Real.cos (2 * Real.pi * ((k : ℝ) - (i.1 : ℝ)) / N) := by
  rw [thetaAntiphaseCoeff_apply, cos_thetaAntiphaseTheta]
  have hN_le : N / 2 ≤ N := Nat.div_le_self N 2
  let g : ℕ → ℝ := fun j =>
    (1 + if j < N / 2 then (1 : ℝ) else -1) *
      Real.cos (2 * Real.pi * ((j : ℝ) + 1) / N - 2 * Real.pi * ((i.1 : ℝ) + 1) / N)
  have hfin : (∑ j : Fin N, (1 + Real.cos (thetaAntiphaseTheta N j)) *
      Real.cos (thetaAntiphaseX N j - thetaAntiphaseX N i)) =
      ∑ j ∈ Finset.range N, g j := by
    simp only [cos_thetaAntiphaseTheta, thetaAntiphaseX_apply]
    exact Fin.sum_univ_eq_sum_range g N
  rw [hfin]
  have hsplit : ∑ j ∈ Finset.range N, g j =
      ∑ j ∈ Finset.range (N / 2), g j +
        ∑ j ∈ Finset.Ico (N / 2) N, g j :=
    (Finset.sum_range_add_sum_Ico g hN_le).symm
  have hIco : ∑ j ∈ Finset.Ico (N / 2) N, g j = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjge : ¬(j < N / 2) := by
      simp only [Finset.mem_Ico] at hj
      omega
    simp [g, hjge]
  have hrange : ∑ j ∈ Finset.range (N / 2), g j =
      2 * ∑ k ∈ Finset.range (N / 2),
        Real.cos (2 * Real.pi * ((k : ℝ) - (i.1 : ℝ)) / N) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < N / 2 := Finset.mem_range.mp hk
    dsimp [g]
    rw [ite_eq_left_iff.mpr fun h => absurd hklt h]
    have hdiff : 2 * Real.pi * ((k : ℝ) + 1) / N - 2 * Real.pi * ((i.1 : ℝ) + 1) / N =
        2 * Real.pi * ((k : ℝ) - (i.1 : ℝ)) / N := by ring
    rw [hdiff]
    ring
  rw [hsplit, hIco, add_zero, hrange]
  ring

/-- Exact closed-form stability coefficient for even $N = 2m$ ($m \ge 1$) on the first cluster
$i < m$: $C_i(2m) = \frac{\sin(\pi(2i+1)/(2m))}{m \sin(\pi/(2m))}$. -/
theorem thetaAntiphaseCoeff_even {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 * m)) (hi : i.1 < m) :
    thetaAntiphaseCoeff (2 * m) i =
      Real.sin (Real.pi * (2 * (i.1 : ℝ) + 1) / (2 * m)) /
        ((m : ℝ) * Real.sin (Real.pi / (2 * m))) := by
  have hN : 2 ≤ 2 * m := by omega
  have hdiv : (2 * m) / 2 = m := by omega
  have hmr : (m : ℝ) ≠ 0 := by positivity
  have harg_pos : 0 < Real.pi / (2 * (m : ℝ)) := by positivity
  have harg_lt : Real.pi / (2 * (m : ℝ)) < Real.pi := by
    have h2m : (1 : ℝ) < 2 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact div_lt_self Real.pi_pos h2m
  have hsin_ne : Real.sin (Real.pi / (2 * (m : ℝ))) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
  rw [thetaAntiphaseCoeff_eq_sum_range, sum_first_half_cos hN i]
  have hi' : i.1 < (2 * m) / 2 := by omega
  rw [ite_eq_left_iff.mpr fun h => absurd hi' h, hdiv]
  push_cast
  have hpi_sub : Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / (2 * (m : ℝ)) =
      Real.pi - Real.pi * (2 * (i.1 : ℝ) + 1) / (2 * (m : ℝ)) := by
    field_simp [hmr]
    ring
  rw [hpi_sub, Real.sin_pi_sub]
  field_simp [hmr, hsin_ne]
  ring

/-- Cluster-shift symmetry of the $\theta$-antiphase stability coefficients for even $N = 2m$:
$C_{m + r}(2m) = C_r(2m)$ for all $r < m$. -/
theorem thetaAntiphaseCoeff_even_symm {m r : ℕ} (hr : r < m) :
    thetaAntiphaseCoeff (2 * m) ⟨m + r, by omega⟩ =
      thetaAntiphaseCoeff (2 * m) ⟨r, by omega⟩ := by
  have hdiv : (2 * m) / 2 = m := by omega
  have hmr : (m : ℝ) ≠ 0 := by
    have hm1 : 1 ≤ m := by omega
    positivity
  rw [thetaAntiphaseCoeff_eq_sum_range, thetaAntiphaseCoeff_eq_sum_range]
  have hlt1 : ¬((⟨m + r, by omega⟩ : Fin (2 * m)).1 < (2 * m) / 2) := by
    simp [hdiv]
  have hlt2 : (⟨r, by omega⟩ : Fin (2 * m)).1 < (2 * m) / 2 := by
    simp [hdiv, hr]
  rw [ite_eq_right_iff.mpr fun h => absurd h hlt1,
    ite_eq_left_iff.mpr fun h => absurd hlt2 h]
  have hsum : ∑ k ∈ Finset.range ((2 * m) / 2),
      Real.cos (2 * Real.pi * ((k : ℝ) - ((m + r : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ)) =
      -∑ k ∈ Finset.range ((2 * m) / 2),
        Real.cos (2 * Real.pi * ((k : ℝ) - (r : ℝ)) / ((2 * m : ℕ) : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have harg : 2 * Real.pi * ((k : ℝ) - ((m + r : ℕ) : ℝ)) / ((2 * m : ℕ) : ℝ) =
        2 * Real.pi * ((k : ℝ) - (r : ℝ)) / ((2 * m : ℕ) : ℝ) - Real.pi := by
      push_cast
      field_simp [hmr]
      ring
    rw [harg, Real.cos_sub_pi]
  simp only [hsum]
  ring

/-- Strict positivity of the $\theta$-antiphase stability coefficients $C_i(N) > 0$ for every
$N \ge 2$ (both even and odd) and every $i \in \mathrm{Fin}\,N$ (line 497). -/
theorem thetaAntiphaseCoeff_pos {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    0 < thetaAntiphaseCoeff N i := by
  have hNpos : (0 : ℝ) < N := by positivity
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have harg_pos : 0 < Real.pi / N := by positivity
  have harg_lt : Real.pi / N < Real.pi := by
    have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    exact div_lt_self Real.pi_pos hN1
  have hsin_denom : 0 < Real.sin (Real.pi / N) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  rw [thetaAntiphaseCoeff_eq_sum_range, sum_first_half_cos hN i]
  set m : ℕ := N / 2
  have hm1 : 1 ≤ m := by omega
  by_cases hi : i.1 < m
  · rw [ite_eq_left_iff.mpr fun h => absurd hi h, mul_one]
    have h2m_le : 2 * m ≤ N := Nat.mul_div_le N 2
    have hi_le : i.1 + 1 ≤ m := by omega
    have h1_pos : 0 < Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / N := by
      have hnum : (0 : ℝ) < 2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1 := by
        have : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast hi_le
        linarith
      positivity
    have h1_lt : Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / N < Real.pi := by
      have hnum : 2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1 < (N : ℝ) := by
        have : (2 : ℝ) * m ≤ N := by exact_mod_cast h2m_le
        have : (0 : ℝ) ≤ i.1 := by positivity
        linarith
      rw [div_lt_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    have h2_pos : 0 < Real.pi * (2 * (i.1 : ℝ) + 1) / N := by positivity
    have h2_lt : Real.pi * (2 * (i.1 : ℝ) + 1) / N < Real.pi := by
      have hnum : 2 * (i.1 : ℝ) + 1 < (N : ℝ) := by
        have : (i.1 : ℝ) + 1 ≤ m := by exact_mod_cast hi_le
        have : (2 : ℝ) * m ≤ N := by exact_mod_cast h2m_le
        linarith
      rw [div_lt_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    have hs1 : 0 < Real.sin (Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / N) :=
      Real.sin_pos_of_pos_of_lt_pi h1_pos h1_lt
    have hs2 : 0 < Real.sin (Real.pi * (2 * (i.1 : ℝ) + 1) / N) :=
      Real.sin_pos_of_pos_of_lt_pi h2_pos h2_lt
    positivity
  · rw [ite_eq_right_iff.mpr fun h => absurd h hi]
    have hge : m ≤ i.1 := by omega
    have hltN : i.1 < N := i.isLt
    let α : ℝ := Real.pi * (2 * (i.1 : ℝ) + 1 - 2 * (m : ℝ)) / N
    let β : ℝ := Real.pi * (2 * (i.1 : ℝ) + 1) / N
    have hrew1 : Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / N = -α := by
      dsimp [α]
      ring
    have hrew2 : Real.sin β = -Real.sin (β - Real.pi) := by
      rw [Real.sin_sub_pi, neg_neg]
    have hneg_num :
        Real.sin (Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / N) + Real.sin β =
          -(Real.sin α + Real.sin (β - Real.pi)) := by
      rw [hrew1, Real.sin_neg, hrew2]
      ring
    have hN' : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : N ≤ 2 * m + 1)
    have hα_pos : 0 < α := by
      dsimp [α]
      have hnum : (0 : ℝ) < 2 * (i.1 : ℝ) + 1 - 2 * (m : ℝ) := by
        have : (m : ℝ) ≤ i.1 := by exact_mod_cast hge
        linarith
      positivity
    have hα_le : α ≤ Real.pi := by
      dsimp [α]
      rw [div_le_iff₀ hNpos]
      have hiN : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast hltN
      have hnum : 2 * (i.1 : ℝ) + 1 - 2 * (m : ℝ) ≤ (N : ℝ) := by linarith
      nlinarith [Real.pi_pos]
    have hβ_nonneg : 0 ≤ β - Real.pi := by
      dsimp [β]
      have hnum : (N : ℝ) ≤ 2 * (i.1 : ℝ) + 1 := by
        have : (m : ℝ) ≤ i.1 := by exact_mod_cast hge
        linarith
      have hdiv : Real.pi ≤ Real.pi * (2 * (i.1 : ℝ) + 1) / N := by
        rw [le_div_iff₀ hNpos]
        nlinarith [Real.pi_pos]
      linarith
    have hβ_le : β - Real.pi ≤ Real.pi := by
      dsimp [β]
      have hiN : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast hltN
      have hdiv : Real.pi * (2 * (i.1 : ℝ) + 1) / N ≤ 2 * Real.pi := by
        rw [div_le_iff₀ hNpos]
        nlinarith [Real.pi_pos]
      linarith
    have hsum_pos : 0 < Real.sin α + Real.sin (β - Real.pi) := by
      by_cases hα_pi : α = Real.pi
      · have hsα0 : Real.sin α = 0 := by rw [hα_pi, Real.sin_pi]
        have hnum : 2 * (i.1 : ℝ) + 1 - 2 * (m : ℝ) = (N : ℝ) := by
          dsimp [α] at hα_pi
          rw [div_eq_iff hNne] at hα_pi
          exact mul_left_cancel₀ Real.pi_ne_zero (by linarith)
        have hβ_eq : β - Real.pi = Real.pi * (2 * (m : ℝ)) / (N : ℝ) := by
          have hi_eq : 2 * (i.1 : ℝ) + 1 = (N : ℝ) + 2 * (m : ℝ) := by linarith
          dsimp [β]
          rw [hi_eq]
          field_simp [hNne]
          ring
        have hβ_sub_pos : 0 < β - Real.pi := by
          rw [hβ_eq]
          positivity
        have hβ_sub_lt : β - Real.pi < Real.pi := by
          rw [hβ_eq, div_lt_iff₀ hNpos]
          have hiN : (i.1 : ℝ) + 1 ≤ N := by exact_mod_cast hltN
          have hm_lt : 2 * (m : ℝ) < (N : ℝ) := by linarith
          nlinarith [Real.pi_pos]
        have hsβ : 0 < Real.sin (β - Real.pi) :=
          Real.sin_pos_of_pos_of_lt_pi hβ_sub_pos hβ_sub_lt
        linarith
      · have hsα : 0 < Real.sin α :=
          Real.sin_pos_of_pos_of_lt_pi hα_pos (lt_of_le_of_ne hα_le hα_pi)
        have hsβ : 0 ≤ Real.sin (β - Real.pi) :=
          Real.sin_nonneg_of_mem_Icc ⟨hβ_nonneg, hβ_le⟩
        linarith
    have hprod : (2 / (N : ℝ)) * (-1) *
        ((Real.sin (Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / N) + Real.sin β) /
          (2 * Real.sin (Real.pi / N))) =
        (2 / (N : ℝ)) *
          ((Real.sin α + Real.sin (β - Real.pi)) / (2 * Real.sin (Real.pi / N))) := by
      rw [hneg_num]
      ring
    change 0 < (2 / (N : ℝ)) * (-1) *
      ((Real.sin (Real.pi * (2 * (m : ℝ) - 2 * (i.1 : ℝ) - 1) / N) + Real.sin β) /
        (2 * Real.sin (Real.pi / N)))
    rw [hprod]
    positivity

/-- Linear stability characterization of the $\theta$-antiphase state at $J = 0$ (line 497):
for $N \ge 2$, zero has algebraic multiplicity exactly $N$ (from the $N$ inactive spatial
directions) and every nonzero eigenvalue of `thetaAntiphaseJacobian N K` is strictly negative
if and only if $K > 0$. -/
theorem thetaAntiphaseJacobian_stable_iff {N : ℕ} (hN : 2 ≤ N) (K : ℝ) :
    (Polynomial.rootMultiplicity 0 (thetaAntiphaseJacobian N K).charpoly = N ∧
      ∀ lam : ℝ, (thetaAntiphaseJacobian N K).charpoly.IsRoot lam → lam ≠ 0 → lam < 0) ↔
      0 < K := by
  let P : Polynomial ℝ :=
    ∏ i : Fin N, (Polynomial.X + Polynomial.C (thetaAntiphaseCoeff N i * K))
  have hchar : (thetaAntiphaseJacobian N K).charpoly = Polynomial.X ^ N * P :=
    charpoly_thetaAntiphaseJacobian N K
  rw [hchar]
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_add_C_ne_zero _
  have hXN_ne : (Polynomial.X : Polynomial ℝ) ^ N ≠ 0 := pow_ne_zero N Polynomial.X_ne_zero
  have hmul_ne : Polynomial.X ^ N * P ≠ 0 := mul_ne_zero hXN_ne hP_ne
  have hXN_mult_all :
      ∀ k : ℕ, Polynomial.rootMultiplicity 0 ((Polynomial.X : Polynomial ℝ) ^ k) = k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have hX0 : Polynomial.rootMultiplicity (0 : ℝ) Polynomial.X = 1 := by
        simpa using Polynomial.rootMultiplicity_X_sub_C_self (x := (0 : ℝ))
      rw [pow_succ, Polynomial.rootMultiplicity_mul
        (mul_ne_zero (pow_ne_zero n Polynomial.X_ne_zero) Polynomial.X_ne_zero),
        ih, hX0]
  have hXN_mult : Polynomial.rootMultiplicity 0 ((Polynomial.X : Polynomial ℝ) ^ N) = N :=
    hXN_mult_all N
  let i₀ : Fin N := ⟨0, by omega⟩
  have hC0 : 0 < thetaAntiphaseCoeff N i₀ := thetaAntiphaseCoeff_pos hN i₀
  constructor
  · rintro ⟨hmult, hneg⟩
    rw [Polynomial.rootMultiplicity_mul hmul_ne, hXN_mult] at hmult
    have hP_mult : Polynomial.rootMultiplicity 0 P = 0 := by omega
    have hK_ne : K ≠ 0 := by
      intro hK0
      have h0root : P.IsRoot 0 := by
        rw [Polynomial.IsRoot, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [hK0]
      have hpos_mult : 0 < Polynomial.rootMultiplicity 0 P :=
        (Polynomial.rootMultiplicity_pos hP_ne).mpr h0root
      omega
    have hroot_i0 : (Polynomial.X ^ N * P).IsRoot (-(thetaAntiphaseCoeff N i₀ * K)) := by
      rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i₀) ?_)
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, neg_add_cancel]
    have hlam_ne : -(thetaAntiphaseCoeff N i₀ * K) ≠ 0 :=
      neg_ne_zero.mpr (mul_ne_zero hC0.ne' hK_ne)
    have hlt := hneg _ hroot_i0 hlam_ne
    have hprod_pos : 0 < thetaAntiphaseCoeff N i₀ * K := neg_lt_zero.mp hlt
    exact (mul_pos_iff_of_pos_left hC0).mp hprod_pos
  · intro hK
    have hP0 : P.eval 0 ≠ 0 := by
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
      exact (mul_pos (thetaAntiphaseCoeff_pos hN i) hK).ne'
    refine ⟨?_, ?_⟩
    · rw [Polynomial.rootMultiplicity_mul hmul_ne, hXN_mult,
        Polynomial.rootMultiplicity_eq_zero hP0, add_zero]
    · intro lam hlam hlam0
      rw [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X] at hlam
      have hPlam : P.eval lam = 0 :=
        (mul_eq_zero.mp hlam).resolve_left (pow_ne_zero N hlam0)
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hPlam
      obtain ⟨i, _, hi⟩ := hPlam
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hi
      have hpos : 0 < thetaAntiphaseCoeff N i * K :=
        mul_pos (thetaAntiphaseCoeff_pos hN i) hK
      linarith

/-! ### Exact Table II Characteristic Polynomial Evaluations ($N \in \{2, 3, 4, 6, 8\}$) -/

/-- Table II ($N = 2$, line 511): eigenvalues $(0, 2)$ and $(-K, 2)$. -/
theorem charpoly_thetaAntiphaseJacobian_two (K : ℝ) :
    (thetaAntiphaseJacobian 2 K).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C K) ^ 2 := by
  rw [charpoly_thetaAntiphaseJacobian, Fin.prod_univ_two]
  have h0 : thetaAntiphaseCoeff 2 0 = 1 := by
    have h := thetaAntiphaseCoeff_even (m := 1) (by omega) 0 (by decide)
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add, mul_one,
      div_one, Real.sin_pi_div_two] at h
    exact h
  have h1 : thetaAntiphaseCoeff 2 1 = 1 :=
    (thetaAntiphaseCoeff_even_symm (m := 1) (r := 0) (by omega)).trans h0
  rw [h0, h1, one_mul]
  ring

/-- Table II ($N = 3$, line 513, corrected): eigenvalues $(0, 3)$, $(-2K/3, 1)$, and
$(-K/3, 2)$. -/
theorem charpoly_thetaAntiphaseJacobian_three (K : ℝ) :
    (thetaAntiphaseJacobian 3 K).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + Polynomial.C (2 * K / 3)) *
        (Polynomial.X + Polynomial.C (K / 3)) ^ 2 := by
  rw [charpoly_thetaAntiphaseJacobian, Fin.prod_univ_three]
  have hcos1 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hcos2 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have h : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.cos_pi_div_three]
    ring
  have h0 : thetaAntiphaseCoeff 3 0 = 2 / 3 := by
    rw [thetaAntiphaseCoeff_eq_sum_range]
    norm_num
  have h1 : thetaAntiphaseCoeff 3 1 = 1 / 3 := by
    rw [thetaAntiphaseCoeff_eq_sum_range]
    norm_num [Finset.sum_range_one]
    have h : -(2 * Real.pi) / 3 = -(2 * Real.pi / 3) := by ring
    rw [h, Real.cos_neg, hcos1]
    ring
  have h2 : thetaAntiphaseCoeff 3 2 = 1 / 3 := by
    rw [thetaAntiphaseCoeff_eq_sum_range]
    norm_num [Finset.sum_range_one]
    have h : -(2 * Real.pi * 2) / 3 = -(4 * Real.pi / 3) := by ring
    rw [h, Real.cos_neg, hcos2]
    ring
  rw [h0, h1, h2]
  have hc0 : (2 / 3 : ℝ) * K = 2 * K / 3 := by ring
  have hc1 : (1 / 3 : ℝ) * K = K / 3 := by ring
  rw [hc0, hc1]
  ring

/-- Counterexample for the Table II $N = 3$ sign typo (line 513): $+K/3$ is not a root of
`(thetaAntiphaseJacobian 3 K).charpoly` whenever $K \ne 0$. -/
theorem not_isRoot_charpoly_thetaAntiphaseJacobian_three {K : ℝ} (hK : K ≠ 0) :
    ¬(thetaAntiphaseJacobian 3 K).charpoly.IsRoot (K / 3) := by
  rw [charpoly_thetaAntiphaseJacobian_three, Polynomial.IsRoot]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C]
  intro h
  have hval : (K / 3) ^ 3 * (K / 3 + 2 * K / 3) * (K / 3 + K / 3) ^ 2 =
      (4 / 243 : ℝ) * K ^ 6 := by ring
  rw [hval] at h
  have hK6 : K ^ 6 ≠ 0 := pow_ne_zero 6 hK
  exact hK6 (by linarith)

/-- Table II ($N = 4$, line 515): eigenvalues $(0, 4)$ and $(-K/2, 4)$. -/
theorem charpoly_thetaAntiphaseJacobian_four (K : ℝ) :
    (thetaAntiphaseJacobian 4 K).charpoly =
      Polynomial.X ^ 4 * (Polynomial.X + Polynomial.C (K / 2)) ^ 4 := by
  rw [charpoly_thetaAntiphaseJacobian]
  have h0 : thetaAntiphaseCoeff 4 0 = 1 / 2 := by
    have h := thetaAntiphaseCoeff_even (m := 2) (by omega) 0 (by decide)
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (0 : ℝ) + 1) / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
    have hden : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
    rw [harg, hden, Real.sin_pi_div_four] at h
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2] at h
    linarith
  have h1 : thetaAntiphaseCoeff 4 1 = 1 / 2 := by
    have h := thetaAntiphaseCoeff_even (m := 2) (by omega) 1 (by decide)
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (1 : ℝ) + 1) / (2 * (2 : ℝ)) = Real.pi - Real.pi / 4 := by ring
    have hden : Real.pi / (2 * (2 : ℝ)) = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_sub, hden, Real.sin_pi_div_four] at h
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2] at h
    linarith
  have h2 : thetaAntiphaseCoeff 4 2 = 1 / 2 :=
    (thetaAntiphaseCoeff_even_symm (m := 2) (r := 0) (by omega)).trans h0
  have h3 : thetaAntiphaseCoeff 4 3 = 1 / 2 :=
    (thetaAntiphaseCoeff_even_symm (m := 2) (r := 1) (by omega)).trans h1
  have hcoeff : ∀ i : Fin 4, thetaAntiphaseCoeff 4 i = 1 / 2 := by
    intro i
    fin_cases i <;> assumption
  have hprod : (∏ i : Fin 4,
      (Polynomial.X + Polynomial.C (thetaAntiphaseCoeff 4 i * K))) =
      (Polynomial.X + Polynomial.C (K / 2)) ^ 4 := by
    calc
      (∏ i : Fin 4, (Polynomial.X + Polynomial.C (thetaAntiphaseCoeff 4 i * K)))
          = ∏ _i : Fin 4, (Polynomial.X + Polynomial.C (K / 2)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hcoeff i]
            congr 1
            congr 1
            ring
      _ = (Polynomial.X + Polynomial.C (K / 2)) ^ 4 := by
            simp
  rw [hprod]

/-- Table II ($N = 6$, line 517): eigenvalues $(0, 6)$, $(-2K/3, 2)$, and $(-K/3, 4)$. -/
theorem charpoly_thetaAntiphaseJacobian_six (K : ℝ) :
    (thetaAntiphaseJacobian 6 K).charpoly =
      Polynomial.X ^ 6 * (Polynomial.X + Polynomial.C (2 * K / 3)) ^ 2 *
        (Polynomial.X + Polynomial.C (K / 3)) ^ 4 := by
  rw [charpoly_thetaAntiphaseJacobian]
  have h0 : thetaAntiphaseCoeff 6 0 = 1 / 3 := by
    have h := thetaAntiphaseCoeff_even (m := 3) (by omega) 0 (by decide)
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (0 : ℝ) + 1) / (2 * (3 : ℝ)) = Real.pi / 6 := by ring
    have hden : Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 := by ring
    rw [harg, hden, Real.sin_pi_div_six] at h
    linarith
  have h1 : thetaAntiphaseCoeff 6 1 = 2 / 3 := by
    have h := thetaAntiphaseCoeff_even (m := 3) (by omega) 1 (by decide)
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (1 : ℝ) + 1) / (2 * (3 : ℝ)) = Real.pi / 2 := by ring
    have hden : Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 := by ring
    rw [harg, hden, Real.sin_pi_div_two, Real.sin_pi_div_six] at h
    linarith
  have h2 : thetaAntiphaseCoeff 6 2 = 1 / 3 := by
    have h := thetaAntiphaseCoeff_even (m := 3) (by omega) 2 (by decide)
    simp only [Fin.val_two, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (2 : ℝ) + 1) / (2 * (3 : ℝ)) = Real.pi - Real.pi / 6 := by ring
    have hden : Real.pi / (2 * (3 : ℝ)) = Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_sub, hden, Real.sin_pi_div_six] at h
    linarith
  have h3 : thetaAntiphaseCoeff 6 3 = 1 / 3 :=
    (thetaAntiphaseCoeff_even_symm (m := 3) (r := 0) (by omega)).trans h0
  have h4 : thetaAntiphaseCoeff 6 4 = 2 / 3 :=
    (thetaAntiphaseCoeff_even_symm (m := 3) (r := 1) (by omega)).trans h1
  have h5 : thetaAntiphaseCoeff 6 5 = 1 / 3 :=
    (thetaAntiphaseCoeff_even_symm (m := 3) (r := 2) (by omega)).trans h2
  rw [Fin.prod_univ_six, h0, h1, h2, h3, h4, h5]
  have hc1 : (1 / 3 : ℝ) * K = K / 3 := by ring
  have hc2 : (2 / 3 : ℝ) * K = 2 * K / 3 := by ring
  rw [hc1, hc2]
  ring

/-- Table II ($N = 8$, line 519): eigenvalues $(0, 8)$, $(-K/4, 4)$, and
$(-(1 + \sqrt{2})K / 4, 4)$. -/
theorem charpoly_thetaAntiphaseJacobian_eight (K : ℝ) :
    (thetaAntiphaseJacobian 8 K).charpoly =
      Polynomial.X ^ 8 * (Polynomial.X + Polynomial.C (K / 4)) ^ 4 *
        (Polynomial.X + Polynomial.C ((1 + Real.sqrt 2) * K / 4)) ^ 4 := by
  rw [charpoly_thetaAntiphaseJacobian]
  have hsin3 : Real.sin (3 * Real.pi / 8) = (1 + Real.sqrt 2) * Real.sin (Real.pi / 8) := by
    have hcomp : 3 * Real.pi / 8 = Real.pi / 2 - Real.pi / 8 := by ring
    rw [hcomp, Real.sin_pi_div_two_sub, Real.cos_pi_div_eight, Real.sin_pi_div_eight]
    have hprod : Real.sqrt (2 - Real.sqrt 2) * (1 + Real.sqrt 2) =
        Real.sqrt (2 + Real.sqrt 2) := by
      have hsq2_le : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_iff]
        norm_num
      have hnonneg : 0 ≤ 1 + Real.sqrt 2 := by positivity
      rw [← Real.sqrt_sq hnonneg, ← Real.sqrt_mul (by linarith)]
      congr 1
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc
        (2 - Real.sqrt 2) * (1 + Real.sqrt 2) ^ 2
            = (2 - Real.sqrt 2) * (1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2) := by ring
        _ = (2 - Real.sqrt 2) * (1 + 2 * Real.sqrt 2 + 2) := by rw [h2]
        _ = 6 + Real.sqrt 2 - 2 * Real.sqrt 2 ^ 2 := by ring
        _ = 6 + Real.sqrt 2 - 2 * 2 := by rw [h2]
        _ = 2 + Real.sqrt 2 := by ring
    linarith
  have hsin8_ne : Real.sin (Real.pi / 8) ≠ 0 := by
    rw [Real.sin_pi_div_eight]
    have hlt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hpos : 0 < Real.sqrt (2 - Real.sqrt 2) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have h0 : thetaAntiphaseCoeff 8 0 = 1 / 4 := by
    have h := thetaAntiphaseCoeff_even (m := 4) (by omega) 0 (by decide)
    simp only [Fin.val_zero, Nat.cast_zero, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (0 : ℝ) + 1) / (2 * (4 : ℝ)) = Real.pi / 8 := by ring
    have hden : Real.pi / (2 * (4 : ℝ)) = Real.pi / 8 := by ring
    rw [harg, hden] at h
    field_simp [hsin8_ne] at h
    linarith
  have h1 : thetaAntiphaseCoeff 8 1 = (1 + Real.sqrt 2) / 4 := by
    have h := thetaAntiphaseCoeff_even (m := 4) (by omega) 1 (by decide)
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (1 : ℝ) + 1) / (2 * (4 : ℝ)) = 3 * Real.pi / 8 := by ring
    have hden : Real.pi / (2 * (4 : ℝ)) = Real.pi / 8 := by ring
    rw [harg, hden, hsin3] at h
    field_simp [hsin8_ne] at h
    linarith
  have h2 : thetaAntiphaseCoeff 8 2 = (1 + Real.sqrt 2) / 4 := by
    have h := thetaAntiphaseCoeff_even (m := 4) (by omega) 2 (by decide)
    simp only [Fin.val_two, Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (2 : ℝ) + 1) / (2 * (4 : ℝ)) = Real.pi - 3 * Real.pi / 8 := by ring
    have hden : Real.pi / (2 * (4 : ℝ)) = Real.pi / 8 := by ring
    rw [harg, Real.sin_pi_sub, hden, hsin3] at h
    field_simp [hsin8_ne] at h
    linarith
  have h3 : thetaAntiphaseCoeff 8 3 = 1 / 4 := by
    have h := thetaAntiphaseCoeff_even (m := 4) (by omega) 3 (by decide)
    have hv : ((3 : Fin 8).1 : ℝ) = 3 := by simp
    rw [hv] at h
    simp only [Nat.cast_ofNat] at h
    have harg : Real.pi * (2 * (3 : ℝ) + 1) / (2 * (4 : ℝ)) = Real.pi - Real.pi / 8 := by ring
    have hden : Real.pi / (2 * (4 : ℝ)) = Real.pi / 8 := by ring
    rw [harg, Real.sin_pi_sub, hden] at h
    field_simp [hsin8_ne] at h
    linarith
  have h4 : thetaAntiphaseCoeff 8 4 = 1 / 4 :=
    (thetaAntiphaseCoeff_even_symm (m := 4) (r := 0) (by omega)).trans h0
  have h5 : thetaAntiphaseCoeff 8 5 = (1 + Real.sqrt 2) / 4 :=
    (thetaAntiphaseCoeff_even_symm (m := 4) (r := 1) (by omega)).trans h1
  have h6 : thetaAntiphaseCoeff 8 6 = (1 + Real.sqrt 2) / 4 :=
    (thetaAntiphaseCoeff_even_symm (m := 4) (r := 2) (by omega)).trans h2
  have h7 : thetaAntiphaseCoeff 8 7 = 1 / 4 :=
    (thetaAntiphaseCoeff_even_symm (m := 4) (r := 3) (by omega)).trans h3
  rw [Fin.prod_univ_eight, h0, h1, h2, h3, h4, h5, h6, h7]
  have hc1 : (1 / 4 : ℝ) * K = K / 4 := by ring
  have hc2 : ((1 + Real.sqrt 2) / 4 : ℝ) * K = (1 + Real.sqrt 2) * K / 4 := by ring
  rw [hc1, hc2]
  ring

end Papers.arxiv_2504_14912
