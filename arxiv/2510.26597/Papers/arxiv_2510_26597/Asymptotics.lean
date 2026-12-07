module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El-Mehdi Mehiri, "Bijections Between
   Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs", arXiv:2510.26597,
   https://arxiv.org/abs/2510.26597v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2510_26597.ColorWordEnumeration
public import Papers.arxiv_2510_26597.HamiltonianBijection
public import Papers.arxiv_2510_26597.SaddlePoint

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Analysis of Smirnov Words, Hamiltonian Cycles, and Table 2

This module completes the formalization of Table 2 and Section 5 of El-Mehdi Mehiri, *Bijections
Between Smirnov Words and Hamiltonian Cycles in Complete Multipartite Graphs*
(`arXiv:2510.26597v2`), establishing exact finite counts, strict positivity for all `m ≥ 3` and
`n ≥ 1`, sharp `n → ∞` asymptotic equivalences, logarithmic expansions, and successive-ratio
asymptotics under standard Lean axioms.

## Main declarations

* **Table 2 values and `(5, 5)` transposition check**:
  `Papers.arxiv_2510_26597.table_two_row_1`, `Papers.arxiv_2510_26597.table_two_row_2`,
  `Papers.arxiv_2510_26597.table_two_row_3`, `Papers.arxiv_2510_26597.table_two_row_4`,
  `Papers.arxiv_2510_26597.table_two_row_5`, `Papers.arxiv_2510_26597.table_two_values`,
  `Papers.arxiv_2510_26597.table_two_five_five_counterexample`.
* **Non-vacuity and strict positivity (`3 ≤ m, 1 ≤ n`)**:
  `Papers.arxiv_2510_26597.S_pos`, `Papers.arxiv_2510_26597.H_pos`.
* **Asymptotic constant and dominant asymptotic estimates**:
  `Papers.arxiv_2510_26597.smirnovProb`, `Papers.arxiv_2510_26597.smirnovAsymptoticConst`,
  `Papers.arxiv_2510_26597.smirnovAsymptoticConst_pos`,
  `Papers.arxiv_2510_26597.smirnovAsymptoticConst_lt_one`,
  `Papers.arxiv_2510_26597.smirnovAsymptoticConst_ne_one`,
  `Papers.arxiv_2510_26597.prop2HeuristicS`, `Papers.arxiv_2510_26597.prop2HeuristicH`,
  `Papers.arxiv_2510_26597.tendsto_S_div_prop2HeuristicS`,
  `Papers.arxiv_2510_26597.tendsto_H_div_prop2HeuristicH`,
  `Papers.arxiv_2510_26597.S_isEquivalent_asymptotic`,
  `Papers.arxiv_2510_26597.H_isEquivalent_asymptotic`,
  `Papers.arxiv_2510_26597.not_S_isEquivalent_prop2HeuristicS`,
  `Papers.arxiv_2510_26597.not_H_isEquivalent_prop2HeuristicH`,
  `Papers.arxiv_2510_26597.S_isTheta_prop2HeuristicS`,
  `Papers.arxiv_2510_26597.H_isTheta_prop2HeuristicH`.
* **Logarithmic expansions**:
  `Papers.arxiv_2510_26597.tendsto_log_H_sub_stirlingBase`,
  `Papers.arxiv_2510_26597.log_H_sub_stirlingBase_isBigO_one`,
  `Papers.arxiv_2510_26597.log_H_sub_mainTerm_isBigO_log`,
  `Papers.arxiv_2510_26597.log_H_sub_mul_log_isTheta`.
* **Successive ratios**:
  `Papers.arxiv_2510_26597.successiveRatio`,
  `Papers.arxiv_2510_26597.successiveRatio_isEquivalent_factorial`,
  `Papers.arxiv_2510_26597.successiveRatio_isEquivalent_prod`.

## Source correspondence

* `main.tex` (`arXiv:2510.26597v2`): Table 2 and Section 5 (`\label{sec:Asymptotic}`,
  and the successive-ratio formulas for `R_m(n)`).

## Formalization Notes

* In Table 2 of `arXiv:2510.26597v2`, the `(m, n) = (5, 5)` entry is
  printed as `2390860800330129294300`, transposing the two leading 10-digit blocks of the exact
  value `H 5 5 = 3301292943239086080000` (`table_two_five_five_counterexample`).
* In Proposition 2 (`\label{prop:asymptotic-estimate}`, Eqs. `\label{eq:AsymptoticSm}` and
  `\label{eq:AsymptoticHm}`) of `arXiv:2510.26597v2`, the heuristic independence argument omits the
  multinomial-conditioning prefactor
  `smirnovAsymptoticConst m = (1 / m^2) * (m / (m - 2))^((m - 1) / 2)`, which lies strictly in
  `(0, 1)` for every `m ≥ 3`. Thus the unscaled formulas are valid up to order of magnitude
  `=Θ[Filter.atTop]` (`S_isTheta_prop2HeuristicS`, `H_isTheta_prop2HeuristicH`) but not as
  `1 + o(1)` asymptotic equivalences (`not_S_isEquivalent_prop2HeuristicS`,
  `not_H_isEquivalent_prop2HeuristicH`); multiplying by `smirnovAsymptoticConst m` yields the exact
  `~[Filter.atTop]` equivalences (`S_isEquivalent_asymptotic`, `H_isEquivalent_asymptotic`), and
  both Corollary 2 and the successive-ratio equivalences for `R_m(n)`
  hold unmodified because this `m`-dependent constant is absorbed into `O(1)` and cancels in ratios.
-/

public section

open scoped Asymptotics BigOperators

namespace Papers.arxiv_2510_26597

/-! ### Section 1: Table 2 (`tab:first_values_H`) and `(5, 5)` Transposition Counterexample -/

section TableTwo

/-- Exact values `[H 1 1, ..., H 1 6]` of undirected Hamiltonian cycle counts for `m = 1` and
`1 ≤ n ≤ 6`. -/
theorem table_two_row_1 : List.map (H 1) [1, 2, 3, 4, 5, 6] = [0, 0, 0, 0, 0, 0] := by
  simp [H_one_eq_zero]

/-- Exact values `[H 2 1, ..., H 2 6]` of undirected Hamiltonian cycle counts in `K_{n,n}` for
`1 ≤ n ≤ 6`. -/
theorem table_two_row_2 : List.map (H 2) [1, 2, 3, 4, 5, 6] = [0, 1, 6, 72, 1440, 43200] := by
  simp only [List.map, List.cons.injEq, and_true]
  refine ⟨H_two_one_eq_zero, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [H_two_eq_nat _ (by omega)]; norm_num [Nat.factorial])

private lemma map_H_six_of_map_S_seven {m s1 s2 s3 s4 s5 s6 s7 h1 h2 h3 h4 h5 h6 : ℕ}
    (hm : 3 ≤ m)
    (hS : List.map (S m) [1, 2, 3, 4, 5, 6, 7] = [s1, s2, s3, s4, s5, s6, s7])
    (e1 : ((1 : ℕ).factorial ^ m * s1) / (2 * m * 1) = h1)
    (e2 : ((2 : ℕ).factorial ^ m * s2) / (2 * m * 2) = h2)
    (e3 : ((3 : ℕ).factorial ^ m * s3) / (2 * m * 3) = h3)
    (e4 : ((4 : ℕ).factorial ^ m * s4) / (2 * m * 4) = h4)
    (e5 : ((5 : ℕ).factorial ^ m * s5) / (2 * m * 5) = h5)
    (e6 : ((6 : ℕ).factorial ^ m * s6) / (2 * m * 6) = h6) :
    List.map (H m) [1, 2, 3, 4, 5, 6] = [h1, h2, h3, h4, h5, h6] := by
  simp only [List.map, List.cons.injEq, and_true] at hS ⊢
  rcases hS with ⟨rfl, rfl, rfl, rfl, rfl, rfl, -⟩
  have hdiv : ∀ n : ℕ, 1 ≤ n → H m n = (n.factorial ^ m * S m n) / (2 * m * n) := fun n hn ↦
    H_eq_S_mul_factorial_pow_div_nat m n (by omega) hn (Or.inl (calc
      3 = 3 * 1 := by norm_num
      _ ≤ m * n := Nat.mul_le_mul hm hn))
  rw [hdiv 1 (by omega), hdiv 2 (by omega), hdiv 3 (by omega), hdiv 4 (by omega),
    hdiv 5 (by omega), hdiv 6 (by omega)]
  exact ⟨e1, e2, e3, e4, e5, e6⟩

/-- Exact values `[H 3 1, ..., H 3 6]` of undirected Hamiltonian cycle counts in `K_{n,n,n}` for
`1 ≤ n ≤ 6`. -/
theorem table_two_row_3 :
    List.map (H 3) [1, 2, 3, 4, 5, 6] =
      [1, 16, 1584, 463104, 299289600, 361552896000] := by
  refine map_H_six_of_map_S_seven (by decide) table_one_row_3 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Nat.factorial]

/-- Exact values `[H 4 1, ..., H 4 6]` of undirected Hamiltonian cycle counts in balanced 4-partite
graphs for `1 ≤ n ≤ 6`. -/
theorem table_two_row_4 :
    List.map (H 4) [1, 2, 3, 4, 5, 6] =
      [3, 744, 1833840, 18872165376, 553245728256000, 37106744352952320000] := by
  refine map_H_six_of_map_S_seven (by decide) table_one_row_4 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Nat.factorial]

/-- Exact values `[H 5 1, ..., H 5 6]` of undirected Hamiltonian cycle counts in balanced 5-partite
graphs for `1 ≤ n ≤ 6`. -/
theorem table_two_row_5 :
    List.map (H 5) [1, 2, 3, 4, 5, 6] =
      [12, 56256, 4365228672, 1982761838641152, 3301292943239086080000,
       15377981531746493634969600000] := by
  refine map_H_six_of_map_S_seven (by decide) table_one_row_5 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [Nat.factorial]

/-- Complete matrix of exact values `H m n` for `1 ≤ m ≤ 5` and `1 ≤ n ≤ 6`. -/
theorem table_two_values :
    List.map (fun m ↦ List.map (H m) [1, 2, 3, 4, 5, 6]) [1, 2, 3, 4, 5] =
      [[0, 0, 0, 0, 0, 0],
       [0, 1, 6, 72, 1440, 43200],
       [1, 16, 1584, 463104, 299289600, 361552896000],
       [3, 744, 1833840, 18872165376, 553245728256000, 37106744352952320000],
       [12, 56256, 4365228672, 1982761838641152, 3301292943239086080000,
        15377981531746493634969600000]] := by
  change [List.map (H 1) [1, 2, 3, 4, 5, 6], List.map (H 2) [1, 2, 3, 4, 5, 6],
    List.map (H 3) [1, 2, 3, 4, 5, 6], List.map (H 4) [1, 2, 3, 4, 5, 6],
    List.map (H 5) [1, 2, 3, 4, 5, 6]] = _
  rw [table_two_row_1, table_two_row_2, table_two_row_3, table_two_row_4, table_two_row_5]

/-- Exact value `H 5 5 = 3301292943239086080000` and inequality against the transposed digit string
`2390860800330129294300`. -/
theorem table_two_five_five_counterexample :
    H 5 5 = 3301292943239086080000 ∧ H 5 5 ≠ 2390860800330129294300 := by
  have h5 := table_two_row_5
  simp only [List.map, List.cons.injEq, and_true] at h5
  rcases h5 with ⟨-, -, -, -, h55, -⟩
  exact ⟨h55, by rw [h55]; norm_num⟩

end TableTwo

/-! ### Section 2: Strict Positivity of `S m n` and `H m n` for `3 ≤ m` and `1 ≤ n` -/

section Positivity

/-- Constructive periodic circular Smirnov word `k ↦ k mod m` witnessing nonemptiness of balanced
circular Smirnov words for every `3 ≤ m` and `1 ≤ n`. -/
private def periodicCircularSmirnovWord {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    CircularSmirnovWord (m := m) (fun _ ↦ n) :=
  let hsum : (∑ _ : Fin m, n) = m * n := by simp [Finset.sum_const, smul_eq_mul]
  let hm_pos : 0 < m := by omega
  let f : Fin (∑ _ : Fin m, n) → Fin m := fun k ↦ ⟨k.1 % m, Nat.mod_lt _ hm_pos⟩
  { word := f
    occCount_eq := fun i ↦ by
      classical
      rw [Function.occCount_def, Nat.card_eq_fintype_card]
      let g : {k : Fin (∑ _ : Fin m, n) // f k = i} ≃ Fin n :=
        { toFun := fun k ↦ ⟨k.1.1 / m, by
            have hk : k.1.1 < m * n := hsum ▸ k.1.isLt
            exact Nat.div_lt_of_lt_mul hk⟩
          invFun := fun j ↦ ⟨⟨m * j.1 + i.1, by
            rw [hsum]
            calc m * j.1 + i.1 < m * j.1 + m := Nat.add_lt_add_left i.isLt _
              _ = m * (j.1 + 1) := by ring
              _ ≤ m * n := Nat.mul_le_mul_left m (Nat.succ_le_of_lt j.isLt)⟩,
            Fin.ext (by
              dsimp only [f]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])⟩
          left_inv := fun k ↦ Subtype.ext (Fin.ext (by
            have hki : k.1.1 % m = i.1 := congrArg Fin.val k.2
            dsimp only
            rw [← hki, Nat.div_add_mod]))
          right_inv := fun j ↦ Fin.ext (by
            dsimp only
            rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt i.isLt, add_zero]) }
      simpa using Fintype.card_congr g
    smirnov := (isSmirnov_def _).mpr fun k hk h ↦ by
      have hval : k % m = (k + 1) % m := congrArg Fin.val h
      have hr_lt : k % m < m := Nat.mod_lt k hm_pos
      have hk_eq : k + 1 = m * (k / m) + (k % m + 1) := by
        have hdm := Nat.div_add_mod k m
        omega
      rw [hk_eq, Nat.mul_add_mod] at hval
      by_cases hlt : k % m + 1 < m
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · have htop : k % m + 1 = m := by omega
        rw [htop, Nat.mod_self] at hval
        omega
    distinctEndpoints := (hasDistinctEndpoints_def _).mpr fun h0 h ↦ by
      have hval : 0 % m = ((∑ _ : Fin m, n) - 1) % m := congrArg Fin.val h
      have hpred : (∑ _ : Fin m, n) - 1 = m * (n - 1) + (m - 1) := by
        rw [hsum]
        calc m * n - 1 = m * ((n - 1) + 1) - 1 := by rw [Nat.sub_add_cancel hn]
          _ = m * (n - 1) + m - 1 := by rw [mul_add, mul_one]
          _ = m * (n - 1) + (m - 1) := Nat.add_sub_assoc (by omega) _
      rw [Nat.zero_mod, hpred, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hval
      omega }

/-- For every `3 ≤ m` and `1 ≤ n`, there exists at least one balanced circular Smirnov word of
length `m * n`, so `0 < S m n`. -/
theorem S_pos {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) : 0 < S m n := by
  rw [S_def]
  exact Fintype.card_pos_iff.mpr ⟨periodicCircularSmirnovWord hm hn⟩

/-- For every `3 ≤ m` and `1 ≤ n`, the balanced complete equipartite graph `K_{n,...,n}` with `m`
parts of size `n` has at least one undirected Hamiltonian cycle (`0 < H m n`). -/
theorem H_pos {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) : 0 < H m n := by
  have hN : 3 ≤ m * n := by
    calc 3 = 3 * 1 := by norm_num
      _ ≤ m * n := Nat.mul_le_mul hm hn
  have hH := H_eq_S_mul_factorial_pow_div m n (by omega) hn (Or.inl hN)
  have hS : (0 : ℚ) < (S m n : ℚ) := Nat.cast_pos.mpr (S_pos hm hn)
  have hfac : (0 : ℚ) < (n.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℚ) < (H m n : ℚ) := by
    rw [hH]
    positivity
  exact Nat.cast_pos.mp hq_pos

end Positivity

/-! ### Section 3: Multinomial Stirling Limit and Dominant Asymptotic Estimates -/

section PropositionTwo

/-- Admissible-step probability parameter `q_m = 1 - 1 / m`. -/
noncomputable def smirnovProb (m : ℕ) : ℝ :=
  1 - 1 / (m : ℝ)

/-- Definitional expansion of `smirnovProb`. -/
theorem smirnovProb_def (m : ℕ) : smirnovProb m = 1 - 1 / (m : ℝ) := by rfl

/-- Fractional form `smirnovProb m = (m - 1) / m` for `1 ≤ m`. -/
theorem smirnovProb_eq_div {m : ℕ} (hm : 1 ≤ m) :
    smirnovProb m = ((m : ℝ) - 1) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [smirnovProb_def]
  field_simp [hm_pos.ne']

/-- Strict positivity `0 < smirnovProb m` for `2 ≤ m`. -/
theorem smirnovProb_pos {m : ℕ} (hm : 2 ≤ m) : 0 < smirnovProb m := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [smirnovProb_eq_div (by omega)]
  exact div_pos (by linarith) (by linarith)

/-- Upper bound `smirnovProb m < 1` for `1 ≤ m`. -/
theorem smirnovProb_lt_one {m : ℕ} (hm : 1 ≤ m) : smirnovProb m < 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [smirnovProb_def]
  linarith [one_div_pos.mpr hm_pos]

/-- Exact asymptotic correction constant
`c_m = (1 / m ^ 2) * (m / (m - 2)) ^ ((m - 1) / 2)` arising from balanced color-multiplicity
conditioning for `m ≥ 3`. -/
noncomputable def smirnovAsymptoticConst (m : ℕ) : ℝ :=
  (1 / (m : ℝ) ^ 2) * ((m : ℝ) / ((m : ℝ) - 2)) ^ (((m : ℝ) - 1) / 2)

/-- Definitional expansion of `smirnovAsymptoticConst`. -/
theorem smirnovAsymptoticConst_def (m : ℕ) :
    smirnovAsymptoticConst m =
      (1 / (m : ℝ) ^ 2) * ((m : ℝ) / ((m : ℝ) - 2)) ^ (((m : ℝ) - 1) / 2) := by rfl

/-- Strict positivity `0 < smirnovAsymptoticConst m` for all `3 ≤ m`. -/
theorem smirnovAsymptoticConst_pos {m : ℕ} (hm : 3 ≤ m) :
    0 < smirnovAsymptoticConst m := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  rw [smirnovAsymptoticConst_def]
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hm_pos hm2_pos) _)

/-- Strict upper bound `smirnovAsymptoticConst m < 1` for all `3 ≤ m`. -/
theorem smirnovAsymptoticConst_lt_one {m : ℕ} (hm : 3 ≤ m) :
    smirnovAsymptoticConst m < 1 := by
  rcases eq_or_lt_of_le hm with rfl | hm4
  · rw [smirnovAsymptoticConst_def]
    norm_num
  · have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have hc_pos : 0 < smirnovAsymptoticConst m := smirnovAsymptoticConst_pos hm
    have hsq_eq :
        smirnovAsymptoticConst m ^ 2 =
          (1 / (m : ℝ) ^ 4) * ((m : ℝ) / ((m : ℝ) - 2)) ^ (m - 1) := by
      rw [smirnovAsymptoticConst_def, mul_pow,
        ← Real.rpow_natCast (((m : ℝ) / ((m : ℝ) - 2)) ^ (((m : ℝ) - 1) / 2)) 2,
        ← Real.rpow_mul (div_nonneg hm_pos.le hm2_pos.le)]
      have hexp : (((m : ℝ) - 1) / 2) * (2 : ℕ) = ((m - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [hexp, Real.rpow_natCast]
      ring
    have hbase_le : (m : ℝ) / ((m : ℝ) - 2) ≤ Real.exp (2 / ((m : ℝ) - 2)) := by
      have hsplit : (m : ℝ) / ((m : ℝ) - 2) = 2 / ((m : ℝ) - 2) + 1 := by
        field_simp [hm2_pos.ne']
        ring
      rw [hsplit]
      exact Real.add_one_le_exp _
    have hpow_le :
        ((m : ℝ) / ((m : ℝ) - 2)) ^ (m - 1) ≤ Real.exp 3 := by
      calc ((m : ℝ) / ((m : ℝ) - 2)) ^ (m - 1)
          ≤ Real.exp (2 / ((m : ℝ) - 2)) ^ (m - 1) :=
            pow_le_pow_left₀ (div_nonneg hm_pos.le hm2_pos.le) hbase_le _
        _ = Real.exp (((m - 1 : ℕ) : ℝ) * (2 / ((m : ℝ) - 2))) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 3 := by
            apply Real.exp_le_exp.mpr
            rw [Nat.cast_sub (by omega), Nat.cast_one, ← mul_div_assoc, div_le_iff₀ hm2_pos]
            linarith
    have hexp3_lt : Real.exp 3 < (m : ℝ) ^ 4 := by
      have hexp3 : Real.exp 3 < 27 := by
        have h1 : Real.exp 3 = Real.exp ((3 : ℕ) * 1) := by norm_num
        rw [h1, Real.exp_nat_mul]
        calc Real.exp 1 ^ 3 < (3 : ℝ) ^ 3 :=
              pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
          _ = 27 := by norm_num
      have hm4_pow : (256 : ℝ) ≤ (m : ℝ) ^ 4 := by
        calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
          _ ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hm4R 4
      linarith
    have hsq_lt : smirnovAsymptoticConst m ^ 2 < 1 := by
      rw [hsq_eq, one_div_mul_eq_div, div_lt_one (by positivity)]
      exact lt_of_le_of_lt hpow_le hexp3_lt
    nlinarith

/-- Non-unit property `smirnovAsymptoticConst m ≠ 1` for all `3 ≤ m`. -/
theorem smirnovAsymptoticConst_ne_one {m : ℕ} (hm : 3 ≤ m) :
    smirnovAsymptoticConst m ≠ 1 :=
  (smirnovAsymptoticConst_lt_one hm).ne

/-- Unscaled heuristic expression `m (m - 1) ((m n)! / (n!)^m) q_m^(m n - 1)` for `S m n`. -/
noncomputable def prop2HeuristicS (m n : ℕ) : ℝ :=
  (m * (m - 1) : ℝ) * (((m * n).factorial : ℝ) / ((n.factorial : ℝ) ^ m)) *
    smirnovProb m ^ (m * n - 1)

/-- Definitional expansion of `prop2HeuristicS`. -/
theorem prop2HeuristicS_def (m n : ℕ) :
    prop2HeuristicS m n =
      (m * (m - 1) : ℝ) * (((m * n).factorial : ℝ) / ((n.factorial : ℝ) ^ m)) *
        smirnovProb m ^ (m * n - 1) := by rfl

/-- Unscaled heuristic expression `((m - 1) (m n)! / (2 n)) q_m^(m n - 1)` for `H m n`. -/
noncomputable def prop2HeuristicH (m n : ℕ) : ℝ :=
  (((m : ℝ) - 1) * ((m * n).factorial : ℝ) / (2 * (n : ℝ))) * smirnovProb m ^ (m * n - 1)

/-- Definitional expansion of `prop2HeuristicH`. -/
theorem prop2HeuristicH_def (m n : ℕ) :
    prop2HeuristicH m n =
      (((m : ℝ) - 1) * ((m * n).factorial : ℝ) / (2 * (n : ℝ))) *
        smirnovProb m ^ (m * n - 1) := by rfl

private lemma prop2HeuristicS_pos {m : ℕ} (hm : 3 ≤ m) (n : ℕ) :
    0 < prop2HeuristicS m n := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hq : 0 < smirnovProb m := smirnovProb_pos (by omega)
  have hfac1 : (0 : ℝ) < ((m * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hfac2 : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [prop2HeuristicS_def]
  positivity

private lemma prop2HeuristicH_pos {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    0 < prop2HeuristicH m n := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hq : 0 < smirnovProb m := smirnovProb_pos (by omega)
  have hfac : (0 : ℝ) < ((m * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [prop2HeuristicH_def]
  have hm1_pos : 0 < (m : ℝ) - 1 := by linarith
  positivity

private lemma prop2HeuristicH_eq_mul_prop2HeuristicS {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    prop2HeuristicH m n =
      ((n.factorial : ℝ) ^ m / (2 * (m : ℝ) * (n : ℝ))) * prop2HeuristicS m n := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (n.factorial : ℝ) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [prop2HeuristicH_def, prop2HeuristicS_def]
  field_simp [hm_ne, hn_ne, hfac_ne]

private lemma tendsto_mul_left_atTop {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ m * n) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (by omega)) Filter.tendsto_id

private lemma tendsto_multinomial_stirling {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (((m * n).factorial : ℝ) / ((n.factorial : ℝ) ^ m)) *
          ((2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) / (m : ℝ) ^ (m * n)))
      Filter.atTop
      (nhds (Real.sqrt (m : ℝ))) := by
  let stirl : ℕ → ℝ := fun k ↦ Real.sqrt (2 * (k : ℝ) * Real.pi) * ((k : ℝ) / Real.exp 1) ^ k
  have hnum : (fun n : ℕ ↦ ((m * n).factorial : ℝ)) ~[Filter.atTop] (fun n ↦ stirl (m * n)) :=
    Stirling.factorial_isEquivalent_stirling.comp_tendsto (tendsto_mul_left_atTop hm)
  have hden : (fun n : ℕ ↦ (n.factorial : ℝ) ^ m) ~[Filter.atTop] (fun n ↦ stirl n ^ m) :=
    Stirling.factorial_isEquivalent_stirling.pow m
  have hdiv :
      (fun n : ℕ ↦ ((m * n).factorial : ℝ) / (n.factorial : ℝ) ^ m) ~[Filter.atTop]
        (fun n ↦ stirl (m * n) / stirl n ^ m) :=
    hnum.div hden
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstirl_eq : ∀ n : ℕ, 1 ≤ n →
      stirl (m * n) / stirl n ^ m =
        Real.sqrt (m : ℝ) * (m : ℝ) ^ (m * n) /
          (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2pin_pos : 0 < 2 * Real.pi * (n : ℝ) := by positivity
    dsimp only [stirl]
    rw [Nat.cast_mul]
    have hsqrt_top :
        Real.sqrt (2 * ((m : ℝ) * (n : ℝ)) * Real.pi) =
          Real.sqrt (m : ℝ) * (2 * Real.pi * (n : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [show 2 * ((m : ℝ) * (n : ℝ)) * Real.pi = (m : ℝ) * (2 * Real.pi * (n : ℝ)) by ring,
        Real.sqrt_mul hm_pos.le, Real.sqrt_eq_rpow (2 * Real.pi * (n : ℝ))]
    have hsqrt_bot :
        Real.sqrt (2 * (n : ℝ) * Real.pi) ^ m =
          (2 * Real.pi * (n : ℝ)) ^ ((1 : ℝ) / 2) *
            (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) := by
      rw [show 2 * (n : ℝ) * Real.pi = 2 * Real.pi * (n : ℝ) by ring,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h2pin_pos.le,
        ← Real.rpow_add h2pin_pos]
      congr 1
      ring
    have hpow_top :
        (((m : ℝ) * (n : ℝ)) / Real.exp 1) ^ (m * n) =
          (m : ℝ) ^ (m * n) * ((n : ℝ) / Real.exp 1) ^ (m * n) := by
      rw [mul_div_assoc, mul_pow]
    have hpow_bot :
        (Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) ^ m =
          Real.sqrt (2 * (n : ℝ) * Real.pi) ^ m * ((n : ℝ) / Real.exp 1) ^ (m * n) := by
      rw [mul_pow, ← pow_mul, mul_comm n m]
    have hne_ne : ((n : ℝ) / Real.exp 1) ^ (m * n) ≠ 0 := by positivity
    have hrpow1_ne : (2 * Real.pi * (n : ℝ)) ^ ((1 : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos h2pin_pos _).ne'
    have hrpow2_ne : (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos h2pin_pos _).ne'
    rw [hpow_bot, hsqrt_top, hsqrt_bot, hpow_top]
    field_simp [hne_ne, hrpow1_ne, hrpow2_ne]
  have hstirl_ne : ∀ᶠ n : ℕ in Filter.atTop, stirl (m * n) / stirl n ^ m ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hstirl_eq n hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have h2pin_pos : 0 < 2 * Real.pi * (n : ℝ) := by positivity
    exact div_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hm_pos).ne' (pow_ne_zero _ hm_pos.ne'))
      (Real.rpow_pos_of_pos h2pin_pos _).ne'
  have hlim1 :
      Filter.Tendsto
        (fun n : ℕ ↦
          (((m * n).factorial : ℝ) / (n.factorial : ℝ) ^ m) / (stirl (m * n) / stirl n ^ m))
        Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hstirl_ne).mp hdiv
  have hmul := hlim1.const_mul (Real.sqrt (m : ℝ))
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [hstirl_eq n hn]
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hmpow_ne : (m : ℝ) ^ (m * n) ≠ 0 := pow_ne_zero _ hm_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrpow_ne : (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp [hsqrt_ne, hmpow_ne, hrpow_ne]

/-- Exact asymptotic ratio limit `S m n / prop2HeuristicS m n → smirnovAsymptoticConst m` as
`n → ∞` for fixed `3 ≤ m`. -/
theorem tendsto_S_div_prop2HeuristicS {m : ℕ} (hm : 3 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ (S m n : ℝ) / prop2HeuristicS m n)
      Filter.atTop (nhds (smirnovAsymptoticConst m)) := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
  have hlap := tendsto_asymptoticScale_mul_laplaceFunctional hm
  have hstirl := (tendsto_multinomial_stirling (m := m) (by omega)).mul_const
    ((m : ℝ) / ((m : ℝ) - 1))
  have hden_ne : Real.sqrt (m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1)) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hm_pos).ne' (div_pos hm_pos hm1_pos).ne'
  have hquot := hlap.div hstirl hden_ne
  have hlim_eq :
      ((m : ℝ) ^ (((m : ℝ) - 2) / 2) /
          (((m : ℝ) - 1) * ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2))) /
        (Real.sqrt (m : ℝ) * ((m : ℝ) / ((m : ℝ) - 1))) =
      smirnovAsymptoticConst m := by
    rw [smirnovAsymptoticConst_def, Real.div_rpow hm_pos.le hm2_pos.le]
    have hm_split :
        (m : ℝ) ^ (((m : ℝ) - 1) / 2) =
          (m : ℝ) ^ (((m : ℝ) - 2) / 2) * Real.sqrt (m : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hm_pos]
      congr 1
      ring
    have hm2_rpow_ne : ((m : ℝ) - 2) ^ (((m : ℝ) - 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos hm2_pos _).ne'
    have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr hm_pos).ne'
    have hsqrt_sq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    rw [hm_split]
    apply eq_of_sub_eq_zero
    field_simp [hm_pos.ne', hm1_pos.ne', hm2_rpow_ne, hsqrt_ne]
    rw [hsqrt_sq]
    ring
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hS_rat := S_eq_laplaceFunctional (m := m) (n := n) (by omega) hn
  have hS_real :
      (S m n : ℝ) =
        (m * (m - 1) : ℝ) * (laplaceFunctional (lagQ n ^ 2 * lagP n ^ (m - 2)) : ℝ) := by
    have h := congrArg ((↑) : ℚ → ℝ) hS_rat
    push_cast at h
    exact h
  have hmn_pos : 1 ≤ m * n := Nat.mul_pos (by omega) hn
  have hprob_pow :
      smirnovProb m ^ (m * n - 1) =
        (((m : ℝ) - 1) ^ (m * n) / (m : ℝ) ^ (m * n)) * ((m : ℝ) / ((m : ℝ) - 1)) := by
    rw [smirnovProb_eq_div (by omega)]
    have hmul_pow :
        (((m : ℝ) - 1) / (m : ℝ)) ^ (m * n - 1) * (((m : ℝ) - 1) / (m : ℝ)) =
          ((m : ℝ) - 1) ^ (m * n) / (m : ℝ) ^ (m * n) := by
      rw [← pow_succ, Nat.sub_add_cancel hmn_pos, div_pow]
    have hq_ne : ((m : ℝ) - 1) / (m : ℝ) ≠ 0 := div_ne_zero hm1_pos.ne' hm_pos.ne'
    calc (((m : ℝ) - 1) / (m : ℝ)) ^ (m * n - 1)
        = ((((m : ℝ) - 1) / (m : ℝ)) ^ (m * n - 1) * (((m : ℝ) - 1) / (m : ℝ))) /
            (((m : ℝ) - 1) / (m : ℝ)) := by rw [mul_div_cancel_right₀ _ hq_ne]
      _ = (((m : ℝ) - 1) ^ (m * n) / (m : ℝ) ^ (m * n)) * ((m : ℝ) / ((m : ℝ) - 1)) := by
          rw [hmul_pow, div_div_eq_mul_div, mul_div_assoc]
  dsimp only [Pi.div_apply]
  rw [hS_real, prop2HeuristicS_def, hprob_pow, asymptoticScale_def]
  have hm_coeff_ne : (m * (m - 1) : ℝ) ≠ 0 := mul_ne_zero hm_pos.ne' hm1_pos.ne'
  have hrpow_ne : (2 * Real.pi * (n : ℝ)) ^ (((m : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hm1_pow_ne : ((m : ℝ) - 1) ^ (m * n) ≠ 0 := pow_ne_zero _ hm1_pos.ne'
  have hm_pow_ne : (m : ℝ) ^ (m * n) ≠ 0 := pow_ne_zero _ hm_pos.ne'
  have hM_ne : (((m * n).factorial : ℝ) / (n.factorial : ℝ) ^ m) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  field_simp [hm_pos.ne', hm1_pos.ne', hm_coeff_ne, hrpow_ne, hm1_pow_ne, hm_pow_ne, hM_ne]

/-- Exact asymptotic ratio limit `H m n / prop2HeuristicH m n → smirnovAsymptoticConst m` as
`n → ∞` for fixed `3 ≤ m`. -/
theorem tendsto_H_div_prop2HeuristicH {m : ℕ} (hm : 3 ≤ m) :
    Filter.Tendsto (fun n : ℕ ↦ (H m n : ℝ) / prop2HeuristicH m n)
      Filter.atTop (nhds (smirnovAsymptoticConst m)) := by
  refine (tendsto_S_div_prop2HeuristicS hm).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hN : 3 ≤ m * n := by
    calc 3 = 3 * 1 := by norm_num
      _ ≤ m * n := Nat.mul_le_mul hm hn
  have hH_rat := H_eq_S_mul_factorial_pow_div m n (by omega) hn (Or.inl hN)
  have hH_real :
      (H m n : ℝ) = ((n.factorial : ℝ) ^ m / (2 * (m : ℝ) * (n : ℝ))) * (S m n : ℝ) := by
    have h := congrArg ((↑) : ℚ → ℝ) hH_rat
    push_cast at h
    exact h
  rw [hH_real, prop2HeuristicH_eq_mul_prop2HeuristicS (by omega) hn]
  have hfac_ne : (n.factorial : ℝ) ^ m / (2 * (m : ℝ) * (n : ℝ)) ≠ 0 :=
    div_ne_zero (pow_ne_zero m (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
      (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
        (Nat.cast_ne_zero.mpr (by omega)))
  exact (mul_div_mul_left _ _ hfac_ne).symm

/-- Sharp `1 + o(1)` asymptotic equivalence for balanced circular Smirnov word counts `S m n` as
`n → ∞` for fixed `3 ≤ m`. -/
theorem S_isEquivalent_asymptotic {m : ℕ} (hm : 3 ≤ m) :
    (fun n : ℕ ↦ (S m n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ smirnovAsymptoticConst m * prop2HeuristicS m n) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hc_ne : smirnovAsymptoticConst m ≠ 0 := (smirnovAsymptoticConst_pos hm).ne'
  have hdiv := (tendsto_S_div_prop2HeuristicS hm).div_const (smirnovAsymptoticConst m)
  rw [div_self hc_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  simp only [Pi.div_apply, div_div, mul_comm (smirnovAsymptoticConst m)]

/-- Sharp `1 + o(1)` asymptotic equivalence for balanced equipartite Hamiltonian cycle counts
`H m n` as `n → ∞` for fixed `3 ≤ m`. -/
theorem H_isEquivalent_asymptotic {m : ℕ} (hm : 3 ≤ m) :
    (fun n : ℕ ↦ (H m n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ smirnovAsymptoticConst m * prop2HeuristicH m n) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hc_ne : smirnovAsymptoticConst m ≠ 0 := (smirnovAsymptoticConst_pos hm).ne'
  have hdiv := (tendsto_H_div_prop2HeuristicH hm).div_const (smirnovAsymptoticConst m)
  rw [div_self hc_ne] at hdiv
  refine hdiv.congr fun n ↦ ?_
  simp only [Pi.div_apply, div_div, mul_comm (smirnovAsymptoticConst m)]

/-- Disproof of the unscaled `1 + o(1)` asymptotic equivalence between `S m n` and
`prop2HeuristicS m n` for every `3 ≤ m`. -/
theorem not_S_isEquivalent_prop2HeuristicS {m : ℕ} (hm : 3 ≤ m) :
    ¬ ((fun n : ℕ ↦ (S m n : ℝ)) ~[Filter.atTop] prop2HeuristicS m) := by
  intro heq
  have hne : ∀ᶠ n : ℕ in Filter.atTop, prop2HeuristicS m n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦ (prop2HeuristicS_pos hm n).ne'
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hlim := tendsto_nhds_unique (tendsto_S_div_prop2HeuristicS hm) h1
  exact smirnovAsymptoticConst_ne_one hm hlim

/-- Disproof of the unscaled `1 + o(1)` asymptotic equivalence between `H m n` and
`prop2HeuristicH m n` for every `3 ≤ m`. -/
theorem not_H_isEquivalent_prop2HeuristicH {m : ℕ} (hm : 3 ≤ m) :
    ¬ ((fun n : ℕ ↦ (H m n : ℝ)) ~[Filter.atTop] prop2HeuristicH m) := by
  intro heq
  have hne : ∀ᶠ n : ℕ in Filter.atTop, prop2HeuristicH m n ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (prop2HeuristicH_pos hm hn).ne'
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp heq
  have hlim := tendsto_nhds_unique (tendsto_H_div_prop2HeuristicH hm) h1
  exact smirnovAsymptoticConst_ne_one hm hlim

/-- Exact `=Θ[Filter.atTop]` order-of-magnitude equivalence between `S m n` and
`prop2HeuristicS m n` for fixed `3 ≤ m`. -/
theorem S_isTheta_prop2HeuristicS {m : ℕ} (hm : 3 ≤ m) :
    (fun n : ℕ ↦ (S m n : ℝ)) =Θ[Filter.atTop] prop2HeuristicS m :=
  (Asymptotics.isTheta_const_mul_right (smirnovAsymptoticConst_pos hm).ne').mp
    (S_isEquivalent_asymptotic hm).isTheta

/-- Exact `=Θ[Filter.atTop]` order-of-magnitude equivalence between `H m n` and
`prop2HeuristicH m n` for fixed `3 ≤ m`. -/
theorem H_isTheta_prop2HeuristicH {m : ℕ} (hm : 3 ≤ m) :
    (fun n : ℕ ↦ (H m n : ℝ)) =Θ[Filter.atTop] prop2HeuristicH m :=
  (Asymptotics.isTheta_const_mul_right (smirnovAsymptoticConst_pos hm).ne').mp
    (H_isEquivalent_asymptotic hm).isTheta

end PropositionTwo

/-! ### Section 4: Logarithmic Asymptotic Expansions (`cor:log-asymptotic`) -/

section CorollaryTwo

private lemma log_prop2HeuristicH_eq {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    Real.log (prop2HeuristicH m n) =
      Real.log ((m : ℝ) - 1) - Real.log (2 * (n : ℝ)) +
        Real.log (((m * n).factorial : ℝ)) +
        ((m * n : ℝ) - 1) * Real.log (smirnovProb m) := by
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < ((m * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hq_pos : 0 < smirnovProb m := smirnovProb_pos (by omega)
  have hmn1 : 1 ≤ m * n := Nat.mul_pos (by omega) hn
  rw [prop2HeuristicH_def, Real.log_mul (div_pos (mul_pos hm1_pos hfac_pos) h2n_pos).ne'
    (pow_pos hq_pos _).ne', Real.log_div (mul_pos hm1_pos hfac_pos).ne' h2n_pos.ne',
    Real.log_mul hm1_pos.ne' hfac_pos.ne', Real.log_pow, Nat.cast_sub hmn1, Nat.cast_mul,
    Nat.cast_one]
  ring

/-- Refined constant-term limit for the logarithmic expansion of `H m n`: subtracting
`log (m - 1) - log (2 n) + log ((m n)!) + (m n - 1) log q_m` from `log (H m n)` converges to
`log (smirnovAsymptoticConst m)` as `n → ∞` for fixed `3 ≤ m`. -/
theorem tendsto_log_H_sub_stirlingBase {m : ℕ} (hm : 3 ≤ m) :
    Filter.Tendsto
      (fun n : ℕ ↦
        Real.log (H m n : ℝ) -
          (Real.log ((m : ℝ) - 1) - Real.log (2 * (n : ℝ)) +
            Real.log (((m * n).factorial : ℝ)) +
            ((m * n : ℝ) - 1) * Real.log (smirnovProb m)))
      Filter.atTop
      (nhds (Real.log (smirnovAsymptoticConst m))) := by
  have hlog := (Real.continuousAt_log (smirnovAsymptoticConst_pos hm).ne').tendsto.comp
    (tendsto_H_div_prop2HeuristicH hm)
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hH_pos : (0 : ℝ) < (H m n : ℝ) := Nat.cast_pos.mpr (H_pos hm hn)
  have hp_pos : 0 < prop2HeuristicH m n := prop2HeuristicH_pos hm hn
  simp only [Function.comp_apply]
  rw [Real.log_div hH_pos.ne' hp_pos.ne', log_prop2HeuristicH_eq hm hn]

/-- Logarithmic expansion with `O(1)` remainder: for fixed `3 ≤ m`,
`log (H m n) - (log (m - 1) - log (2 n) + log ((m n)!) + (m n - 1) log q_m) = O(1)` as `n → ∞`. -/
theorem log_H_sub_stirlingBase_isBigO_one {m : ℕ} (hm : 3 ≤ m) :
    (fun n : ℕ ↦
      Real.log (H m n : ℝ) -
        (Real.log ((m : ℝ) - 1) - Real.log (2 * (n : ℝ)) +
          Real.log (((m * n).factorial : ℝ)) +
          ((m * n : ℝ) - 1) * Real.log (smirnovProb m))) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) :=
  (tendsto_log_H_sub_stirlingBase hm).isBigO_one ℝ

private lemma one_isBigO_log_natCast :
    (fun _ : ℕ ↦ (1 : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp_lt : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le Real.exp_one_lt_three hn3
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hexp_lt
    rw [Real.log_exp] at hlt
    exact hlt.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, one_mul,
    abs_of_nonneg (by linarith)]
  exact hlog_ge

/-- Logarithmic Stirling expansion with `O(log n)` remainder: for fixed `3 ≤ m`,
`log (H m n) - (m n log n + n (m log m + m log q_m - m)) = O(log n)` as `n → ∞`. -/
theorem log_H_sub_mainTerm_isBigO_log {m : ℕ} (hm : 3 ≤ m) :
    (fun n : ℕ ↦
      Real.log (H m n : ℝ) -
        ((m : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
          (n : ℝ) * ((m : ℝ) * Real.log (m : ℝ) +
            (m : ℝ) * Real.log (smirnovProb m) - (m : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ Real.log (n : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_log :
      (fun n : ℕ ↦
        Real.log (H m n : ℝ) -
          (Real.log ((m : ℝ) - 1) - Real.log (2 * (n : ℝ)) +
            Real.log (((m * n).factorial : ℝ)) +
            ((m * n : ℝ) - 1) * Real.log (smirnovProb m))) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    (log_H_sub_stirlingBase_isBigO_one hm).trans one_isBigO_log_natCast
  have hstirl_lim :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq (m * n)))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) :=
    ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi).comp (tendsto_mul_left_atTop (by omega))
  have hstirl_log :
      (fun n : ℕ ↦ Real.log (Stirling.stirlingSeq (m * n))) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    (hstirl_lim.isBigO_one ℝ).trans one_isBigO_log_natCast
  let C : ℝ :=
    Real.log ((m : ℝ) - 1) - Real.log 2 + 1 / 2 * Real.log (2 * (m : ℝ)) -
      Real.log (smirnovProb m)
  have hconst_log :
      (fun _ : ℕ ↦ C) =O[Filter.atTop] (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    ((tendsto_const_nhds (x := C)).isBigO_one ℝ).trans one_isBigO_log_natCast
  have hhalf_log :
      (fun n : ℕ ↦ -(1 / 2 : ℝ) * Real.log (n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ Real.log (n : ℝ)) :=
    (Asymptotics.isBigO_refl (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop).const_mul_left _
  have hsum := ((h1_log.add hstirl_log).add hconst_log).add hhalf_log
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hform := Stirling.log_stirlingSeq_formula (m * n)
  rw [Nat.cast_mul] at hform
  have hlog_div :
      Real.log (((m : ℝ) * (n : ℝ)) / Real.exp 1) =
        Real.log (m : ℝ) + Real.log (n : ℝ) - 1 := by
    rw [Real.log_div (mul_pos hm_pos hn_pos).ne' (Real.exp_pos 1).ne',
      Real.log_mul hm_pos.ne' hn_pos.ne', Real.log_exp]
  have hlog_2mn :
      Real.log (2 * ((m : ℝ) * (n : ℝ))) = Real.log (2 * (m : ℝ)) + Real.log (n : ℝ) := by
    rw [← mul_assoc, Real.log_mul (by positivity) hn_pos.ne']
  have hlog_2n : Real.log (2 * (n : ℝ)) = Real.log 2 + Real.log (n : ℝ) :=
    Real.log_mul two_ne_zero hn_pos.ne'
  rw [hlog_div, hlog_2mn] at hform
  dsimp only [Pi.add_apply, C]
  rw [hlog_2n]
  linarith

/-- Leading factorial-exponential growth rate: for fixed `3 ≤ m`,
`log (H m n) - m n log n = Θ(n)` as `n → ∞`. -/
theorem log_H_sub_mul_log_isTheta {m : ℕ} (hm : 3 ≤ m) :
    (fun n : ℕ ↦ Real.log (H m n : ℝ) - (m : ℝ) * (n : ℝ) * Real.log (n : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ)) := by
  let c : ℝ := (m : ℝ) * Real.log (m : ℝ) + (m : ℝ) * Real.log (smirnovProb m) - (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hc_eq : c = (m : ℝ) * (Real.log ((m : ℝ) - 1) - 1) := by
    dsimp only [c]
    rw [smirnovProb_eq_div (by omega), Real.log_div hm1_pos.ne' hm_pos.ne']
    ring
  have hc_ne : c ≠ 0 := by
    rw [hc_eq]
    apply mul_ne_zero hm_pos.ne'
    rcases eq_or_lt_of_le hm with rfl | hm4
    · norm_num
      have hlt : Real.log 2 < 1 := by
        have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) Real.exp_one_gt_two
        rwa [Real.log_exp] at h
      linarith
    · have hm4R : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have hexp_lt : Real.exp 1 < (m : ℝ) - 1 := by linarith [Real.exp_one_lt_three]
      have hgt : 1 < Real.log ((m : ℝ) - 1) := by
        have h := Real.log_lt_log (Real.exp_pos 1) hexp_lt
        rwa [Real.log_exp] at h
      linarith
  have hlin_theta :
      (fun n : ℕ ↦ (n : ℝ) * c) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) := by
    have hmul : (fun n : ℕ ↦ c * (n : ℝ)) =Θ[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
      (Asymptotics.isTheta_const_mul_left hc_ne).mpr (Asymptotics.isTheta_refl _ _)
    exact Filter.EventuallyEq.trans_isTheta
      (Filter.Eventually.of_forall fun n ↦ mul_comm (n : ℝ) c) hmul
  have hlog_littleO :
      (fun n : ℕ ↦ Real.log (n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)) :=
    Real.isLittleO_log_id_atTop.comp_tendsto tendsto_natCast_atTop_atTop
  have hrem_littleO :
      (fun n : ℕ ↦
        Real.log (H m n : ℝ) -
          ((m : ℝ) * (n : ℝ) * Real.log (n : ℝ) + (n : ℝ) * c)) =o[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ)) :=
    (log_H_sub_mainTerm_isBigO_log hm).trans_isLittleO hlog_littleO
  refine Filter.EventuallyEq.trans_isTheta ?_ (hlin_theta.add_isLittleO hrem_littleO)
  exact Filter.Eventually.of_forall fun n ↦ by dsimp only [Pi.add_apply]; ring

end CorollaryTwo

/-! ### Section 5: Successive Ratios `R_m(n) = H_m(n + 1) / H_m(n)` -/

section SuccessiveRatios

/-- Successive ratio `R_m(n) = H_m(n + 1) / H_m(n)` of balanced equipartite Hamiltonian cycle
counts. -/
noncomputable def successiveRatio (m n : ℕ) : ℝ :=
  (H m (n + 1) : ℝ) / (H m n : ℝ)

/-- Definitional expansion of `successiveRatio`. -/
theorem successiveRatio_def (m n : ℕ) :
    successiveRatio m n = (H m (n + 1) : ℝ) / (H m n : ℝ) := by rfl

/-- Strict positivity `0 < successiveRatio m n` for all `3 ≤ m` and `1 ≤ n` (confirming the
denominator `H m n` is strictly positive throughout the intended domain). -/
theorem successiveRatio_pos {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    0 < successiveRatio m n := by
  rw [successiveRatio_def]
  exact div_pos (Nat.cast_pos.mpr (H_pos hm (by omega))) (Nat.cast_pos.mpr (H_pos hm hn))

private lemma factorial_add_eq_mul_prod_Icc (a d : ℕ) :
    (a + d).factorial = a.factorial * ∏ k ∈ Finset.Icc 1 d, (a + k) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ d + 1), ← add_assoc, Nat.factorial_succ, ih]
    ring

private lemma factorial_mul_succ_div_eq_prod_Icc (m n : ℕ) :
    ((m * (n + 1)).factorial : ℝ) / ((m * n).factorial : ℝ) =
      ∏ k ∈ Finset.Icc 1 m, ((m * n : ℝ) + (k : ℝ)) := by
  have hnat : (m * (n + 1)).factorial = (m * n).factorial * ∏ k ∈ Finset.Icc 1 m, (m * n + k) := by
    rw [show m * (n + 1) = m * n + m by ring]
    exact factorial_add_eq_mul_prod_Icc (m * n) m
  have hcast :
      ((m * (n + 1)).factorial : ℝ) =
        ((m * n).factorial : ℝ) * ∏ k ∈ Finset.Icc 1 m, ((m * n : ℝ) + (k : ℝ)) := by
    rw [hnat]
    push_cast
    rfl
  have hne : ((m * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hcast, mul_div_cancel_left₀ _ hne]

/-- Asymptotic equivalence of the successive ratio `R_m(n) = H_m(n + 1) / H_m(n)` in factorial
quotient form as `n → ∞` for fixed `3 ≤ m`. -/
theorem successiveRatio_isEquivalent_factorial {m : ℕ} (hm : 3 ≤ m) :
    successiveRatio m ~[Filter.atTop]
      (fun n : ℕ ↦ (((m * (n + 1)).factorial : ℝ) / ((m * n).factorial : ℝ)) *
        ((n : ℝ) / ((n : ℝ) + 1)) * smirnovProb m ^ m) := by
  have hH := H_isEquivalent_asymptotic hm
  have hH_succ :
      (fun n : ℕ ↦ (H m (n + 1) : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ smirnovAsymptoticConst m * prop2HeuristicH m (n + 1)) :=
    hH.comp_tendsto (Filter.tendsto_add_atTop_nat 1)
  have hdiv := hH_succ.div hH
  refine (Filter.EventuallyEq.of_eq (funext fun n ↦ (successiveRatio_def m n))).trans_isEquivalent
    (hdiv.trans_eventuallyEq ?_)
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hc_ne : smirnovAsymptoticConst m ≠ 0 := (smirnovAsymptoticConst_pos hm).ne'
  have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hq_ne : smirnovProb m ≠ 0 := (smirnovProb_pos (by omega)).ne'
  have hfac_ne : ((m * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hexp : m * (n + 1) - 1 = (m * n - 1) + m := by
    have hmn : 1 ≤ m * n := Nat.mul_pos (by omega) hn
    have : m * (n + 1) = m * n + m := by ring
    omega
  dsimp only [Pi.div_apply]
  rw [prop2HeuristicH_def, prop2HeuristicH_def, hexp, pow_add, Nat.cast_add, Nat.cast_one]
  have hq_pow_ne : smirnovProb m ^ (m * n - 1) ≠ 0 := pow_ne_zero _ hq_ne
  field_simp [hc_ne, hm1_ne, hn_pos.ne', hn1_pos.ne', hfac_ne, hq_pow_ne]

/-- Asymptotic equivalence of the successive ratio `R_m(n) = H_m(n + 1) / H_m(n)` in rising
product form `(∏_{k=1}^m (m n + k)) (n / (n + 1)) q_m^m` as `n → ∞` for fixed `3 ≤ m`. -/
theorem successiveRatio_isEquivalent_prod {m : ℕ} (hm : 3 ≤ m) :
    successiveRatio m ~[Filter.atTop]
      (fun n : ℕ ↦ (∏ k ∈ Finset.Icc 1 m, ((m * n : ℝ) + (k : ℝ))) *
        ((n : ℝ) / ((n : ℝ) + 1)) * smirnovProb m ^ m) := by
  refine (successiveRatio_isEquivalent_factorial hm).trans_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun n ↦ by
    dsimp only
    rw [factorial_mul_succ_div_eq_prod_Icc]

end SuccessiveRatios

end Papers.arxiv_2510_26597
