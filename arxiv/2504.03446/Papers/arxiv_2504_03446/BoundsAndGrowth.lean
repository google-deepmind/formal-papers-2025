module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lebowitz-Lockard, "On a theorem of
   Erdős and Loxton", arXiv:2504.03446v1, https://arxiv.org/abs/2504.03446v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ErdosLoxton
public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant
public import PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainGrowth
import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.ChainMainTerm
import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unrestricted Divisor-Chain Asymptotics, Pointwise Bounds, and Conjecture 8

Formalizes Theorem 5 (Section 1) and all results of Section 3 of Noah Lebowitz-Lockard,
*On a theorem of Erdős and Loxton* (`arXiv:2504.03446v1`):
- **Theorem 5 (unrestricted divisor-chain partitions $f(n)$)**: disproof of the paper's shifted
  linear-logarithmic coefficients (`theorem_5_shifted_counterexample`), unconditional
  $O((\log\log n)^2)$ error bound (`theorem_5_unconditional_sub_isBigO`), quadratic leading order
  (`theorem_5_leading_order`), and repaired periodic expansion (`theorem_5_repaired_periodic`, via
  Erdős–Loxton's Theorem 3 proved unconditionally in
  `PaperLib.Nat.exists_periodic_log_divisorChainCount_expanded`);
- **Section 3 running-maximum bounds**: `runningMaxDistinct`, `runningMaxStrict`, interval bounds
  $A(n)/n \le \max_{k \le n} a(k) \le A(n)$ and $B(n)/n \le \max_{k \le n} b(k) \le B(n)$,
  asymptotic running-maximum sandwich `running_max_bounds_of_tendsto`, and the explicit
  counterexample $a(23) = 4 < 96/23 = A(23)/23$ to the pointwise claim $a(n) \ge A(n)/n$;
- **Theorem 7 & Section 3 recurrences / pointwise bounds**: $g(n) \le n^{\rho}$
  (`theorem_7_g_le_rpow`), exact divisor recurrences for $b(n)$ (`b_recurrence`) and $a(n)$
  (`a_recurrence_strict`), Coppersmith–Lowenstein bounds $b(n) \le n^{\rho}$ and
  $a(n) \le 2n^{\rho}$ for $n \ge 1$, together with counterexamples to the literal claims
  $b(1) = 1$ (`b_one_ne_one`) and $a(n) = \sum_{d \mid n} a(n/d - 1)$ at $n = 2$ and $n = 10$;
- **Conjecture 8 & minimal order**: $b(p) = 1$ for every prime $p$ (`b_prime_eq_one`),
  asymptotic-equivalence (`conjecture_8_isTheta_iff`) and two-sided constant (`conjecture_8_iff`)
  characterizations of `PaperLib.Nat.DistinctDivisorChainOrderConjecture`, and the unconditional
  prime obstruction `conjecture_8_prime_obstruction`.

All declarations in this module are proved unconditionally under standard Lean axioms.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

/-! ### 1. Theorem 5: unrestricted divisor-chain partitions `f(n)` -/

/-- Counterexample to the literal linear-logarithmic coefficients stated in Theorem 5 of the
paper: for every `1`-periodic function `V : ℝ → ℝ`, adding `log n - log log n` to the true main
term `PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm n` yields a shifted formula that
cannot agree with `log f(n)` up to `o(1)`. Proved unconditionally under standard Lean axioms. -/
theorem theorem_5_shifted_counterexample (V : ℝ → ℝ) (hV : Function.Periodic V 1) :
    ¬ Tendsto
      (fun n : ℕ ↦
        Real.log (Nat.divisorChainCount n : ℝ) -
          ((1 / (2 * Real.log 2)) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) ^ 2 +
            ((1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log (n : ℝ) -
            (1 + Real.log (Real.log 2) / Real.log 2) * Real.log (Real.log (n : ℝ)) +
            V ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)))
      atTop (𝓝 0) := by
  have h :=
    Nat.not_exists_periodic_shifted_divisorChainMainTerm (by norm_num : (1 : ℝ) ≠ 0) V hV
  refine fun hlim ↦ h (hlim.congr fun n ↦ ?_)
  have heq :=
    PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_add_log_sub_log_log (n : ℝ)
  linarith

/-- Unconditional `O((log log n) ^ 2)` error estimate for `log f(n)` against the corrected
Erdős–Loxton main term under standard Lean axioms. -/
theorem theorem_5_unconditional_sub_isBigO :
    (fun n : ℕ ↦
      Real.log (Nat.divisorChainCount n : ℝ) -
        ((1 / (2 * Real.log 2)) * (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) ^ 2 +
          (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log (n : ℝ) -
          (Real.log (Real.log 2) / Real.log 2) * Real.log (Real.log (n : ℝ))))
      =O[atTop] fun n : ℕ ↦ (Real.log (Real.log (n : ℝ))) ^ 2 := by
  simpa only [← PaperLib.NumberTheory.DivisorPartition.divisorChainMainTerm_def] using
    Nat.isBigO_log_divisorChainCount_sub

/-- Unconditional quadratic leading order: `log f(n) ~ (log n) ^ 2 / (2 log 2)` as `n → ∞`
under standard Lean axioms. -/
theorem theorem_5_leading_order :
    Tendsto
      (fun n : ℕ ↦
        Real.log (Nat.divisorChainCount n : ℝ) / ((Real.log (n : ℝ)) ^ 2 / (2 * Real.log 2)))
      atTop (𝓝 1) :=
  Nat.tendsto_log_divisorChainCount_div_sq

/-- Repaired Theorem 5 (Erdős–Loxton 1979, Theorem 3): there exists a `1`-periodic function
`V : ℝ → ℝ` satisfying the full `o(1)` expansion with coefficients
`(-1/2 + (1 + log log 2)/log 2)` and `-(log log 2 / log 2)`. Proved unconditionally under
standard Lean axioms via `PaperLib.Nat.exists_periodic_log_divisorChainCount_expanded`. -/
theorem theorem_5_repaired_periodic :
    ∃ V : ℝ → ℝ, Function.Periodic V 1 ∧
      Tendsto
        (fun n : ℕ ↦
          Real.log (Nat.divisorChainCount n : ℝ) -
            ((1 / (2 * Real.log 2)) *
                (Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) ^ 2 +
              (-(1 / 2 : ℝ) + (1 + Real.log (Real.log 2)) / Real.log 2) * Real.log (n : ℝ) -
              (Real.log (Real.log 2) / Real.log 2) * Real.log (Real.log (n : ℝ)) +
              V ((Real.log (n : ℝ) - Real.log (Real.log (n : ℝ))) / Real.log 2)))
        atTop (𝓝 0) :=
  PaperLib.Nat.exists_periodic_log_divisorChainCount_expanded

/-! ### 2. Running-maximum definitions, elementary bounds, and `n = 23` counterexample -/

/-- Running maximum `max_{1 ≤ k ≤ n} a(k)` of the distinct divisor-chain count. -/
def runningMaxDistinct (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup Nat.distinctDivisorChainCount

/-- Unfolded equality for `runningMaxDistinct`. -/
theorem runningMaxDistinct_def (n : ℕ) :
    runningMaxDistinct n = (Finset.Icc 1 n).sup Nat.distinctDivisorChainCount := by
  rfl

/-- Base value `runningMaxDistinct 0 = 0`. -/
@[simp] theorem runningMaxDistinct_zero : runningMaxDistinct 0 = 0 := by
  simp [runningMaxDistinct_def]

/-- Every `a(k)` with `1 ≤ k ≤ n` is bounded above by `runningMaxDistinct n`. -/
theorem le_runningMaxDistinct {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.distinctDivisorChainCount k ≤ runningMaxDistinct n := by
  rw [runningMaxDistinct_def]
  exact Finset.le_sup (f := Nat.distinctDivisorChainCount) (Finset.mem_Icc.2 ⟨hk, hkn⟩)

/-- Monotonicity of `runningMaxDistinct`. -/
theorem runningMaxDistinct_mono : Monotone runningMaxDistinct := fun _ _ hmn ↦ by
  rw [runningMaxDistinct_def, runningMaxDistinct_def]
  exact Finset.sup_mono (Finset.Icc_subset_Icc_right hmn)

/-- Running maximum `max_{1 ≤ k ≤ n} b(k)` of the strict divisor-chain count. -/
def runningMaxStrict (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup Nat.strictDivisorChainCount

/-- Unfolded equality for `runningMaxStrict`. -/
theorem runningMaxStrict_def (n : ℕ) :
    runningMaxStrict n = (Finset.Icc 1 n).sup Nat.strictDivisorChainCount := by
  rfl

/-- Base value `runningMaxStrict 0 = 0`. -/
@[simp] theorem runningMaxStrict_zero : runningMaxStrict 0 = 0 := by
  simp [runningMaxStrict_def]

/-- Every `b(k)` with `1 ≤ k ≤ n` is bounded above by `runningMaxStrict n`. -/
theorem le_runningMaxStrict {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.strictDivisorChainCount k ≤ runningMaxStrict n := by
  rw [runningMaxStrict_def]
  exact Finset.le_sup (f := Nat.strictDivisorChainCount) (Finset.mem_Icc.2 ⟨hk, hkn⟩)

/-- Monotonicity of `runningMaxStrict`. -/
theorem runningMaxStrict_mono : Monotone runningMaxStrict := fun _ _ hmn ↦ by
  rw [runningMaxStrict_def, runningMaxStrict_def]
  exact Finset.sup_mono (Finset.Icc_subset_Icc_right hmn)

/-- Upper bound `runningMaxDistinct n ≤ A(n)` for every `n : ℕ`. -/
theorem runningMaxDistinct_le_A (n : ℕ) :
    (runningMaxDistinct n : ℝ) ≤ Nat.distinctDivisorChainSum (n : ℝ) := by
  rw [Nat.distinctDivisorChainSum_natCast, runningMaxDistinct_def]
  norm_cast
  exact Finset.sup_le fun k hk ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk

/-- Upper bound `runningMaxStrict n ≤ B(n)` for every `n : ℕ`. -/
theorem runningMaxStrict_le_B (n : ℕ) :
    (runningMaxStrict n : ℝ) ≤ Nat.strictDivisorChainSum (n : ℝ) := by
  rw [Nat.strictDivisorChainSum_natCast, runningMaxStrict_def]
  norm_cast
  exact Finset.sup_le fun k hk ↦
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk

/-- Pointwise upper bound `a(n) ≤ A(n)` for `n ≥ 1`. -/
theorem a_le_A_self {n : ℕ} (hn : 1 ≤ n) :
    (Nat.distinctDivisorChainCount n : ℝ) ≤ Nat.distinctDivisorChainSum (n : ℝ) :=
  (Nat.cast_le.2 (le_runningMaxDistinct hn le_rfl)).trans (runningMaxDistinct_le_A n)

/-- Pointwise upper bound `b(n) ≤ B(n)` for `n ≥ 1`. -/
theorem b_le_B_self {n : ℕ} (hn : 1 ≤ n) :
    (Nat.strictDivisorChainCount n : ℝ) ≤ Nat.strictDivisorChainSum (n : ℝ) :=
  (Nat.cast_le.2 (le_runningMaxStrict hn le_rfl)).trans (runningMaxStrict_le_B n)

/-- Lower bound `A(n) / n ≤ runningMaxDistinct n` for `n ≥ 1`. -/
theorem A_div_le_runningMaxDistinct {n : ℕ} (hn : 1 ≤ n) :
    Nat.distinctDivisorChainSum (n : ℝ) / (n : ℝ) ≤ (runningMaxDistinct n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [div_le_iff₀ hn_pos, Nat.distinctDivisorChainSum_natCast]
  calc
    ∑ k ∈ Finset.Icc 1 n, (Nat.distinctDivisorChainCount k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 n, (runningMaxDistinct n : ℝ) :=
          Finset.sum_le_sum fun k hk ↦
            Nat.cast_le.2 (le_runningMaxDistinct (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)
    _ = (runningMaxDistinct n : ℝ) * (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : n + 1 - 1 = n := by omega
          rw [hcard, mul_comm]

/-- Lower bound `B(n) / n ≤ runningMaxStrict n` for `n ≥ 1`. -/
theorem B_div_le_runningMaxStrict {n : ℕ} (hn : 1 ≤ n) :
    Nat.strictDivisorChainSum (n : ℝ) / (n : ℝ) ≤ (runningMaxStrict n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [div_le_iff₀ hn_pos, Nat.strictDivisorChainSum_natCast]
  calc
    ∑ k ∈ Finset.Icc 1 n, (Nat.strictDivisorChainCount k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc 1 n, (runningMaxStrict n : ℝ) :=
          Finset.sum_le_sum fun k hk ↦
            Nat.cast_le.2 (le_runningMaxStrict (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2)
    _ = (runningMaxStrict n : ℝ) * (n : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : n + 1 - 1 = n := by omega
          rw [hcard, mul_comm]

private def bFastPrefix : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let prev := bFastPrefix n
    let val := ∑ d ∈ Finset.Icc 2 (n + 1),
      if d ∣ n + 1 then prev.getD ((n + 1) / d - 1) 0 else 0
    prev ++ [val]

private lemma bFastPrefix_length (N : ℕ) : (bFastPrefix N).length = N + 1 := by
  induction N with
  | zero => rfl
  | succ n ih => simp [bFastPrefix, ih]

private lemma list_getD_append_left {α : Type*} (l r : List α) (d : α) {k : ℕ}
    (hk : k < l.length) : (l ++ r).getD k d = l.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private lemma list_getD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

private lemma bFastPrefix_getD_eq (N : ℕ) :
    ∀ k ≤ N, (bFastPrefix N).getD k 0 = Nat.strictDivisorChainCount k := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [bFastPrefix]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_eq_of_le hk with hk_lt | rfl
    · have hk_len : k < (bFastPrefix n).length := by rw [bFastPrefix_length]; omega
      change (bFastPrefix n ++ [_]).getD k 0 = Nat.strictDivisorChainCount k
      rw [list_getD_append_left _ _ _ hk_len]
      exact ih k (by omega)
    · have hlen : (bFastPrefix n).length = n + 1 := bFastPrefix_length n
      change (bFastPrefix n ++ [_]).getD (n + 1) 0 = Nat.strictDivisorChainCount (n + 1)
      rw [← hlen, list_getD_append_singleton, hlen]
      rw [Nat.strictDivisorChainCount_eq_sum_divisors (Nat.succ_pos n)]
      have hsub :
          (∑ d ∈ Finset.Icc 2 (n + 1),
            if d ∣ n + 1 then (bFastPrefix n).getD ((n + 1) / d - 1) 0 else 0) =
          ∑ d ∈ (Finset.Icc 2 (n + 1)).filter (· ∣ n + 1),
            (bFastPrefix n).getD ((n + 1) / d - 1) 0 := by
        rw [Finset.sum_filter]
      have hfil : (Finset.Icc 2 (n + 1)).filter (· ∣ n + 1) = (n + 1).divisors.erase 1 := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_erase, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨hd2, _⟩, hdvd⟩
          exact ⟨by omega, hdvd, Nat.succ_ne_zero n⟩
        · rintro ⟨hd1, hdvd, _⟩
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
          have hd_le : d ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
          exact ⟨⟨by omega, hd_le⟩, hdvd⟩
      rw [hsub, hfil]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : d ≠ 1 := (Finset.mem_erase.1 hd).1
      have hd_dvd : d ∣ n + 1 := (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.succ_pos n)
      have hquot : (n + 1) / d < n + 1 := Nat.div_lt_self (Nat.succ_pos n) (by omega)
      exact ih ((n + 1) / d - 1) (by omega)

private def bFast (n : ℕ) : ℕ :=
  (bFastPrefix n).getD n 0

private lemma bFast_eq (n : ℕ) : bFast n = Nat.strictDivisorChainCount n :=
  bFastPrefix_getD_eq n n le_rfl

private def aFast (n : ℕ) : ℕ :=
  if n = 0 then 1 else bFast n + bFast (n - 1)

private lemma aFast_eq (n : ℕ) : aFast n = Nat.distinctDivisorChainCount n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [aFast]
  · simp only [aFast, hn0, ↓reduceIte, bFast_eq]
    exact (Nat.distinctDivisorChainCount_eq_add (Nat.pos_of_ne_zero hn0)).symm

/-- Exact evaluation `a(23) = 4`. -/
theorem a_twenty_three_eq_four : Nat.distinctDivisorChainCount 23 = 4 := by
  rw [← aFast_eq]
  decide

/-- Exact evaluation `A(23) = 96`. -/
theorem A_twenty_three_eq_ninety_six : Nat.distinctDivisorChainSum 23 = 96 := by
  rw [show (23 : ℝ) = ((23 : ℕ) : ℝ) by norm_num, Nat.distinctDivisorChainSum_natCast]
  have hsum : ∑ k ∈ Finset.Icc 1 23, Nat.distinctDivisorChainCount k = 96 := by
    simp_rw [← aFast_eq]
    decide
  exact_mod_cast hsum

/-- Counterexample to the literal pointwise claim `a(n) ≥ A(n) / n` in Section 3: at the prime
`n = 23`, `a(23) = 4 < 96 / 23 = A(23) / 23`. -/
theorem a_ge_A_div_counterexample :
    (Nat.distinctDivisorChainCount 23 : ℝ) < Nat.distinctDivisorChainSum 23 / 23 := by
  rw [a_twenty_three_eq_four, A_twenty_three_eq_ninety_six]
  norm_num

/-- Asymptotic sandwich for the running maxima `max_{n ≤ x} a(n)` and `max_{n ≤ x} b(n)` from
`A(x) ~ c x ^ ρ` and `B(x) ~ (c / 2) x ^ ρ`. -/
theorem running_max_bounds_of_tendsto {c : ℝ} (hc : 0 < c)
    (hA : Tendsto
      (fun x : ℝ ↦ Nat.distinctDivisorChainSum x / (c * x ^ Real.kalmarConstant))
      atTop (𝓝 1))
    (hB : Tendsto
      (fun x : ℝ ↦ Nat.strictDivisorChainSum x / ((c / 2) * x ^ Real.kalmarConstant))
      atTop (𝓝 1)) :
    ∀ ε > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      (1 - ε) * (c * x ^ (Real.kalmarConstant - 1)) ≤ (runningMaxDistinct ⌊x⌋₊ : ℝ) ∧
      (runningMaxDistinct ⌊x⌋₊ : ℝ) ≤ (1 + ε) * (c * x ^ Real.kalmarConstant) ∧
      (1 - ε) * ((c / 2) * x ^ (Real.kalmarConstant - 1)) ≤ (runningMaxStrict ⌊x⌋₊ : ℝ) ∧
      (runningMaxStrict ⌊x⌋₊ : ℝ) ≤ (1 + ε) * ((c / 2) * x ^ Real.kalmarConstant) := by
  intro ε hε
  have hmem : Set.Ioo (1 - ε) (1 + ε) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hA.eventually hmem, hB.eventually hmem, eventually_ge_atTop (1 : ℝ)]
    with x hxA hxB hx1
  have hx_pos : 0 < x := by linarith
  have hn1 : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx1
  have hn_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := Nat.cast_pos.2 hn1
  have hn_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hA_eq : Nat.distinctDivisorChainSum (⌊x⌋₊ : ℝ) = Nat.distinctDivisorChainSum x := by
    rw [Nat.distinctDivisorChainSum_natCast, Nat.distinctDivisorChainSum_def]
  have hB_eq : Nat.strictDivisorChainSum (⌊x⌋₊ : ℝ) = Nat.strictDivisorChainSum x := by
    rw [Nat.strictDivisorChainSum_natCast, Nat.strictDivisorChainSum_def]
  have hcx_pos : 0 < c * x ^ Real.kalmarConstant :=
    mul_pos hc (Real.rpow_pos_of_pos hx_pos _)
  have hc2x_pos : 0 < (c / 2) * x ^ Real.kalmarConstant :=
    mul_pos (half_pos hc) (Real.rpow_pos_of_pos hx_pos _)
  have hA_lo : (1 - ε) * (c * x ^ Real.kalmarConstant) ≤ Nat.distinctDivisorChainSum x :=
    ((lt_div_iff₀ hcx_pos).1 hxA.1).le
  have hA_hi : Nat.distinctDivisorChainSum x ≤ (1 + ε) * (c * x ^ Real.kalmarConstant) :=
    ((div_lt_iff₀ hcx_pos).1 hxA.2).le
  have hB_lo : (1 - ε) * ((c / 2) * x ^ Real.kalmarConstant) ≤ Nat.strictDivisorChainSum x :=
    ((lt_div_iff₀ hc2x_pos).1 hxB.1).le
  have hB_hi : Nat.strictDivisorChainSum x ≤ (1 + ε) * ((c / 2) * x ^ Real.kalmarConstant) :=
    ((div_lt_iff₀ hc2x_pos).1 hxB.2).le
  have hx_sub : c * x ^ (Real.kalmarConstant - 1) = c * x ^ Real.kalmarConstant / x := by
    rw [Real.rpow_sub hx_pos, Real.rpow_one]
    ring
  have hx_sub2 :
      (c / 2) * x ^ (Real.kalmarConstant - 1) = (c / 2) * x ^ Real.kalmarConstant / x := by
    rw [Real.rpow_sub hx_pos, Real.rpow_one]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (1 - ε) * (c * x ^ (Real.kalmarConstant - 1))
          = (1 - ε) * (c * x ^ Real.kalmarConstant) / x := by rw [hx_sub]; ring
      _ ≤ Nat.distinctDivisorChainSum x / x :=
          div_le_div_of_nonneg_right hA_lo hx_pos.le
      _ ≤ Nat.distinctDivisorChainSum x / (⌊x⌋₊ : ℝ) :=
          div_le_div_of_nonneg_left (Nat.distinctDivisorChainSum_nonneg x) hn_pos hn_le
      _ ≤ (runningMaxDistinct ⌊x⌋₊ : ℝ) := by
          rw [← hA_eq]
          exact A_div_le_runningMaxDistinct hn1
  · exact (runningMaxDistinct_le_A ⌊x⌋₊).trans (hA_eq ▸ hA_hi)
  · calc
      (1 - ε) * ((c / 2) * x ^ (Real.kalmarConstant - 1))
          = (1 - ε) * ((c / 2) * x ^ Real.kalmarConstant) / x := by rw [hx_sub2]; ring
      _ ≤ Nat.strictDivisorChainSum x / x :=
          div_le_div_of_nonneg_right hB_lo hx_pos.le
      _ ≤ Nat.strictDivisorChainSum x / (⌊x⌋₊ : ℝ) :=
          div_le_div_of_nonneg_left (Nat.strictDivisorChainSum_nonneg x) hn_pos hn_le
      _ ≤ (runningMaxStrict ⌊x⌋₊ : ℝ) := by
          rw [← hB_eq]
          exact B_div_le_runningMaxStrict hn1
  · exact (runningMaxStrict_le_B ⌊x⌋₊).trans (hB_eq ▸ hB_hi)

/-! ### 3. Theorem 7, Coppersmith–Lowenstein bounds for `b` and `a`, and recurrence errata -/

/-- **Theorem 7** (Chor–Lemke–Mador / Coppersmith–Lowenstein): for every `n : ℕ`,
`g(n) ≤ n ^ ρ`, where `ρ = Real.kalmarConstant`. -/
theorem theorem_7_g_le_rpow (n : ℕ) :
    (ArithmeticFunction.orderedFactorization n : ℝ) ≤ (n : ℝ) ^ Real.kalmarConstant :=
  ArithmeticFunction.orderedFactorization_le_rpow_kalmarConstant n

/-- Exact divisor recurrence for `b(n)` (`n ≥ 1`): `b(n) = ∑_{d ∣ n, d > 1} b(n / d - 1)`. -/
theorem b_recurrence {n : ℕ} (hn : 1 ≤ n) :
    Nat.strictDivisorChainCount n =
      ∑ d ∈ n.divisors.erase 1, Nat.strictDivisorChainCount (n / d - 1) :=
  Nat.strictDivisorChainCount_eq_sum_divisors hn

/-- Repaired exact divisor recurrence for `a(n)` (`n ≥ 1`):
`a(n) = ∑_{d ∣ n} b(n / d - 1)`. -/
theorem a_recurrence_strict {n : ℕ} (hn : 1 ≤ n) :
    Nat.distinctDivisorChainCount n =
      ∑ d ∈ n.divisors, Nat.strictDivisorChainCount (n / d - 1) :=
  Nat.distinctDivisorChainCount_eq_sum_divisors_strict hn

/-- Coppersmith–Lowenstein bound for `b(n)`: for every `n ≥ 1`, `b(n) ≤ n ^ ρ`. -/
theorem b_le_rpow {n : ℕ} (hn : 1 ≤ n) :
    (Nat.strictDivisorChainCount n : ℝ) ≤ (n : ℝ) ^ Real.kalmarConstant := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    have hn2 : 2 ≤ n := by omega
    rw [b_recurrence hn]
    push_cast
    have hd2 : ∀ d ∈ n.divisors.erase 1, 2 ≤ d := fun d hd ↦ by
      have h1 := (Finset.mem_erase.1 hd).1
      have hpos := Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1 (by omega)
      omega
    have hle_sum :
        ∑ d ∈ n.divisors.erase 1, (Nat.strictDivisorChainCount (n / d - 1) : ℝ) ≤
          (n : ℝ) ^ Real.kalmarConstant *
            ∑ d ∈ n.divisors.erase 1, (d : ℝ) ^ (-Real.kalmarConstant) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hddvd := (Nat.mem_divisors.1 (Finset.mem_erase.1 hd).2).1
      have hd_ge : 2 ≤ d := hd2 d hd
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
      have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hddvd) (by omega)
      have hq_lt : n / d < n := Nat.div_lt_self (by omega) hd_ge
      have hstep : (Nat.strictDivisorChainCount (n / d - 1) : ℝ) ≤
          ((n / d : ℕ) : ℝ) ^ Real.kalmarConstant := by
        rcases eq_or_ne (n / d) 1 with hq1 | hq1
        · rw [hq1]; simp
        · exact (ih (n / d - 1) (by omega) (by omega)).trans
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.sub_le _ _))
              (zero_le_one.trans Real.one_lt_kalmarConstant.le))
      refine hstep.trans_eq ?_
      rw [show (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) by
          exact_mod_cast (Nat.mul_div_cancel' hddvd).symm,
        Real.mul_rpow hd_pos.le (Nat.cast_nonneg _), Real.rpow_neg hd_pos.le]
      field_simp
    have htail : ∑ d ∈ n.divisors.erase 1, (d : ℝ) ^ (-Real.kalmarConstant) ≤ 1 := by
      rw [Finset.sum_nbij' (fun d ↦ d - 2) (fun k ↦ k + 2)
        (fun _ hd ↦ Finset.mem_image_of_mem _ hd)
        (fun k hk ↦ by
          rcases Finset.mem_image.1 hk with ⟨d, hd, rfl⟩
          have := hd2 d hd
          rwa [show d - 2 + 2 = d by omega])
        (fun d hd ↦ by have := hd2 d hd; omega)
        (fun _ _ ↦ by omega)
        (fun d hd ↦ by have := hd2 d hd; rw [show d - 2 + 2 = d by omega])
        (g := fun k ↦ ((k + 2 : ℕ) : ℝ) ^ (-Real.kalmarConstant))]
      exact (Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one.summable.sum_le_tsum _ fun _ _ ↦
        Real.rpow_nonneg (Nat.cast_nonneg _) _).trans_eq
        Real.hasSum_nat_rpow_neg_kalmarConstant_sub_one.tsum_eq
    exact (hle_sum.trans (mul_le_mul_of_nonneg_left htail
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_eq (mul_one _)

/-- Coppersmith–Lowenstein bound for `a(n)`: for every `n ≥ 1`, `a(n) ≤ 2 * n ^ ρ`. -/
theorem a_le_two_mul_rpow {n : ℕ} (hn : 1 ≤ n) :
    (Nat.distinctDivisorChainCount n : ℝ) ≤ 2 * (n : ℝ) ^ Real.kalmarConstant := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  have hn2 : 2 ≤ n := by omega
  rw [Nat.distinctDivisorChainCount_eq_add hn, Nat.cast_add]
  have h1 := b_le_rpow hn
  have h2 : (Nat.strictDivisorChainCount (n - 1) : ℝ) ≤ (n : ℝ) ^ Real.kalmarConstant :=
    (b_le_rpow (by omega : 1 ≤ n - 1)).trans
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 (Nat.sub_le n 1))
        (zero_le_one.trans Real.one_lt_kalmarConstant.le))
  linarith

/-- Base-case counterexample to the paper's stated base case `b(1) = 1`: in fact `b(1) = 0 ≠ 1`
(while the empty partition gives `b(0) = 1`). -/
theorem b_one_ne_one :
    Nat.strictDivisorChainCount 1 = 0 ∧ Nat.strictDivisorChainCount 1 ≠ 1 :=
  ⟨Nat.strictDivisorChainCount_one, by rw [Nat.strictDivisorChainCount_one]; decide⟩

/-- Counterexample at `n = 2` to the paper's self-recurrence `a(n) = ∑_{d ∣ n} a(n / d - 1)`:
`a(2) = 1 ≠ 2 = a(1) + a(0)`. -/
theorem a_self_recurrence_counterexample_two :
    Nat.distinctDivisorChainCount 2 ≠
      ∑ d ∈ (2 : ℕ).divisors, Nat.distinctDivisorChainCount (2 / d - 1) := by
  simp_rw [← aFast_eq]
  decide

/-- Counterexample at `n = 10` to the paper's self-recurrence `a(n) = ∑_{d ∣ n} a(n / d - 1)`:
`a(10) = 4 ≠ 8 = a(9) + a(4) + a(1) + a(0)`. -/
theorem a_self_recurrence_counterexample_ten :
    Nat.distinctDivisorChainCount 10 ≠
      ∑ d ∈ (10 : ℕ).divisors, Nat.distinctDivisorChainCount (10 / d - 1) := by
  simp_rw [← aFast_eq]
  decide

/-! ### 4. Minimal order `b(p) = 1`, Conjecture 8, and prime obstruction -/

/-- For every prime `p`, `b(p) = 1`. -/
theorem b_prime_eq_one {p : ℕ} (hp : p.Prime) : Nat.strictDivisorChainCount p = 1 :=
  Nat.strictDivisorChainCount_prime hp

/-- Asymptotic-equivalence formulation of Conjecture 8
(`PaperLib.Nat.DistinctDivisorChainOrderConjecture`): `b(n) ≍ n ^ (ρ - 1)` along composite `n ≥ 2`
and `a(n) ≍ n ^ (ρ - 1)` for all `n`. -/
theorem conjecture_8_isTheta_iff :
    PaperLib.Nat.DistinctDivisorChainOrderConjecture ↔
      ((fun n : ℕ ↦ (Nat.strictDivisorChainCount n : ℝ))
        =Θ[atTop ⊓ Filter.principal {n : ℕ | 2 ≤ n ∧ ¬ n.Prime}]
        fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1)) ∧
      ((fun n : ℕ ↦ (Nat.distinctDivisorChainCount n : ℝ)) =Θ[atTop]
        fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1)) := by
  rw [PaperLib.Nat.distinctDivisorChainOrderConjecture_def]

/-- Explicit two-sided constant characterization of Conjecture 8
(`PaperLib.Nat.DistinctDivisorChainOrderConjecture`). -/
theorem conjecture_8_iff :
    PaperLib.Nat.DistinctDivisorChainOrderConjecture ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ),
        (∀ n : ℕ, 2 ≤ n → ¬ n.Prime →
          c₁ * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (Nat.strictDivisorChainCount n : ℝ) ∧
          (Nat.strictDivisorChainCount n : ℝ) ≤ c₂ * (n : ℝ) ^ (Real.kalmarConstant - 1)) ∧
        (∀ n : ℕ, 1 ≤ n →
          c₁ * (n : ℝ) ^ (Real.kalmarConstant - 1) ≤ (Nat.distinctDivisorChainCount n : ℝ) ∧
          (Nat.distinctDivisorChainCount n : ℝ) ≤ c₂ * (n : ℝ) ^ (Real.kalmarConstant - 1)) :=
  PaperLib.Nat.distinctDivisorChainOrderConjecture_iff

/-- Prime obstruction to extending `b(n) ≍ n ^ (ρ - 1)` to all `n : ℕ`: since `b(p) = 1` on
infinitely many primes while `p ^ (ρ - 1) → ∞`, `b(n) ≍ n ^ (ρ - 1)` fails unconditionally
without restricting to composite `n`. -/
theorem conjecture_8_prime_obstruction :
    ¬ ((fun n : ℕ ↦ (Nat.strictDivisorChainCount n : ℝ)) =Θ[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (Real.kalmarConstant - 1)) :=
  PaperLib.Nat.not_strictDivisorChainCount_isTheta_all

end Papers.arxiv_2504_03446
