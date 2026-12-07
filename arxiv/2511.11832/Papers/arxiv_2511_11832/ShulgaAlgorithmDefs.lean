module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Gayfulin, Erez Nesharim, "Sums of
   Laurent series with bounded partial quotients", arXiv:2511.11832,
   https://arxiv.org/abs/2511.11832, DOI: https://doi.org/10.2140/cnt.2026.15.9. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11832.Defs

/-!
# Definitions and Stopping Characterizations for Shulga's Laurent-Series Algorithm

This module formalizes Definition `\ref{def:shulga_an}` of Gayfulin–Nesharim
(`arXiv:2511.11832v2`, Section 4), constructing for any formal Laurent series
$\alpha \in K((t^{-1}))$ the recursive partial-quotient sequences $\{b_n\}_{n \ge 1}$ and
$\{c_n\}_{n \ge 1}$, their defined-index predicates, even/odd termination predicates, the
decomposed series $\beta, \gamma \in K((t^{-1}))$, and the six stopping characterization lemmas.

## Main declarations

- `Papers.arxiv_2511_11832.shulgaLaurentStepSeq`,
  `Papers.arxiv_2511_11832.shulgaLaurentBSeq`,
  `Papers.arxiv_2511_11832.shulgaLaurentCSeq`
- `Papers.arxiv_2511_11832.IsShulgaBIndex`, `Papers.arxiv_2511_11832.IsShulgaCIndex`
- `Papers.arxiv_2511_11832.shulgaLaurentB`, `Papers.arxiv_2511_11832.shulgaLaurentC`
- `Papers.arxiv_2511_11832.IsShulgaStopEven`, `Papers.arxiv_2511_11832.IsShulgaStopOdd`
- `Papers.arxiv_2511_11832.shulgaLaurentBeta`, `Papers.arxiv_2511_11832.shulgaLaurentGamma`
- `Papers.arxiv_2511_11832.shulgaLaurentBeta_of_stopEven`,
  `Papers.arxiv_2511_11832.shulgaLaurentGamma_of_stopEven`,
  `Papers.arxiv_2511_11832.shulgaLaurentBeta_of_stopOdd`,
  `Papers.arxiv_2511_11832.shulgaLaurentGamma_of_stopOdd`,
  `Papers.arxiv_2511_11832.shulgaLaurentBeta_of_not_stop`,
  `Papers.arxiv_2511_11832.shulgaLaurentGamma_of_not_stop`

## Source correspondence

In `shulga_analogue.tex` (`arXiv:2511.11832v2`, Section 4):

* Definition `\ref{def:shulga_an}`: `shulgaLaurentStepSeq`, `shulgaLaurentBSeq`,
  `shulgaLaurentCSeq`, `IsShulgaBIndex`, `IsShulgaCIndex`, `shulgaLaurentB`, `shulgaLaurentC`,
  `IsShulgaStopEven`, `IsShulgaStopOdd`, `shulgaLaurentBeta`, `shulgaLaurentGamma`.

## Formalization Notes

None.
-/

@[expose] public section

open HahnSeries LaurentSeries
open scoped LaurentSeries Pointwise Polynomial

namespace Papers.arxiv_2511_11832

section ShulgaAlgorithmDefs

variable {K : Type*} [Field K]

/-- Raw recursive step producing the `(n + 1)`-st partial-quotient pair `(b, c)` of Shulga's
Laurent-series algorithm (`\ref{def:shulga_an}`), with `0` at index `0`. -/
noncomputable def shulgaLaurentStepSeq (α : LaurentSeries K) :
    ℕ → (ℕ → Polynomial K) × (ℕ → Polynomial K)
  | 0 => (0, 0)
  | n + 1 =>
    let prev := shulgaLaurentStepSeq α n
    let bNext := cfPartialQuot (α - cfConv prev.2 n) (n + 1)
    let bSeq := Function.update prev.1 (n + 1) bNext
    let cNext := cfPartialQuot (α - cfConv bSeq (n + 1)) (n + 1)
    let cSeq := Function.update prev.2 (n + 1) cNext
    (bSeq, cSeq)

/-- The raw partial-quotient sequence $b : \mathbb{N} \to K[t]$ with $b_0 = 0$ and
$b_n = a_n(\alpha - [0; c_1, \dots, c_{n-1}])$ for $n \ge 1$. -/
noncomputable def shulgaLaurentBSeq (α : LaurentSeries K) (n : ℕ) : Polynomial K :=
  (shulgaLaurentStepSeq α n).1 n

/-- The raw partial-quotient sequence $c : \mathbb{N} \to K[t]$ with $c_0 = 0$ and
$c_n = a_n(\alpha - [0; b_1, \dots, b_n])$ for $n \ge 1$. -/
noncomputable def shulgaLaurentCSeq (α : LaurentSeries K) (n : ℕ) : Polynomial K :=
  (shulgaLaurentStepSeq α n).2 n

/-- Initial value $b_0(\alpha) = 0$ of `shulgaLaurentBSeq`. -/
@[simp] theorem shulgaLaurentBSeq_zero (α : LaurentSeries K) :
    shulgaLaurentBSeq α 0 = 0 := rfl

/-- Initial value $c_0(\alpha) = 0$ of `shulgaLaurentCSeq`. -/
@[simp] theorem shulgaLaurentCSeq_zero (α : LaurentSeries K) :
    shulgaLaurentCSeq α 0 = 0 := rfl

private lemma shulgaLaurentStepSeq_prefix (α : LaurentSeries K) {m n k : ℕ}
    (hk : k ≤ m) (hmn : m ≤ n) :
    (shulgaLaurentStepSeq α n).1 k = (shulgaLaurentStepSeq α m).1 k ∧
      (shulgaLaurentStepSeq α n).2 k = (shulgaLaurentStepSeq α m).2 k := by
  induction n, hmn using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ r hmr ih =>
    have hne : k ≠ r + 1 := by omega
    refine ⟨?_, ?_⟩
    · change Function.update (shulgaLaurentStepSeq α r).1 (r + 1) _ k = _
      rw [Function.update_of_ne hne]
      exact ih.1
    · change Function.update (shulgaLaurentStepSeq α r).2 (r + 1) _ k = _
      rw [Function.update_of_ne hne]
      exact ih.2

private lemma shulgaLaurentStepSeq_eq_BSeq (α : LaurentSeries K) {n k : ℕ} (hk : k ≤ n) :
    (shulgaLaurentStepSeq α n).1 k = shulgaLaurentBSeq α k :=
  (shulgaLaurentStepSeq_prefix α le_rfl hk).1

private lemma shulgaLaurentStepSeq_eq_CSeq (α : LaurentSeries K) {n k : ℕ} (hk : k ≤ n) :
    (shulgaLaurentStepSeq α n).2 k = shulgaLaurentCSeq α k :=
  (shulgaLaurentStepSeq_prefix α le_rfl hk).2

private lemma cfMat_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfMat a₁ k = cfMat a₂ k := by
  induction k with
  | zero => simp [heq 0 le_rfl]
  | succ r ihr =>
    rw [cfMat_succ, cfMat_succ, ihr (fun i hi ↦ heq i (by omega)), heq (r + 1) le_rfl]

private lemma cfConv_congr_shulga {a₁ a₂ : ℕ → Polynomial K} {k : ℕ}
    (heq : ∀ i ≤ k, a₁ i = a₂ i) : cfConv a₁ k = cfConv a₂ k := by
  simp only [cfConv_def, cfNum_def, cfDen_def, cfMat_congr_shulga heq]

/-- Recursive step relation $b_{n+1}(\alpha) = a_{n+1}(\alpha - [0; c_1, \dots, c_n])$. -/
theorem shulgaLaurentBSeq_succ (α : LaurentSeries K) (n : ℕ) :
    shulgaLaurentBSeq α (n + 1) =
      cfPartialQuot (α - cfConv (shulgaLaurentCSeq α) n) (n + 1) := by
  have hconv : cfConv (shulgaLaurentStepSeq α n).2 n = cfConv (shulgaLaurentCSeq α) n :=
    cfConv_congr_shulga fun i hi ↦ shulgaLaurentStepSeq_eq_CSeq α hi
  change Function.update (shulgaLaurentStepSeq α n).1 (n + 1)
    (cfPartialQuot (α - cfConv (shulgaLaurentStepSeq α n).2 n) (n + 1)) (n + 1) = _
  rw [Function.update_self, hconv]

/-- Recursive step relation $c_{n+1}(\alpha) = a_{n+1}(\alpha - [0; b_1, \dots, b_{n+1}])$. -/
theorem shulgaLaurentCSeq_succ (α : LaurentSeries K) (n : ℕ) :
    shulgaLaurentCSeq α (n + 1) =
      cfPartialQuot (α - cfConv (shulgaLaurentBSeq α) (n + 1)) (n + 1) := by
  have hprefix : ∀ i ≤ n + 1,
      Function.update (shulgaLaurentStepSeq α n).1 (n + 1)
        (cfPartialQuot (α - cfConv (shulgaLaurentStepSeq α n).2 n) (n + 1)) i =
      shulgaLaurentBSeq α i := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [Function.update_self, shulgaLaurentBSeq_succ]
      have hconv : cfConv (shulgaLaurentStepSeq α n).2 n = cfConv (shulgaLaurentCSeq α) n :=
        cfConv_congr_shulga fun j hj ↦ shulgaLaurentStepSeq_eq_CSeq α hj
      rw [hconv]
    · rw [Function.update_of_ne (by omega)]
      exact shulgaLaurentStepSeq_eq_BSeq α (by omega)
  have hconv :
      cfConv (Function.update (shulgaLaurentStepSeq α n).1 (n + 1)
        (cfPartialQuot (α - cfConv (shulgaLaurentStepSeq α n).2 n) (n + 1))) (n + 1) =
      cfConv (shulgaLaurentBSeq α) (n + 1) :=
    cfConv_congr_shulga hprefix
  change Function.update (shulgaLaurentStepSeq α n).2 (n + 1) _ (n + 1) = _
  rw [Function.update_self, hconv]

mutual
  /-- Predicate stating that `b_n` is defined in Definition `\ref{def:shulga_an}`: `b_0 = 0` is
  always defined, and `b_{n+1}` is defined iff `c_n` is defined and
  $\alpha \ne [0; b_1, \dots, b_n] + [0; c_1, \dots, c_n]$. -/
  def IsShulgaBIndex (α : LaurentSeries K) : ℕ → Prop
    | 0 => True
    | n + 1 =>
      IsShulgaCIndex α n ∧
        α ≠ cfConv (shulgaLaurentBSeq α) n + cfConv (shulgaLaurentCSeq α) n

  /-- Predicate stating that `c_n` is defined in Definition `\ref{def:shulga_an}`: `c_0 = 0` is
  always defined, and `c_{n+1}` is defined iff `b_{n+1}` is defined and
  $\alpha \ne [0; b_1, \dots, b_{n+1}] + [0; c_1, \dots, c_n]$. -/
  def IsShulgaCIndex (α : LaurentSeries K) : ℕ → Prop
    | 0 => True
    | n + 1 =>
      IsShulgaBIndex α (n + 1) ∧
        α ≠ cfConv (shulgaLaurentBSeq α) (n + 1) + cfConv (shulgaLaurentCSeq α) n
end

/-- Base case: index `0` is always a valid $b$-index. -/
@[simp] theorem isShulgaBIndex_zero (α : LaurentSeries K) : IsShulgaBIndex α 0 := by
  simp [IsShulgaBIndex]

/-- Base case: index `0` is always a valid $c$-index. -/
@[simp] theorem isShulgaCIndex_zero (α : LaurentSeries K) : IsShulgaCIndex α 0 := by
  simp [IsShulgaCIndex]

/-- Unfolding characterization of `IsShulgaBIndex α (n + 1)`. -/
theorem isShulgaBIndex_succ_iff (α : LaurentSeries K) (n : ℕ) :
    IsShulgaBIndex α (n + 1) ↔
      IsShulgaCIndex α n ∧
        α ≠ cfConv (shulgaLaurentBSeq α) n + cfConv (shulgaLaurentCSeq α) n := by
  simp [IsShulgaBIndex]

/-- Unfolding characterization of `IsShulgaCIndex α (n + 1)`. -/
theorem isShulgaCIndex_succ_iff (α : LaurentSeries K) (n : ℕ) :
    IsShulgaCIndex α (n + 1) ↔
      IsShulgaBIndex α (n + 1) ∧
        α ≠ cfConv (shulgaLaurentBSeq α) (n + 1) + cfConv (shulgaLaurentCSeq α) n := by
  simp [IsShulgaCIndex]

/-- If `b_{n+1}` is defined, then `c_n` is defined. -/
theorem IsShulgaBIndex.toC {α : LaurentSeries K} {n : ℕ} (h : IsShulgaBIndex α (n + 1)) :
    IsShulgaCIndex α n :=
  ((isShulgaBIndex_succ_iff α n).mp h).1

/-- If `b_{n+1}` is defined, then $\alpha \ne [0; b_1, \dots, b_n] + [0; c_1, \dots, c_n]$. -/
theorem IsShulgaBIndex.ne_sum {α : LaurentSeries K} {n : ℕ} (h : IsShulgaBIndex α (n + 1)) :
    α ≠ cfConv (shulgaLaurentBSeq α) n + cfConv (shulgaLaurentCSeq α) n :=
  ((isShulgaBIndex_succ_iff α n).mp h).2

/-- Constructor for `IsShulgaBIndex α (n + 1)`. -/
theorem IsShulgaBIndex.of_succ {α : LaurentSeries K} {n : ℕ} (hc : IsShulgaCIndex α n)
    (hne : α ≠ cfConv (shulgaLaurentBSeq α) n + cfConv (shulgaLaurentCSeq α) n) :
    IsShulgaBIndex α (n + 1) :=
  (isShulgaBIndex_succ_iff α n).mpr ⟨hc, hne⟩

/-- If `c_{n+1}` is defined, then `b_{n+1}` is defined. -/
theorem IsShulgaCIndex.toB_succ {α : LaurentSeries K} {n : ℕ} (h : IsShulgaCIndex α (n + 1)) :
    IsShulgaBIndex α (n + 1) :=
  ((isShulgaCIndex_succ_iff α n).mp h).1

/-- If `c_{n+1}` is defined, then
$\alpha \ne [0; b_1, \dots, b_{n+1}] + [0; c_1, \dots, c_n]$. -/
theorem IsShulgaCIndex.ne_sum {α : LaurentSeries K} {n : ℕ} (h : IsShulgaCIndex α (n + 1)) :
    α ≠ cfConv (shulgaLaurentBSeq α) (n + 1) + cfConv (shulgaLaurentCSeq α) n :=
  ((isShulgaCIndex_succ_iff α n).mp h).2

/-- Constructor for `IsShulgaCIndex α (n + 1)`. -/
theorem IsShulgaCIndex.of_succ {α : LaurentSeries K} {n : ℕ} (hb : IsShulgaBIndex α (n + 1))
    (hne : α ≠ cfConv (shulgaLaurentBSeq α) (n + 1) + cfConv (shulgaLaurentCSeq α) n) :
    IsShulgaCIndex α (n + 1) :=
  (isShulgaCIndex_succ_iff α n).mpr ⟨hb, hne⟩

/-- If `c_n` is defined, then `b_n` is defined. -/
theorem IsShulgaCIndex.toB {α : LaurentSeries K} {n : ℕ} (h : IsShulgaCIndex α n) :
    IsShulgaBIndex α n := by
  cases n with
  | zero => exact isShulgaBIndex_zero α
  | succ m => exact h.toB_succ

/-- Downward closure of `IsShulgaBIndex`. -/
theorem IsShulgaBIndex.anti {α : LaurentSeries K} {m n : ℕ} (hmn : m ≤ n)
    (hn : IsShulgaBIndex α n) : IsShulgaBIndex α m := by
  induction n, hmn using Nat.le_induction with
  | base => exact hn
  | succ r _ ih => exact ih hn.toC.toB

/-- Downward closure of `IsShulgaCIndex`. -/
theorem IsShulgaCIndex.anti {α : LaurentSeries K} {m n : ℕ} (hmn : m ≤ n)
    (hn : IsShulgaCIndex α n) : IsShulgaCIndex α m := by
  induction n, hmn using Nat.le_induction with
  | base => exact hn
  | succ r _ ih => exact ih hn.toB_succ.toC

/-- The partial quotient $b_n$ as `Option (Polynomial K)` (`some` iff `IsShulgaBIndex α n`). -/
noncomputable def shulgaLaurentB (α : LaurentSeries K) (n : ℕ) : Option (Polynomial K) := by
  classical exact if IsShulgaBIndex α n then some (shulgaLaurentBSeq α n) else none

/-- The partial quotient $c_n$ as `Option (Polynomial K)` (`some` iff `IsShulgaCIndex α n`). -/
noncomputable def shulgaLaurentC (α : LaurentSeries K) (n : ℕ) : Option (Polynomial K) := by
  classical exact if IsShulgaCIndex α n then some (shulgaLaurentCSeq α n) else none

/-- Predicate asserting that Shulga's Laurent-series algorithm (`\ref{def:shulga_an}`) terminates at
step `n` with $\alpha = [0; b_1, \dots, b_n] + [0; c_1, \dots, c_n]$. -/
def IsShulgaStopEven (α : LaurentSeries K) (n : ℕ) : Prop :=
  IsShulgaCIndex α n ∧ α = cfConv (shulgaLaurentBSeq α) n + cfConv (shulgaLaurentCSeq α) n

/-- Predicate asserting that Shulga's Laurent-series algorithm (`\ref{def:shulga_an}`) terminates
mid-step at `n` with $\alpha = [0; b_1, \dots, b_{n+1}] + [0; c_1, \dots, c_n]$. -/
def IsShulgaStopOdd (α : LaurentSeries K) (n : ℕ) : Prop :=
  IsShulgaBIndex α (n + 1) ∧
    α = cfConv (shulgaLaurentBSeq α) (n + 1) + cfConv (shulgaLaurentCSeq α) n

/-- The decomposed Laurent series $\beta$ produced by Definition `\ref{def:shulga_an}`. -/
noncomputable def shulgaLaurentBeta (α : LaurentSeries K) : LaurentSeries K := by
  classical
  exact
    if hEven : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hEven)
    else if hOdd : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hOdd + 1)
    else
      cfLimit (shulgaLaurentBSeq α)

/-- The decomposed Laurent series $\gamma$ produced by Definition `\ref{def:shulga_an}`. -/
noncomputable def shulgaLaurentGamma (α : LaurentSeries K) : LaurentSeries K := by
  classical
  exact
    if hEven : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hEven)
    else if hOdd : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hOdd)
    else
      cfLimit (shulgaLaurentCSeq α)

private lemma not_isShulgaBIndex_succ_of_stopEven {α : LaurentSeries K} {m n : ℕ}
    (hStop : IsShulgaStopEven α m) (hmn : m < n) : ¬IsShulgaBIndex α n := by
  intro hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show m + 1 ≤ n by omega)
  have hr1 : IsShulgaBIndex α (m + 1) := hn.anti (by omega)
  exact hr1.ne_sum hStop.2

private lemma not_isShulgaCIndex_succ_of_stopOdd {α : LaurentSeries K} {m n : ℕ}
    (hStop : IsShulgaStopOdd α m) (hmn : m < n) : ¬IsShulgaCIndex α n := by
  intro hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show m + 1 ≤ n by omega)
  have hr1 : IsShulgaCIndex α (m + 1) := hn.anti (by omega)
  exact hr1.ne_sum hStop.2

private lemma not_both_stopEven_stopOdd {α : LaurentSeries K}
    (hEven : ∃ n : ℕ, IsShulgaStopEven α n) (hOdd : ∃ n : ℕ, IsShulgaStopOdd α n) : False := by
  obtain ⟨m, hm⟩ := hEven
  obtain ⟨n, hn⟩ := hOdd
  rcases le_or_gt m n with hle | hgt
  · exact not_isShulgaBIndex_succ_of_stopEven hm (by omega) hn.1
  · exact not_isShulgaCIndex_succ_of_stopOdd hn (by omega) hm.1

private lemma stopEven_unique {α : LaurentSeries K} {m n : ℕ}
    (hm : IsShulgaStopEven α m) (hn : IsShulgaStopEven α n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact False.elim (not_isShulgaBIndex_succ_of_stopEven hm hlt hn.1.toB)
  · rfl
  · exact False.elim (not_isShulgaBIndex_succ_of_stopEven hn hgt hm.1.toB)

private lemma stopOdd_unique {α : LaurentSeries K} {m n : ℕ}
    (hm : IsShulgaStopOdd α m) (hn : IsShulgaStopOdd α n) : m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact False.elim (not_isShulgaCIndex_succ_of_stopOdd hm hlt hn.1.toC)
  · rfl
  · exact False.elim (not_isShulgaCIndex_succ_of_stopOdd hn hgt hm.1.toC)

/-- Characterization of `shulgaLaurentBeta` upon even-step termination. -/
theorem shulgaLaurentBeta_of_stopEven {α : LaurentSeries K} {N : ℕ}
    (hN : IsShulgaStopEven α N) :
    shulgaLaurentBeta α = cfConv (shulgaLaurentBSeq α) N := by
  classical
  change (if hEven : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hEven)
    else if hOdd : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hOdd + 1)
    else
      cfLimit (shulgaLaurentBSeq α)) = _
  rw [dite_eq_left ⟨N, hN⟩]
  exact congrArg _ (stopEven_unique (Nat.find_spec ⟨N, hN⟩) hN)

/-- Characterization of `shulgaLaurentGamma` upon even-step termination. -/
theorem shulgaLaurentGamma_of_stopEven {α : LaurentSeries K} {N : ℕ}
    (hN : IsShulgaStopEven α N) :
    shulgaLaurentGamma α = cfConv (shulgaLaurentCSeq α) N := by
  classical
  change (if hEven : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hEven)
    else if hOdd : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hOdd)
    else
      cfLimit (shulgaLaurentCSeq α)) = _
  rw [dite_eq_left ⟨N, hN⟩]
  exact congrArg _ (stopEven_unique (Nat.find_spec ⟨N, hN⟩) hN)

/-- Characterization of `shulgaLaurentBeta` upon odd-step termination. -/
theorem shulgaLaurentBeta_of_stopOdd {α : LaurentSeries K} {N : ℕ}
    (hN : IsShulgaStopOdd α N) :
    shulgaLaurentBeta α = cfConv (shulgaLaurentBSeq α) (N + 1) := by
  classical
  have hnoEven : ¬∃ n : ℕ, IsShulgaStopEven α n := fun hEven ↦
    not_both_stopEven_stopOdd hEven ⟨N, hN⟩
  change (if hEven : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hEven)
    else if hOdd : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hOdd + 1)
    else
      cfLimit (shulgaLaurentBSeq α)) = _
  rw [dite_eq_right hnoEven, dite_eq_left ⟨N, hN⟩]
  exact congrArg (fun k ↦ cfConv (shulgaLaurentBSeq α) (k + 1))
    (stopOdd_unique (Nat.find_spec ⟨N, hN⟩) hN)

/-- Characterization of `shulgaLaurentGamma` upon odd-step termination. -/
theorem shulgaLaurentGamma_of_stopOdd {α : LaurentSeries K} {N : ℕ}
    (hN : IsShulgaStopOdd α N) :
    shulgaLaurentGamma α = cfConv (shulgaLaurentCSeq α) N := by
  classical
  have hnoEven : ¬∃ n : ℕ, IsShulgaStopEven α n := fun hEven ↦
    not_both_stopEven_stopOdd hEven ⟨N, hN⟩
  change (if hEven : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hEven)
    else if hOdd : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hOdd)
    else
      cfLimit (shulgaLaurentCSeq α)) = _
  rw [dite_eq_right hnoEven, dite_eq_left ⟨N, hN⟩]
  exact congrArg _ (stopOdd_unique (Nat.find_spec ⟨N, hN⟩) hN)

/-- Characterization of `shulgaLaurentBeta` when the algorithm runs infinitely. -/
theorem shulgaLaurentBeta_of_not_stop {α : LaurentSeries K}
    (hEven : ¬∃ n : ℕ, IsShulgaStopEven α n) (hOdd : ¬∃ n : ℕ, IsShulgaStopOdd α n) :
    shulgaLaurentBeta α = cfLimit (shulgaLaurentBSeq α) := by
  classical
  change (if hE : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hE)
    else if hO : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentBSeq α) (Nat.find hO + 1)
    else
      cfLimit (shulgaLaurentBSeq α)) = _
  rw [dite_eq_right hEven, dite_eq_right hOdd]

/-- Characterization of `shulgaLaurentGamma` when the algorithm runs infinitely. -/
theorem shulgaLaurentGamma_of_not_stop {α : LaurentSeries K}
    (hEven : ¬∃ n : ℕ, IsShulgaStopEven α n) (hOdd : ¬∃ n : ℕ, IsShulgaStopOdd α n) :
    shulgaLaurentGamma α = cfLimit (shulgaLaurentCSeq α) := by
  classical
  change (if hE : ∃ n : ℕ, IsShulgaStopEven α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hE)
    else if hO : ∃ n : ℕ, IsShulgaStopOdd α n then
      cfConv (shulgaLaurentCSeq α) (Nat.find hO)
    else
      cfLimit (shulgaLaurentCSeq α)) = _
  rw [dite_eq_right hEven, dite_eq_right hOdd]

end ShulgaAlgorithmDefs

end Papers.arxiv_2511_11832
