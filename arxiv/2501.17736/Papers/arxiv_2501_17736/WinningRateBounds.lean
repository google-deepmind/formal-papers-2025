module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schleppy, Emina Soljanin, "Winning
   Rates of $(n,k)$ Quantum Coset Monogamy Games", arXiv:2501.17736 (v2),
   https://arxiv.org/abs/2501.17736v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17736.SubspacePermutations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Winning-Probability Sums and Exponential Winning-Rate Bounds

This module formalizes the combinatorial and asymptotic winning-probability bounds of Sections 4
and 5 of Schleppy and Soljanin (`arXiv:2501.17736v2`):

1. **Winning-probability upper-bound sum $g(n, k)$ and unentangled value $g_u(n, k)$**:
   `cosetWinBoundSum n k` ($g(n, k) = \binom{n}{k}_2^{-1} \sum_{m=0}^k 2^{m^2}
   \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m/2}$), `unentangledWinProbVal n k`
   ($\binom{n}{k}_2^{-1} \sum_{m=0}^k 2^{m^2} \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m}$), their
   rewritings in terms of `subspaceIntersectionCount`
   (`cosetWinBoundSum_eq_sum_subspaceIntersectionCount`,
   `unentangledWinProbVal_eq_sum_subspaceIntersectionCount`), positivity, unit bounds, and the
   duality symmetry $g(n, n - k) = g(n, k)$ (`cosetWinBoundSum_symm`,
   `unentangledWinProbVal_symm`).
2. **Geometric-series exponential decay bounds**:
   the consecutive-term ratio bound $9 f(n, k, k - m) \le 2 f(n, k, k - m - 1)$ for
   $0 \le m \le k - 2$ (`nine_mul_winTerm_le_two_mul_winTerm_succ`), yielding explicit exponential
   upper bounds $g(n, k) \le C \cdot 2^{-\min(k, n-k)/2}$ (`cosetWinBoundSum_le_const_mul`) and
   $g_u(n, k) \le \frac{23}{5} \cdot 2^{-\min(k, n-k)}$ (`unentangledWinProbVal_le_const_mul`).
3. **Asymptotic winning-rate bound (`thm:mainTheorem`)**:
   `winningRate_le`, showing that for any family of optimal winning probabilities $p_{k, n}$ with
   $0 < p_{k, n} \le g(n, k)$ for $0 \le k \le n$, the asymptotic winning rate satisfies
   $$\omega(R) = \limsup_{n \to \infty}
     \exp\!\left(\frac{1}{n} \log p_{\lfloor nR \rfloor, n}\right)
     \le 2^{-\frac{1}{2} \min(R, 1 - R)}$$
   for every $R \in [0, 1]$.

## Main declarations

- `Papers.arxiv_2501_17736.cosetWinBoundSum`, `Papers.arxiv_2501_17736.cosetWinBoundSum_def`:
  winning-probability upper-bound sum $g(n, k)$.
- `Papers.arxiv_2501_17736.unentangledWinProbVal`,
  `Papers.arxiv_2501_17736.unentangledWinProbVal_def`: exact optimal unentangled winning
  probability expression.
- `Papers.arxiv_2501_17736.winningRate`, `Papers.arxiv_2501_17736.winningRate_def`:
  asymptotic winning rate $\omega(R)$.
- `Papers.arxiv_2501_17736.cosetWinBoundSum_symm`,
  `Papers.arxiv_2501_17736.unentangledWinProbVal_symm`: $k \leftrightarrow n - k$ symmetry.
- `Papers.arxiv_2501_17736.cosetWinRateConst`,
  `Papers.arxiv_2501_17736.cosetWinBoundSum_le_const_mul`,
  `Papers.arxiv_2501_17736.unentangledWinProbVal_le_const_mul`: $O(2^{-\min(k, n-k)/2})$ and
  $O(2^{-\min(k, n-k)})$ bounds with explicit constants.
- `Papers.arxiv_2501_17736.winningRate_le`: asymptotic winning-rate inequality
  $\omega(R) \le 2^{-\frac{1}{2} R^*}$.

## Source correspondence

- `Allerton2025.tex`:
  - Section 3: `winningRate`
  - Section 4 and `\label{thm:mainTheorem}`:
    `cosetWinBoundSum`, `cosetWinBoundSum_symm`, `cosetWinBoundSum_le_const_mul`, `winningRate_le`
  - Section 5 and `\label{thm:unentangled}`:
    `unentangledWinProbVal`, `unentangledWinProbVal_le_const_mul`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_17736

section WinningSumsAndSymmetry

/-- The reflected intersection weight
$f(n, k, k - m) = 2^{m^2} \binom{n - k}{m}_2 \binom{k}{m}_2$. -/
def winTerm (n k m : ℕ) : ℕ :=
  2 ^ (m ^ 2) * qBinom 2 (n - k) m * qBinom 2 k m

theorem winTerm_def (n k m : ℕ) :
    winTerm n k m = 2 ^ (m ^ 2) * qBinom 2 (n - k) m * qBinom 2 k m :=
  rfl

@[simp]
theorem winTerm_zero (n k : ℕ) : winTerm n k 0 = 1 := by
  simp [winTerm]

theorem winTerm_eq_subspaceIntersectionCount {n k m : ℕ} (hmk : m ≤ k) :
    winTerm n k m = subspaceIntersectionCount n k (k - m) := by
  rw [winTerm_def, subspaceIntersectionCount_def, Nat.sub_sub_self hmk, qBinom_symm 2 hmk]

theorem sum_winTerm {n k : ℕ} (hkn : k ≤ n) :
    ∑ m ∈ Finset.range (k + 1), winTerm n k m = qBinom 2 n k := by
  have h1 :
      (∑ m ∈ Finset.range (k + 1), winTerm n k m) =
        ∑ m ∈ Finset.range (k + 1), subspaceIntersectionCount n k (k - m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact winTerm_eq_subspaceIntersectionCount (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have h2 := Finset.sum_range_reflect (subspaceIntersectionCount n k) (k + 1)
  simp_rw [Nat.add_sub_cancel] at h2
  rw [h1, h2]
  exact sum_subspaceIntersectionCount hkn

/-- The combinatorial winning-probability upper-bound sum
$g(n, k) = \binom{n}{k}_2^{-1} \sum_{m=0}^k 2^{m^2} \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m/2}$. -/
noncomputable def cosetWinBoundSum (n k : ℕ) : ℝ :=
  ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
    ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ m

theorem cosetWinBoundSum_def (n k : ℕ) :
    cosetWinBoundSum n k =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ m :=
  rfl

/-- The exact optimal unentangled winning probability expression
$\binom{n}{k}_2^{-1} \sum_{m=0}^k 2^{m^2} \binom{n-k}{m}_2 \binom{k}{m}_2 2^{-m}$. -/
noncomputable def unentangledWinProbVal (n k : ℕ) : ℝ :=
  ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
    ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * ((2 : ℝ)⁻¹) ^ m

theorem unentangledWinProbVal_def (n k : ℕ) :
    unentangledWinProbVal n k =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * ((2 : ℝ)⁻¹) ^ m :=
  rfl

/-- The asymptotic winning rate
$\omega(R) = \limsup_{n \to \infty} \exp\!\left(\frac{1}{n} \log p_{\lfloor nR \rfloor, n}\right)$
for a family of optimal winning probabilities $p_{k, n}$. -/
noncomputable def winningRate (optProb : ℕ → ℕ → ℝ) (R : ℝ) : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.exp ((n : ℝ)⁻¹ * Real.log (optProb (Nat.floor ((n : ℝ) * R)) n)))
    Filter.atTop

theorem winningRate_def (optProb : ℕ → ℕ → ℝ) (R : ℝ) :
    winningRate optProb R =
      Filter.limsup
        (fun n : ℕ ↦ Real.exp ((n : ℝ)⁻¹ * Real.log (optProb (Nat.floor ((n : ℝ) * R)) n)))
        Filter.atTop :=
  rfl

theorem cosetWinBoundSum_eq_sum_subspaceIntersectionCount {n k : ℕ} :
    cosetWinBoundSum n k =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (k + 1),
          (subspaceIntersectionCount n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ (k - m) := by
  rw [cosetWinBoundSum_def]
  congr 1
  have h1 :
      (∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ m) =
        ∑ m ∈ Finset.range (k + 1),
          (subspaceIntersectionCount n k (k - m) : ℝ) * (Real.sqrt 2)⁻¹ ^ m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [winTerm_eq_subspaceIntersectionCount (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [h1]
  have h2 := Finset.sum_range_reflect
    (fun m ↦ (subspaceIntersectionCount n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ (k - m)) (k + 1)
  simp_rw [Nat.add_sub_cancel] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.sub_sub_self hmk]

theorem unentangledWinProbVal_eq_sum_subspaceIntersectionCount {n k : ℕ} :
    unentangledWinProbVal n k =
      ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (k + 1),
          (subspaceIntersectionCount n k m : ℝ) * ((2 : ℝ)⁻¹) ^ (k - m) := by
  rw [unentangledWinProbVal_def]
  congr 1
  have h1 :
      (∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * ((2 : ℝ)⁻¹) ^ m) =
        ∑ m ∈ Finset.range (k + 1),
          (subspaceIntersectionCount n k (k - m) : ℝ) * ((2 : ℝ)⁻¹) ^ m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [winTerm_eq_subspaceIntersectionCount (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
  rw [h1]
  have h2 := Finset.sum_range_reflect
    (fun m ↦ (subspaceIntersectionCount n k m : ℝ) * ((2 : ℝ)⁻¹) ^ (k - m)) (k + 1)
  simp_rw [Nat.add_sub_cancel] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.sub_sub_self hmk]

private lemma sum_weighted_winTerm_eq_range_add_one {n k : ℕ} (hkn : k ≤ n) (r : ℝ) :
    ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * r ^ m =
      ∑ m ∈ Finset.range (n + 1), (winTerm n k m : ℝ) * r ^ m := by
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hkn 1)) fun m _ hnot ↦ ?_
  have hk_lt : k < m := Nat.not_lt.mp (Finset.mem_range.not.mp hnot)
  rw [winTerm_def, qBinom_eq_zero_of_lt 2 hk_lt, mul_zero, Nat.cast_zero, zero_mul]

private lemma winTerm_sub_left {n k m : ℕ} (hkn : k ≤ n) :
    winTerm n (n - k) m = winTerm n k m := by
  simp only [winTerm, Nat.sub_sub_self hkn]
  ring

/-- Symmetry of the winning-probability upper-bound sum under $k \mapsto n - k$. -/
theorem cosetWinBoundSum_symm {n k : ℕ} (hkn : k ≤ n) :
    cosetWinBoundSum n (n - k) = cosetWinBoundSum n k := by
  rw [cosetWinBoundSum_def, cosetWinBoundSum_def, qBinom_symm 2 hkn,
    sum_weighted_winTerm_eq_range_add_one (Nat.sub_le n k),
    sum_weighted_winTerm_eq_range_add_one hkn]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [winTerm_sub_left hkn]

/-- Symmetry of the optimal unentangled winning probability under $k \mapsto n - k$. -/
theorem unentangledWinProbVal_symm {n k : ℕ} (hkn : k ≤ n) :
    unentangledWinProbVal n (n - k) = unentangledWinProbVal n k := by
  rw [unentangledWinProbVal_def, unentangledWinProbVal_def, qBinom_symm 2 hkn,
    sum_weighted_winTerm_eq_range_add_one (Nat.sub_le n k),
    sum_weighted_winTerm_eq_range_add_one hkn]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [winTerm_sub_left hkn]

theorem cosetWinBoundSum_pos {n k : ℕ} (hkn : k ≤ n) : 0 < cosetWinBoundSum n k := by
  rw [cosetWinBoundSum_def]
  have hq : (0 : ℝ) < (qBinom 2 n k : ℕ) := (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
  have h0 : (0 : ℝ) < (winTerm n k 0 : ℝ) * (Real.sqrt 2)⁻¹ ^ 0 := by simp
  have hsum_pos :
      0 < ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ m :=
    Finset.sum_pos' (fun m _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), h0⟩
  exact mul_pos (inv_pos.mpr hq) hsum_pos

theorem cosetWinBoundSum_le_one {n k : ℕ} (hkn : k ≤ n) : cosetWinBoundSum n k ≤ 1 := by
  rw [cosetWinBoundSum_def]
  have hq : (0 : ℝ) < (qBinom 2 n k : ℕ) := (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinv_le : (Real.sqrt 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt1
  have hsum_le :
      (∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ m) ≤
        ((qBinom 2 n k : ℕ) : ℝ) := by
    calc
      ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ m
          ≤ ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * 1 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_one₀ (by positivity) hinv_le) (Nat.cast_nonneg (α := ℝ) _)
      _ = ((qBinom 2 n k : ℕ) : ℝ) := by
            simp_rw [mul_one, ← Nat.cast_sum, sum_winTerm hkn]
  calc
    ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * (Real.sqrt 2)⁻¹ ^ m
        ≤ ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((qBinom 2 n k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := inv_mul_cancel₀ hq.ne'

theorem unentangledWinProbVal_pos {n k : ℕ} (hkn : k ≤ n) : 0 < unentangledWinProbVal n k := by
  rw [unentangledWinProbVal_def]
  have hq : (0 : ℝ) < (qBinom 2 n k : ℕ) := (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
  have h0 : (0 : ℝ) < (winTerm n k 0 : ℝ) * ((2 : ℝ)⁻¹) ^ 0 := by simp
  have hsum_pos :
      0 < ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * ((2 : ℝ)⁻¹) ^ m :=
    Finset.sum_pos' (fun m _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k), h0⟩
  exact mul_pos (inv_pos.mpr hq) hsum_pos

theorem unentangledWinProbVal_le_one {n k : ℕ} (hkn : k ≤ n) :
    unentangledWinProbVal n k ≤ 1 := by
  rw [unentangledWinProbVal_def]
  have hq : (0 : ℝ) < (qBinom 2 n k : ℕ) := (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
  have hsum_le :
      (∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * ((2 : ℝ)⁻¹) ^ m) ≤
        ((qBinom 2 n k : ℕ) : ℝ) := by
    calc
      ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * ((2 : ℝ)⁻¹) ^ m
          ≤ ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * 1 := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (pow_le_one₀ (by positivity) (by norm_num)) (Nat.cast_nonneg (α := ℝ) _)
      _ = ((qBinom 2 n k : ℕ) : ℝ) := by
            simp_rw [mul_one, ← Nat.cast_sum, sum_winTerm hkn]
  calc
    ((qBinom 2 n k : ℕ) : ℝ)⁻¹ *
        ∑ m ∈ Finset.range (k + 1), (winTerm n k m : ℝ) * ((2 : ℝ)⁻¹) ^ m
        ≤ ((qBinom 2 n k : ℕ) : ℝ)⁻¹ * ((qBinom 2 n k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = 1 := inv_mul_cancel₀ hq.ne'

end WinningSumsAndSymmetry

section GeometricDecayBounds

/-- Consecutive-term ratio bound for $0 \le m \le k - 2$ and $k \le n - k$:
$9 f(n, k, k - m) \le 2 f(n, k, k - m - 1)$. -/
theorem nine_mul_winTerm_le_two_mul_winTerm_succ {n k m : ℕ}
    (hkn2 : k ≤ n - k) (hmk : m + 2 ≤ k) :
    9 * winTerm n k m ≤ 2 * winTerm n k (m + 1) := by
  have hstep_nk := qBinom_mul_pow_sub_one 2 (n - k) m
  have hstep_k := qBinom_mul_pow_sub_one 2 k m
  have hexp_sq : (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
  have hden1 : 3 ≤ 2 ^ (n - k - m) - 1 := by
    have hpow : 4 ≤ 2 ^ (n - k - m) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (n - k - m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hden2 : 3 ≤ 2 ^ (k - m) - 1 := by
    have hpow : 4 ≤ 2 ^ (k - m) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k - m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hQ_pos : 0 < (2 ^ (n - k - m) - 1) * (2 ^ (k - m) - 1) := Nat.mul_pos (by omega) (by omega)
  have h9_le : 9 ≤ (2 ^ (n - k - m) - 1) * (2 ^ (k - m) - 1) := by
    calc
      9 = 3 * 3 := by decide
      _ ≤ (2 ^ (n - k - m) - 1) * (2 ^ (k - m) - 1) := Nat.mul_le_mul hden1 hden2
  have hnum_le : (2 ^ (m + 1) - 1) ^ 2 ≤ 2 ^ (2 * m + 2) := by
    have hsub : 2 ^ (m + 1) - 1 ≤ 2 ^ (m + 1) := Nat.sub_le _ 1
    calc
      (2 ^ (m + 1) - 1) ^ 2 = (2 ^ (m + 1) - 1) * (2 ^ (m + 1) - 1) := sq _
      _ ≤ 2 ^ (m + 1) * 2 ^ (m + 1) := Nat.mul_le_mul hsub hsub
      _ = 2 ^ ((m + 1) + (m + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (2 * m + 2) := by ring_nf
  have hineq_prod :
      9 * (2 ^ (m + 1) - 1) ^ 2 ≤
        2 ^ (2 * m + 2) * ((2 ^ (n - k - m) - 1) * (2 ^ (k - m) - 1)) :=
    (Nat.mul_le_mul h9_le hnum_le).trans_eq (Nat.mul_comm _ _)
  let P : ℕ := 2 ^ (m + 1) - 1
  let Q1 : ℕ := 2 ^ (n - k - m) - 1
  let Q2 : ℕ := 2 ^ (k - m) - 1
  let C : ℕ := 2 ^ (m ^ 2) * qBinom 2 (n - k) (m + 1) * qBinom 2 k (m + 1)
  have hL : (9 * winTerm n k m) * (Q1 * Q2) = C * (9 * P ^ 2) := by
    calc
      (9 * winTerm n k m) * (Q1 * Q2)
          = 9 * 2 ^ (m ^ 2) * (qBinom 2 (n - k) m * Q1) * (qBinom 2 k m * Q2) := by
              rw [winTerm_def]
              ring
      _ = 9 * 2 ^ (m ^ 2) * (qBinom 2 (n - k) (m + 1) * P) *
            (qBinom 2 k (m + 1) * P) := by
              dsimp only [P, Q1, Q2]
              rw [hstep_nk, hstep_k]
      _ = C * (9 * P ^ 2) := by
              dsimp only [C]
              ring
  have hR : (2 * winTerm n k (m + 1)) * (Q1 * Q2) = C * (2 ^ (2 * m + 2) * (Q1 * Q2)) := by
    have hpow2 : 2 * 2 ^ (2 * m + 1) = 2 ^ (2 * m + 2) := by
      rw [← pow_succ']
    calc
      (2 * winTerm n k (m + 1)) * (Q1 * Q2)
          = C * ((2 * 2 ^ (2 * m + 1)) * (Q1 * Q2)) := by
              dsimp only [C]
              rw [winTerm_def, hexp_sq, pow_add]
              ring
      _ = C * (2 ^ (2 * m + 2) * (Q1 * Q2)) := by rw [hpow2]
  have hmul_le :
      (9 * winTerm n k m) * (Q1 * Q2) ≤ (2 * winTerm n k (m + 1)) * (Q1 * Q2) := by
    rw [hL, hR]
    exact Nat.mul_le_mul_left C hineq_prod
  exact Nat.le_of_mul_le_mul_right hmul_le hQ_pos

private lemma winTerm_le_pow_two_ninths {n k m : ℕ}
    (hkn2 : k ≤ n - k) (hk1 : 1 ≤ k) (hm : m ≤ k - 1) :
    (winTerm n k m : ℝ) ≤ ((2 : ℝ) / 9) ^ (k - 1 - m) * (winTerm n k (k - 1) : ℝ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  have hd_sub : k - 1 - m = d := by omega
  rw [hd_sub]
  clear hd_sub
  induction d generalizing m with
  | zero =>
    have hmk : m = k - 1 := by omega
    subst hmk
    simp
  | succ d ih =>
    have hm1_le : m + 1 ≤ k - 1 := by omega
    have hmk2 : m + 2 ≤ k := by omega
    have hih := ih hm1_le (by omega)
    have hstep : (winTerm n k m : ℝ) ≤ ((2 : ℝ) / 9) * (winTerm n k (m + 1) : ℝ) := by
      have hnat : (9 : ℝ) * (winTerm n k m : ℝ) ≤ 2 * (winTerm n k (m + 1) : ℝ) := by
        exact_mod_cast nine_mul_winTerm_le_two_mul_winTerm_succ hkn2 hmk2
      linarith
    calc
      (winTerm n k m : ℝ)
          ≤ ((2 : ℝ) / 9) * (winTerm n k (m + 1) : ℝ) := hstep
      _ ≤ ((2 : ℝ) / 9) * (((2 : ℝ) / 9) ^ d * (winTerm n k (k - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hih (by norm_num)
      _ = ((2 : ℝ) / 9) ^ (d + 1) * (winTerm n k (k - 1) : ℝ) := by
          rw [pow_succ']
          ring

private lemma winTerm_le_qBinom {n k m : ℕ} (hkn : k ≤ n) (hm : m ≤ k) :
    winTerm n k m ≤ qBinom 2 n k := by
  rw [← sum_winTerm hkn]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))

private lemma sum_weighted_winTerm_le_of_le {n k : ℕ} (hkn2 : k ≤ n - k) (hk1 : 1 ≤ k)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : 1 < (9 / 2) * r) :
    ∑ m ∈ Finset.range k, (winTerm n k m : ℝ) * r ^ m ≤
      ((qBinom 2 n k : ℕ) : ℝ) * ((9 / 2) / ((9 / 2) * r - 1) * r ^ k) := by
  have hkn : k ≤ n := le_trans hkn2 (Nat.sub_le n k)
  have hkm1_le : (winTerm n k (k - 1) : ℝ) ≤ ((qBinom 2 n k : ℕ) : ℝ) :=
    (Nat.cast_le (α := ℝ)).mpr (winTerm_le_qBinom hkn (Nat.sub_le k 1))
  let ρ : ℝ := (9 / 2) * r
  have hρ_sub : 0 < ρ - 1 := sub_pos.mpr hr1
  have hgeom : (∑ m ∈ Finset.range k, ρ ^ m) * (ρ - 1) = ρ ^ k - 1 := geom_sum_mul ρ k
  have hsum_geom : ∑ m ∈ Finset.range k, ρ ^ m ≤ ρ ^ k / (ρ - 1) := by
    rw [le_div_iff₀ hρ_sub, hgeom]
    linarith
  have hpow_eq : ((2 : ℝ) / 9) ^ (k - 1) * ρ ^ k = (9 / 2) * r ^ k := by
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hk1
    have hk_eq : k = k' + 1 := by omega
    subst hk_eq
    rw [Nat.add_sub_cancel]
    dsimp only [ρ]
    rw [mul_pow, pow_succ]
    have hcancel : ((2 : ℝ) / 9) ^ k' * ((9 / 2) ^ k' * (9 / 2)) = (9 / 2) := by
      calc
        ((2 : ℝ) / 9) ^ k' * ((9 / 2) ^ k' * (9 / 2))
            = (((2 : ℝ) / 9) * (9 / 2)) ^ k' * (9 / 2) := by rw [mul_pow]; ring
        _ = 1 ^ k' * (9 / 2) := by norm_num
        _ = 9 / 2 := by simp
    calc
      ((2 : ℝ) / 9) ^ k' * ((9 / 2) ^ k' * (9 / 2) * (r ^ k' * r))
          = (((2 : ℝ) / 9) ^ k' * ((9 / 2) ^ k' * (9 / 2))) * (r ^ k' * r) := by ring
      _ = (9 / 2) * (r ^ k' * r) := by rw [hcancel]
  have hgeom_bound :
      ((2 : ℝ) / 9) ^ (k - 1) * ∑ m ∈ Finset.range k, ρ ^ m ≤
        (9 / 2) / ((9 / 2) * r - 1) * r ^ k := by
    calc
      ((2 : ℝ) / 9) ^ (k - 1) * ∑ m ∈ Finset.range k, ρ ^ m
          ≤ ((2 : ℝ) / 9) ^ (k - 1) * (ρ ^ k / (ρ - 1)) :=
            mul_le_mul_of_nonneg_left hsum_geom (by positivity)
      _ = (((2 : ℝ) / 9) ^ (k - 1) * ρ ^ k) / (ρ - 1) := by ring
      _ = ((9 / 2) * r ^ k) / (ρ - 1) := by rw [hpow_eq]
      _ = (9 / 2) / ((9 / 2) * r - 1) * r ^ k := by
            dsimp only [ρ]
            ring
  have hsum_terms :
      ∑ m ∈ Finset.range k, (winTerm n k m : ℝ) * r ^ m ≤
        ((qBinom 2 n k : ℕ) : ℝ) * (((2 : ℝ) / 9) ^ (k - 1) * ∑ m ∈ Finset.range k, ρ ^ m) := by
    calc
      ∑ m ∈ Finset.range k, (winTerm n k m : ℝ) * r ^ m
          ≤ ∑ m ∈ Finset.range k,
              (((2 : ℝ) / 9) ^ (k - 1 - m) * (winTerm n k (k - 1) : ℝ)) * r ^ m := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmk : m ≤ k - 1 := by
              have hlt := Finset.mem_range.mp hm
              omega
            exact mul_le_mul_of_nonneg_right
              (winTerm_le_pow_two_ninths hkn2 hk1 hmk) (pow_nonneg hr0 m)
      _ ≤ ∑ m ∈ Finset.range k,
            ((qBinom 2 n k : ℕ) : ℝ) * (((2 : ℝ) / 9) ^ (k - 1) * ρ ^ m) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmk : m ≤ k - 1 := by
              have hlt := Finset.mem_range.mp hm
              omega
            have hpow_split :
                ((2 : ℝ) / 9) ^ (k - 1 - m) * r ^ m =
                  ((2 : ℝ) / 9) ^ (k - 1) * ρ ^ m := by
              have h29 :
                  ((2 : ℝ) / 9) ^ (k - 1 - m) =
                    ((2 : ℝ) / 9) ^ (k - 1) * (9 / 2 : ℝ) ^ m := by
                obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmk
                rw [hd, Nat.add_sub_cancel_left]
                have hinv : ((2 : ℝ) / 9) ^ m * (9 / 2 : ℝ) ^ m = 1 := by
                  rw [← mul_pow]
                  norm_num
                calc
                  ((2 : ℝ) / 9) ^ d
                      = ((2 : ℝ) / 9) ^ d * (((2 : ℝ) / 9) ^ m * (9 / 2 : ℝ) ^ m) := by
                        rw [hinv, mul_one]
                  _ = (((2 : ℝ) / 9) ^ m * ((2 : ℝ) / 9) ^ d) * (9 / 2 : ℝ) ^ m := by ring
                  _ = ((2 : ℝ) / 9) ^ (m + d) * (9 / 2 : ℝ) ^ m := by rw [pow_add]
              dsimp only [ρ]
              rw [mul_pow, ← mul_assoc, ← h29]
            calc
              (((2 : ℝ) / 9) ^ (k - 1 - m) * (winTerm n k (k - 1) : ℝ)) * r ^ m
                  = (winTerm n k (k - 1) : ℝ) * (((2 : ℝ) / 9) ^ (k - 1 - m) * r ^ m) := by ring
              _ = (winTerm n k (k - 1) : ℝ) * (((2 : ℝ) / 9) ^ (k - 1) * ρ ^ m) := by
                    rw [hpow_split]
              _ ≤ ((qBinom 2 n k : ℕ) : ℝ) * (((2 : ℝ) / 9) ^ (k - 1) * ρ ^ m) := by
                    exact mul_le_mul_of_nonneg_right hkm1_le (by positivity)
      _ = ((qBinom 2 n k : ℕ) : ℝ) *
            (((2 : ℝ) / 9) ^ (k - 1) * ∑ m ∈ Finset.range k, ρ ^ m) := by
            simp_rw [← Finset.mul_sum]
  exact hsum_terms.trans (mul_le_mul_of_nonneg_left hgeom_bound (Nat.cast_nonneg (α := ℝ) _))

/-- The explicit constant $\frac{9/2}{9/(2\sqrt{2}) - 1} + 1$ in the exponential upper bound
for $g(n, k)$. -/
noncomputable def cosetWinRateConst : ℝ :=
  (9 / 2) / (9 / (2 * Real.sqrt 2) - 1) + 1

theorem cosetWinRateConst_def :
    cosetWinRateConst = (9 / 2) / (9 / (2 * Real.sqrt 2) - 1) + 1 :=
  rfl

theorem cosetWinRateConst_gt_one : 1 < cosetWinRateConst := by
  rw [cosetWinRateConst_def]
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hden_pos : 0 < 9 / (2 * Real.sqrt 2) - 1 := by
    have hlt : 2 * Real.sqrt 2 < 3 := by linarith
    have hgt : 3 < 9 / (2 * Real.sqrt 2) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hfrac_pos : 0 < (9 / 2) / (9 / (2 * Real.sqrt 2) - 1) :=
    div_pos (by norm_num) hden_pos
  linarith

theorem cosetWinRateConst_pos : 0 < cosetWinRateConst :=
  lt_trans zero_lt_one cosetWinRateConst_gt_one

private lemma cosetWinBoundSum_le_const_mul_of_le {n k : ℕ} (hkn2 : k ≤ n - k) :
    cosetWinBoundSum n k ≤ cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ k := by
  have hkn : k ≤ n := le_trans hkn2 (Nat.sub_le n k)
  cases k with
  | zero =>
    simp [cosetWinBoundSum_def, le_of_lt cosetWinRateConst_gt_one]
  | succ k' =>
    have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
    rw [cosetWinBoundSum_def, Finset.sum_range_succ]
    have hq_pos : (0 : ℝ) < (qBinom 2 n (k' + 1) : ℕ) :=
      (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
    have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hr1 : 1 < (9 / 2) * (Real.sqrt 2)⁻¹ := by
      have h1 : (9 / 2) * (Real.sqrt 2)⁻¹ = 9 / (2 * Real.sqrt 2) := by ring
      rw [h1, lt_div_iff₀ (by positivity)]
      linarith
    have hmain := sum_weighted_winTerm_le_of_le hkn2 hk1 (by positivity) hr1
    have hlast :
        (winTerm n (k' + 1) (k' + 1) : ℝ) * (Real.sqrt 2)⁻¹ ^ (k' + 1) ≤
          ((qBinom 2 n (k' + 1) : ℕ) : ℝ) * (Real.sqrt 2)⁻¹ ^ (k' + 1) :=
      mul_le_mul_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr (winTerm_le_qBinom hkn le_rfl)) (by positivity)
    have hsum_le :
        (∑ m ∈ Finset.range (k' + 1), (winTerm n (k' + 1) m : ℝ) * (Real.sqrt 2)⁻¹ ^ m) +
            (winTerm n (k' + 1) (k' + 1) : ℝ) * (Real.sqrt 2)⁻¹ ^ (k' + 1) ≤
          ((qBinom 2 n (k' + 1) : ℕ) : ℝ) * (cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ (k' + 1)) := by
      have hcoeff :
          (9 / 2) / ((9 / 2) * (Real.sqrt 2)⁻¹ - 1) + 1 = cosetWinRateConst := by
        rw [cosetWinRateConst_def]
        ring_nf
      calc
        (∑ m ∈ Finset.range (k' + 1), (winTerm n (k' + 1) m : ℝ) * (Real.sqrt 2)⁻¹ ^ m) +
            (winTerm n (k' + 1) (k' + 1) : ℝ) * (Real.sqrt 2)⁻¹ ^ (k' + 1)
            ≤ ((qBinom 2 n (k' + 1) : ℕ) : ℝ) *
                ((9 / 2) / ((9 / 2) * (Real.sqrt 2)⁻¹ - 1) * (Real.sqrt 2)⁻¹ ^ (k' + 1)) +
              ((qBinom 2 n (k' + 1) : ℕ) : ℝ) * (Real.sqrt 2)⁻¹ ^ (k' + 1) :=
            add_le_add hmain hlast
        _ = ((qBinom 2 n (k' + 1) : ℕ) : ℝ) *
              (((9 / 2) / ((9 / 2) * (Real.sqrt 2)⁻¹ - 1) + 1) *
                (Real.sqrt 2)⁻¹ ^ (k' + 1)) := by
            ring
        _ = ((qBinom 2 n (k' + 1) : ℕ) : ℝ) *
              (cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ (k' + 1)) := by
            rw [hcoeff]
    calc
      ((qBinom 2 n (k' + 1) : ℕ) : ℝ)⁻¹ *
          ((∑ m ∈ Finset.range (k' + 1), (winTerm n (k' + 1) m : ℝ) * (Real.sqrt 2)⁻¹ ^ m) +
            (winTerm n (k' + 1) (k' + 1) : ℝ) * (Real.sqrt 2)⁻¹ ^ (k' + 1))
          ≤ ((qBinom 2 n (k' + 1) : ℕ) : ℝ)⁻¹ *
              (((qBinom 2 n (k' + 1) : ℕ) : ℝ) *
                (cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ (k' + 1))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ (k' + 1) := by
            rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- Explicit exponential upper bound for $g(n, k)$:
$g(n, k) \le C \cdot 2^{-\frac{1}{2}\min(k, n - k)}$ for all $0 \le k \le n$. -/
theorem cosetWinBoundSum_le_const_mul {n k : ℕ} (hkn : k ≤ n) :
    cosetWinBoundSum n k ≤ cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ min k (n - k) := by
  by_cases hle : k ≤ n - k
  · rw [min_eq_left hle]
    exact cosetWinBoundSum_le_const_mul_of_le hle
  · have hge : n - k ≤ k := Nat.le_of_not_ge hle
    have hsym : n - k ≤ n - (n - k) := by omega
    rw [min_eq_right hge, ← cosetWinBoundSum_symm hkn]
    exact cosetWinBoundSum_le_const_mul_of_le hsym

private lemma unentangledWinProbVal_le_const_mul_of_le {n k : ℕ} (hkn2 : k ≤ n - k) :
    unentangledWinProbVal n k ≤ (23 / 5 : ℝ) * ((2 : ℝ)⁻¹) ^ k := by
  have hkn : k ≤ n := le_trans hkn2 (Nat.sub_le n k)
  cases k with
  | zero =>
    simp [unentangledWinProbVal_def]
    norm_num
  | succ k' =>
    have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
    rw [unentangledWinProbVal_def, Finset.sum_range_succ]
    have hq_pos : (0 : ℝ) < (qBinom 2 n (k' + 1) : ℕ) :=
      (Nat.cast_pos (α := ℝ)).mpr (Nat.qBinom_pos 2 hkn)
    have hr1 : 1 < (9 / 2 : ℝ) * (2 : ℝ)⁻¹ := by norm_num
    have hmain := sum_weighted_winTerm_le_of_le hkn2 hk1 (by positivity) hr1
    have hlast :
        (winTerm n (k' + 1) (k' + 1) : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1) ≤
          ((qBinom 2 n (k' + 1) : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1) :=
      mul_le_mul_of_nonneg_right
        ((Nat.cast_le (α := ℝ)).mpr (winTerm_le_qBinom hkn le_rfl)) (by positivity)
    have hsum_le :
        (∑ m ∈ Finset.range (k' + 1), (winTerm n (k' + 1) m : ℝ) * ((2 : ℝ)⁻¹) ^ m) +
            (winTerm n (k' + 1) (k' + 1) : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1) ≤
          ((qBinom 2 n (k' + 1) : ℕ) : ℝ) * ((23 / 5 : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1)) := by
      have hcoeff : (9 / 2 : ℝ) / ((9 / 2 : ℝ) * (2 : ℝ)⁻¹ - 1) + 1 = 23 / 5 := by norm_num
      calc
        (∑ m ∈ Finset.range (k' + 1), (winTerm n (k' + 1) m : ℝ) * ((2 : ℝ)⁻¹) ^ m) +
            (winTerm n (k' + 1) (k' + 1) : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1)
            ≤ ((qBinom 2 n (k' + 1) : ℕ) : ℝ) *
                ((9 / 2 : ℝ) / ((9 / 2 : ℝ) * (2 : ℝ)⁻¹ - 1) * ((2 : ℝ)⁻¹) ^ (k' + 1)) +
              ((qBinom 2 n (k' + 1) : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1) := add_le_add hmain hlast
        _ = ((qBinom 2 n (k' + 1) : ℕ) : ℝ) *
              (((9 / 2 : ℝ) / ((9 / 2 : ℝ) * (2 : ℝ)⁻¹ - 1) + 1) * ((2 : ℝ)⁻¹) ^ (k' + 1)) := by
            ring
        _ = ((qBinom 2 n (k' + 1) : ℕ) : ℝ) * ((23 / 5 : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1)) := by
            rw [hcoeff]
    calc
      ((qBinom 2 n (k' + 1) : ℕ) : ℝ)⁻¹ *
          ((∑ m ∈ Finset.range (k' + 1), (winTerm n (k' + 1) m : ℝ) * ((2 : ℝ)⁻¹) ^ m) +
            (winTerm n (k' + 1) (k' + 1) : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1))
          ≤ ((qBinom 2 n (k' + 1) : ℕ) : ℝ)⁻¹ *
              (((qBinom 2 n (k' + 1) : ℕ) : ℝ) * ((23 / 5 : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (23 / 5 : ℝ) * ((2 : ℝ)⁻¹) ^ (k' + 1) := by
            rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]

/-- Explicit exponential upper bound for the optimal unentangled winning probability:
$g_u(n, k) \le \frac{23}{5} \cdot 2^{-\min(k, n - k)} = O(2^{-\min\{k, n-k\}})$ for all
$0 \le k \le n$. -/
theorem unentangledWinProbVal_le_const_mul {n k : ℕ} (hkn : k ≤ n) :
    unentangledWinProbVal n k ≤ (23 / 5 : ℝ) * ((2 : ℝ)⁻¹) ^ min k (n - k) := by
  by_cases hle : k ≤ n - k
  · rw [min_eq_left hle]
    exact unentangledWinProbVal_le_const_mul_of_le hle
  · have hge : n - k ≤ k := Nat.le_of_not_ge hle
    have hsym : n - k ≤ n - (n - k) := by omega
    rw [min_eq_right hge, ← unentangledWinProbVal_symm hkn]
    exact unentangledWinProbVal_le_const_mul_of_le hsym

end GeometricDecayBounds

section AsymptoticWinningRate

/-- **Asymptotic winning-rate bound**: for any family of optimal winning probabilities $p_{k, n}$
satisfying $0 < p_{k, n} \le g(n, k)$ for all $0 \le k \le n$, and any subspace rate $R \in [0, 1]$,
the asymptotic winning rate satisfies
$$\omega(R) \le 2^{-\frac{1}{2} R^*}, \qquad R^* = \min\{R, 1 - R\}.$$ -/
theorem winningRate_le (optProb : ℕ → ℕ → ℝ)
    (hpos : ∀ n k, k ≤ n → 0 < optProb k n)
    (hub : ∀ n k, k ≤ n → optProb k n ≤ cosetWinBoundSum n k)
    {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1) :
    winningRate optProb R ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ) * min R (1 - R)) := by
  rw [winningRate_def]
  let mNat : ℕ → ℕ := fun n ↦ min (Nat.floor ((n : ℝ) * R)) (n - Nat.floor ((n : ℝ) * R))
  let g : ℕ → ℝ := fun n ↦
    Real.exp ((n : ℝ)⁻¹ * Real.log cosetWinRateConst +
      Real.log 2 * (-(1 / 2 : ℝ) * ((mNat n : ℝ) / n)))
  have hpoint : ∀ᶠ n : ℕ in Filter.atTop,
      Real.exp ((n : ℝ)⁻¹ * Real.log (optProb (Nat.floor ((n : ℝ) * R)) n)) ≤ g n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_le : Nat.floor ((n : ℝ) * R) ≤ n := by
      refine Nat.floor_le_of_le ?_
      nlinarith
    have hopt_pos : 0 < optProb (Nat.floor ((n : ℝ) * R)) n := hpos n _ hk_le
    have hopt_le :
        optProb (Nat.floor ((n : ℝ) * R)) n ≤
          cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ mNat n :=
      (hub n _ hk_le).trans (cosetWinBoundSum_le_const_mul hk_le)
    have hlog_pow :
        Real.log ((Real.sqrt 2)⁻¹ ^ mNat n) =
          Real.log 2 * (-(1 / 2 : ℝ) * (mNat n : ℝ)) := by
      rw [Real.log_pow, Real.log_inv, Real.log_sqrt (by norm_num)]
      ring
    have hlog_le :
        Real.log (optProb (Nat.floor ((n : ℝ) * R)) n) ≤
          Real.log cosetWinRateConst + Real.log 2 * (-(1 / 2 : ℝ) * (mNat n : ℝ)) := by
      calc
        Real.log (optProb (Nat.floor ((n : ℝ) * R)) n)
            ≤ Real.log (cosetWinRateConst * (Real.sqrt 2)⁻¹ ^ mNat n) :=
              Real.log_le_log hopt_pos hopt_le
        _ = Real.log cosetWinRateConst + Real.log ((Real.sqrt 2)⁻¹ ^ mNat n) :=
              Real.log_mul cosetWinRateConst_pos.ne' (by positivity)
        _ = Real.log cosetWinRateConst + Real.log 2 * (-(1 / 2 : ℝ) * (mNat n : ℝ)) := by
              rw [hlog_pow]
    have hmul_le :
        (n : ℝ)⁻¹ * Real.log (optProb (Nat.floor ((n : ℝ) * R)) n) ≤
          (n : ℝ)⁻¹ * Real.log cosetWinRateConst +
            Real.log 2 * (-(1 / 2 : ℝ) * ((mNat n : ℝ) / n)) := by
      calc
        (n : ℝ)⁻¹ * Real.log (optProb (Nat.floor ((n : ℝ) * R)) n)
            ≤ (n : ℝ)⁻¹ *
                (Real.log cosetWinRateConst + Real.log 2 * (-(1 / 2 : ℝ) * (mNat n : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (n : ℝ)⁻¹ * Real.log cosetWinRateConst +
              Real.log 2 * (-(1 / 2 : ℝ) * ((mNat n : ℝ) / n)) := by
            ring
    exact Real.exp_le_exp.mpr hmul_le
  have htend_inv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have htend_floor :
      Filter.Tendsto (fun n : ℕ ↦ (Nat.floor ((n : ℝ) * R) : ℝ) / n) Filter.atTop (nhds R) := by
    have hlow : ∀ᶠ n : ℕ in Filter.atTop,
        R - (n : ℝ)⁻¹ ≤ (Nat.floor ((n : ℝ) * R) : ℝ) / n := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlt := Nat.lt_floor_add_one ((n : ℝ) * R)
      rw [sub_le_iff_le_add]
      calc
        R = ((n : ℝ) * R) / n := (mul_div_cancel_left₀ R hn_pos.ne').symm
        _ ≤ ((Nat.floor ((n : ℝ) * R) : ℝ) + 1) / n :=
            div_le_div_of_nonneg_right hlt.le hn_pos.le
        _ = (Nat.floor ((n : ℝ) * R) : ℝ) / n + (n : ℝ)⁻¹ := by
            rw [add_div, one_div]
    have hhigh : ∀ᶠ n : ℕ in Filter.atTop,
        (Nat.floor ((n : ℝ) * R) : ℝ) / n ≤ R := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]
      exact (Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hR0)).trans_eq (mul_comm _ _)
    have htend_low : Filter.Tendsto (fun n : ℕ ↦ R - (n : ℝ)⁻¹) Filter.atTop (nhds R) := by
      have h := (tendsto_const_nhds (x := R)).sub htend_inv
      rwa [sub_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      htend_low (tendsto_const_nhds (x := R)) hlow hhigh
  have htend_sub :
      Filter.Tendsto
        (fun n : ℕ ↦ ((n - Nat.floor ((n : ℝ) * R) : ℕ) : ℝ) / n)
        Filter.atTop (nhds (1 - R)) := by
    have hev :
        (fun n : ℕ ↦ 1 - (Nat.floor ((n : ℝ) * R) : ℝ) / n) =ᶠ[Filter.atTop]
          (fun n : ℕ ↦ ((n - Nat.floor ((n : ℝ) * R) : ℕ) : ℝ) / n) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      dsimp only
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hk_le : Nat.floor ((n : ℝ) * R) ≤ n := Nat.floor_le_of_le (by nlinarith)
      rw [Nat.cast_sub hk_le, sub_div, div_self hn_pos.ne']
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_floor).congr' hev
  have htend_min :
      Filter.Tendsto (fun n : ℕ ↦ (mNat n : ℝ) / n) Filter.atTop (nhds (min R (1 - R))) := by
    have hev :
        (fun n : ℕ ↦ min ((Nat.floor ((n : ℝ) * R) : ℝ) / n)
          (((n - Nat.floor ((n : ℝ) * R) : ℕ) : ℝ) / n)) =ᶠ[Filter.atTop]
          (fun n : ℕ ↦ (mNat n : ℝ) / n) := by
      refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      dsimp only [mNat]
      have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [Nat.cast_min]
      rcases le_total (Nat.floor ((n : ℝ) * R)) (n - Nat.floor ((n : ℝ) * R)) with h | h
      · have hcast : (Nat.floor ((n : ℝ) * R) : ℝ) ≤
            ((n - Nat.floor ((n : ℝ) * R) : ℕ) : ℝ) := Nat.cast_le.mpr h
        rw [min_eq_left hcast, min_eq_left (div_le_div_of_nonneg_right hcast hn_nonneg)]
      · have hcast : ((n - Nat.floor ((n : ℝ) * R) : ℕ) : ℝ) ≤
            (Nat.floor ((n : ℝ) * R) : ℝ) := Nat.cast_le.mpr h
        rw [min_eq_right hcast, min_eq_right (div_le_div_of_nonneg_right hcast hn_nonneg)]
    exact (htend_floor.min htend_sub).congr' hev
  have htend_g :
      Filter.Tendsto g Filter.atTop (nhds ((2 : ℝ) ^ (-(1 / 2 : ℝ) * min R (1 - R)))) := by
    have htend_exp_arg :
        Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log cosetWinRateConst +
            Real.log 2 * (-(1 / 2 : ℝ) * ((mNat n : ℝ) / n)))
          Filter.atTop
          (nhds (Real.log 2 * (-(1 / 2 : ℝ) * min R (1 - R)))) := by
      have h1 :
          Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log cosetWinRateConst)
            Filter.atTop (nhds (0 * Real.log cosetWinRateConst)) :=
        htend_inv.mul (tendsto_const_nhds (x := Real.log cosetWinRateConst))
      rw [zero_mul] at h1
      have h2 :
          Filter.Tendsto
            (fun n : ℕ ↦ Real.log 2 * (-(1 / 2 : ℝ) * ((mNat n : ℝ) / n)))
            Filter.atTop
            (nhds (Real.log 2 * (-(1 / 2 : ℝ) * min R (1 - R)))) :=
        (tendsto_const_nhds (x := Real.log 2)).mul
          ((tendsto_const_nhds (x := -(1 / 2 : ℝ))).mul htend_min)
      simpa using h1.add h2
    have hrpow_eq :
        Real.exp (Real.log 2 * (-(1 / 2 : ℝ) * min R (1 - R))) =
          (2 : ℝ) ^ (-(1 / 2 : ℝ) * min R (1 - R)) :=
      (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) _).symm
    rw [← hrpow_eq]
    exact Real.continuous_exp.continuousAt.tendsto.comp htend_exp_arg
  have hcobounded :
      Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
        (fun n : ℕ ↦ Real.exp ((n : ℝ)⁻¹ * Real.log (optProb (Nat.floor ((n : ℝ) * R)) n))) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun n ↦ (Real.exp_pos _).le
  calc
    Filter.limsup
        (fun n : ℕ ↦ Real.exp ((n : ℝ)⁻¹ * Real.log (optProb (Nat.floor ((n : ℝ) * R)) n)))
        Filter.atTop
        ≤ Filter.limsup g Filter.atTop :=
          Filter.limsup_le_limsup hpoint hcobounded htend_g.isBoundedUnder_le
    _ = (2 : ℝ) ^ (-(1 / 2 : ℝ) * min R (1 - R)) := htend_g.limsup_eq

end AsymptoticWinningRate

end Papers.arxiv_2501_17736
