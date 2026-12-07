module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "A Classification of
   Elements of Sequence Space $Seq(\mathbb{R})$", arXiv:2511.21751 (v2),
   https://arxiv.org/abs/2511.21751, DOI: https://doi.org/10.22052/mir.2026.259151.1595.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21751.Partition

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coding Maps and Macroscale Block Connectivity in `Seq(ℝ)`

Formalizes Section 3.2.1 (Macroscale relationships between blocks, Theorem 3.4, Remarks 3.5–3.6)
of Mohsen Soltanifar, *A Classification of Elements of Sequence Space $Seq(\mathbb{R})$*,
`arXiv:2511.21751v2`.

## Main declarations

- `Papers.arxiv_2511_21751.codingSigmoid`, `Papers.arxiv_2511_21751.codingWeight`,
  `Papers.arxiv_2511_21751.codingMap`, `Papers.arxiv_2511_21751.codingMap_not_injective`:
  the paper's continuous weighted sum $\Phi : Seq(\mathbb{R}) \to (0, 1)$ and an explicit
  counterexample showing $\Phi$ is not injective.
- `Papers.arxiv_2511_21751.repairedCodingMap`,
  `Papers.arxiv_2511_21751.repairedCodingMap_mem_Ioo`,
  `Papers.arxiv_2511_21751.repairedCodingMap_injective`: constructive binary-interleaved
  coding injection $\widetilde{\Phi} : Seq(\mathbb{R}) \to (0, 1)$.
- `Papers.arxiv_2511_21751.macroMap`, `Papers.arxiv_2511_21751.macroMap_mem_block`,
  `Papers.arxiv_2511_21751.macroMap_injective`, `Papers.arxiv_2511_21751.macroBlockInj`,
  `Papers.arxiv_2511_21751.macroMatrix`, `Papers.arxiv_2511_21751.macroMatrix_sum_eq`,
  `Papers.arxiv_2511_21751.rema3_6_card_eq`: constructive injections $T_X$ and $T_{Y, X}$
  between distinct blocks, macroscale adjacency matrix $U$ (42 edges), and equinumerosity of
  all seven blocks.

## Source correspondence

- Coding lemma (`preprintarticle.tex:636`): `codingSigmoid`, `codingWeight`, `codingMap`,
  `codingMap_not_injective`, `repairedCodingMap`, `repairedCodingMap_injective`
- `\label{thm3.4}`, `\label{rema3.6}`
  (`preprintarticle.tex:670-808`): `macroMap`, `macroBlockInj`, `macroMatrix`,
  `macroMatrix_sum_eq`, `rema3_6_card_eq`

## Formalization Notes

- **Coding lemma (`preprintarticle.tex:636-668`, Section 3.2.1)**: The continuous weighted sum
  $\Phi(a) = \sum_{n=1}^\infty 2^{-2^n}\sigma(a_n)$ with $\sigma : \mathbb{R} \to (0, 1)$ is
  not injective (`codingMap_not_injective`), because $\sigma$ takes continuous values in $(0, 1)$
  rather than discrete bits $\{0, 1\}$. Interleaving canonical binary digits of $\sigma(a_n)$
  with base-$4$ weights (`repairedCodingMap`) yields an injective constructive code into $(0, 1)$.
-/

@[expose] public section

namespace Papers.arxiv_2511_21751

open Filter Topology Cardinal

/-! ### Section 3.2.1: Coding Map, Counterexample, and Binary-Interleaved Repair -/

/-- The squashing bijection $\sigma(x) = \frac{1}{2}\left(1 + \frac{x}{1 + |x|}\right) \in (0, 1)$.
-/
noncomputable def codingSigmoid (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + x / (1 + |x|))

/-- $\sigma(x) \in (0, 1)$ for every $x \in \mathbb{R}$. -/
theorem codingSigmoid_mem_Ioo (x : ℝ) : codingSigmoid x ∈ Set.Ioo (0 : ℝ) 1 := by
  have hden : 0 < 1 + |x| := by linarith [abs_nonneg x]
  have hlt1 : -(1 + |x|) < x := by linarith [neg_abs_le x]
  have hlt2 : x < 1 + |x| := by linarith [le_abs_self x]
  simp only [Set.mem_Ioo, codingSigmoid]
  refine ⟨?_, ?_⟩
  · have : -1 < x / (1 + |x|) := (lt_div_iff₀ hden).mpr (by linarith)
    linarith
  · have : x / (1 + |x|) < 1 := (div_lt_iff₀ hden).mpr (by linarith)
    linarith

/-- $\sigma : \mathbb{R} \to \mathbb{R}$ is injective. -/
theorem codingSigmoid_injective : Function.Injective codingSigmoid := by
  intro x y hxy
  have hdiv : x / (1 + |x|) = y / (1 + |y|) := by
    simp only [codingSigmoid] at hxy
    linarith
  have hdx : 0 < 1 + |x| := by linarith [abs_nonneg x]
  have hdy : 0 < 1 + |y| := by linarith [abs_nonneg y]
  have hcross : x * (1 + |y|) = y * (1 + |x|) := (div_eq_div_iff hdx.ne' hdy.ne').mp hdiv
  by_cases hx : 0 ≤ x
  · have hy : 0 ≤ y := by
      by_contra hny
      push Not at hny
      have h1 : x * (1 + |y|) ≥ 0 := mul_nonneg hx (le_of_lt hdy)
      have h2 : y * (1 + |x|) < 0 := mul_neg_of_neg_of_pos hny hdx
      linarith
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at hcross
    linarith
  · push Not at hx
    have hy : y < 0 := by
      by_contra hny
      push Not at hny
      have h1 : x * (1 + |y|) < 0 := mul_neg_of_neg_of_pos hx hdy
      have h2 : y * (1 + |x|) ≥ 0 := mul_nonneg hny (le_of_lt hdx)
      linarith
    rw [abs_of_neg hx, abs_of_neg hy] at hcross
    linarith

/-- Explicit inverse of $\sigma$ on $(1/2, 1)$:
$\sigma\left(\frac{2y - 1}{2(1 - y)}\right) = y$. -/
theorem codingSigmoid_inv_right {y : ℝ} (hy1 : 1 / 2 < y) (hy2 : y < 1) :
    codingSigmoid ((2 * y - 1) / (2 * (1 - y))) = y := by
  have hnum : 0 < 2 * y - 1 := by linarith
  have hden : 0 < 2 * (1 - y) := by linarith
  have hpos : 0 < (2 * y - 1) / (2 * (1 - y)) := div_pos hnum hden
  simp only [codingSigmoid, abs_of_pos hpos]
  field_simp [hden.ne']
  ring

/-- Super-exponentially decaying weights $w_n = 2^{-2^{n+1}}$ (matching $2^{-2^m}$ for
$m = n + 1 \ge 1$). -/
noncomputable def codingWeight (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 ^ (n + 1))

lemma codingWeight_pos (n : ℕ) : 0 < codingWeight n := by
  simp only [codingWeight]
  positivity

private lemma two_pow_shift_ge (n k : ℕ) : 2 ^ (n + 2) + k ≤ 2 ^ (n + 2 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (n + 2 + (k + 1)) = 2 * 2 ^ (n + 2 + k) := by
      rw [show n + 2 + (k + 1) = (n + 2 + k) + 1 by omega, pow_succ']
    have hge2 : 2 ≤ 2 ^ (n + 2) := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma summable_codingWeight_shift (n : ℕ) :
    Summable (fun k : ℕ ↦ codingWeight (n + 1 + k)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ le_of_lt (codingWeight_pos _)) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
  simp only [codingWeight]
  have hle : k ≤ 2 ^ (n + 1 + k + 1) := by
    have h1 := two_pow_shift_ge n k
    have hpos : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    have heq : n + 1 + k + 1 = n + 2 + k := by omega
    rw [heq]
    linarith
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle

private lemma summable_codingWeight_term (a : SeqR) :
    Summable (fun n : ℕ ↦ codingWeight n * codingSigmoid (a n)) := by
  have hdom : Summable (fun n : ℕ ↦ codingWeight n) := by
    have h0 := summable_codingWeight_shift 0
    have hshift : Summable (fun n : ℕ ↦ codingWeight (n + 1)) := by
      simpa [Nat.add_comm, Nat.add_left_comm] using h0
    exact (summable_nat_add_iff 1).mp hshift
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hdom
  · exact mul_nonneg (le_of_lt (codingWeight_pos n)) (le_of_lt (codingSigmoid_mem_Ioo (a n)).1)
  · have hle1 : codingSigmoid (a n) ≤ 1 := le_of_lt (codingSigmoid_mem_Ioo (a n)).2
    nlinarith [codingWeight_pos n]

/-- Key super-decreasing weight inequality $w_n > \sum_{k > n} w_k$ for all $n \in \mathbb{N}$. -/
theorem codingWeight_gt_tsum (n : ℕ) :
    codingWeight n > ∑' k : ℕ, codingWeight (n + 1 + k) := by
  have hle : ∀ k : ℕ, codingWeight (n + 1 + k) ≤
      (1 / 2 : ℝ) ^ (2 ^ (n + 2)) * (1 / 2 : ℝ) ^ k := by
    intro k
    simp only [codingWeight]
    rw [← pow_add]
    have hexp : 2 ^ (n + 2) + k ≤ 2 ^ (n + 1 + k + 1) := by
      have h1 := two_pow_shift_ge n k
      have heq : n + 1 + k + 1 = n + 2 + k := by omega
      rwa [heq]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  have hsum_geom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ (n + 2)) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left _
  have htsum_le := (summable_codingWeight_shift n).tsum_le_tsum hle hsum_geom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
    at htsum_le
  have hstrict : (1 / 2 : ℝ) ^ (2 ^ (n + 2)) * (1 - 1 / 2)⁻¹ < codingWeight n := by
    simp only [codingWeight]
    have htwo : (1 - (1 / 2 : ℝ))⁻¹ = (1 / 2 : ℝ)⁻¹ := by norm_num
    rw [htwo]
    have hpos2 : 1 ≤ 2 ^ (n + 2) := Nat.one_le_two_pow
    have hexp2 : 2 ^ (n + 2) = (2 ^ (n + 2) - 1) + 1 := by omega
    rw [hexp2, pow_succ, mul_assoc, mul_inv_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0), mul_one]
    refine pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) ?_
    have hmul2 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ']
    have hpos1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    omega
  exact lt_of_le_of_lt htsum_le hstrict

/-- The paper's continuous coding map $\Phi(a) = \sum_{n=0}^\infty w_n \sigma(a_n)$
(`preprintarticle.tex:646`). -/
noncomputable def codingMap (a : SeqR) : ℝ :=
  ∑' n : ℕ, codingWeight n * codingSigmoid (a n)

/-- Counterexample to the coding lemma (`preprintarticle.tex:636`): $\Phi : Seq(\mathbb{R}) \to
\mathbb{R}$ is not injective because $\sigma$ takes continuous values in $(0, 1)$. Specifically,
$a = (0, 0, \dots)$ and $b = (b_0, -1, -1, \dots)$ with
$\sigma(b_0) = \frac{1}{2} + \sum_{k=0}^\infty w_{k+1} \in (\frac{1}{2}, \frac{3}{4})$ satisfy
$a \neq b$ and $\Phi(a) = \Phi(b)$. -/
theorem codingMap_not_injective : ¬ Function.Injective codingMap := by
  intro hinj
  let tailSum : ℝ := ∑' k : ℕ, codingWeight (0 + 1 + k)
  have htail_pos : 0 < tailSum :=
    (summable_codingWeight_shift 0).tsum_pos (fun k ↦ le_of_lt (codingWeight_pos _)) 0
      (codingWeight_pos _)
  have htail_lt : tailSum < 1 / 4 := by
    have hgt := codingWeight_gt_tsum 0
    have hw0 : codingWeight 0 = 1 / 4 := by simp [codingWeight]; norm_num
    linarith
  let y : ℝ := 1 / 2 + tailSum
  let b0 : ℝ := (2 * y - 1) / (2 * (1 - y))
  let a : SeqR := fun _ ↦ 0
  let b : SeqR := fun n ↦ if n = 0 then b0 else -1
  have hsig0 : codingSigmoid 0 = 1 / 2 := by simp [codingSigmoid]
  have hsigm1 : codingSigmoid (-1) = 1 / 4 := by
    simp only [codingSigmoid, abs_neg, abs_one]
    norm_num
  have hsigb0 : codingSigmoid b0 = y := by
    have hy1 : 1 / 2 < y := by dsimp [y]; linarith
    have hy2 : y < 1 := by dsimp [y]; linarith
    exact codingSigmoid_inv_right hy1 hy2
  have hab_eq : codingMap a = codingMap b := by
    simp only [codingMap]
    rw [← (summable_codingWeight_term a).sum_add_tsum_nat_add 1,
      ← (summable_codingWeight_term b).sum_add_tsum_nat_add 1,
      Finset.sum_range_one, Finset.sum_range_one]
    have ha0 : a 0 = 0 := rfl
    have hb0' : b 0 = b0 := rfl
    have ha_tail : (∑' k : ℕ, codingWeight (k + 1) * codingSigmoid (a (k + 1))) =
        (1 / 2 : ℝ) * tailSum := by
      have heq : (fun k : ℕ ↦ codingWeight (k + 1) * codingSigmoid (a (k + 1))) =
          fun k : ℕ ↦ (1 / 2 : ℝ) * codingWeight (0 + 1 + k) := by
        ext k
        simp only [a, hsig0]
        rw [show k + 1 = 0 + 1 + k by omega]
        ring
      rw [heq, tsum_mul_left]
    have hb_tail : (∑' k : ℕ, codingWeight (k + 1) * codingSigmoid (b (k + 1))) =
        (1 / 4 : ℝ) * tailSum := by
      have heq : (fun k : ℕ ↦ codingWeight (k + 1) * codingSigmoid (b (k + 1))) =
          fun k : ℕ ↦ (1 / 4 : ℝ) * codingWeight (0 + 1 + k) := by
        ext k
        have hne : k + 1 ≠ 0 := by omega
        simp only [b, hne, ↓reduceIte, hsigm1]
        rw [show k + 1 = 0 + 1 + k by omega]
        ring
      rw [heq, tsum_mul_left]
    rw [ha0, hb0', hsig0, hsigb0, ha_tail, hb_tail]
    have hw0 : codingWeight 0 = 1 / 4 := by simp [codingWeight]; norm_num
    dsimp [y]
    rw [hw0]
    ring
  have hzero : (0 : ℝ) = b0 := congr_fun (hinj hab_eq) 0
  have hsig_eq : codingSigmoid 0 = codingSigmoid b0 := congrArg codingSigmoid hzero
  rw [hsig0, hsigb0] at hsig_eq
  dsimp [y] at hsig_eq
  linarith

/-! ### Repaired Injective Binary-Interleaved Coding Map -/

/-- Canonical $j$-th binary digit $\lfloor 2^{j+1} y \rfloor \bmod 2 \in \{0, 1\}$ for
$y \in [0, 1)$. -/
noncomputable def binDigit (y : ℝ) (j : ℕ) : ℕ :=
  Nat.floor (y * (2 : ℝ) ^ (j + 1)) % 2

/-- Interleaved binary digit $d_{\pi(k)_2}(\sigma(a_{\pi(k)_1}))$ of a sequence $a$. -/
noncomputable def seqBinDigit (a : SeqR) (k : ℕ) : ℕ :=
  binDigit (codingSigmoid (a (Nat.unpair k).1)) (Nat.unpair k).2

private lemma seqBinDigit_le_one (a : SeqR) (k : ℕ) : seqBinDigit a k ≤ 1 :=
  Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))

private lemma floor_mul_two_pow_succ {y : ℝ} (hy0 : 0 ≤ y) (j : ℕ) :
    Nat.floor (y * (2 : ℝ) ^ (j + 1)) = 2 * Nat.floor (y * (2 : ℝ) ^ j) + binDigit y j := by
  set z : ℝ := y * (2 : ℝ) ^ j
  have hz0 : 0 ≤ z := mul_nonneg hy0 (pow_nonneg (by norm_num) j)
  set m : ℕ := Nat.floor z
  have hm_le : (m : ℝ) ≤ z := Nat.floor_le hz0
  have hz_lt : z < (m : ℝ) + 1 := Nat.lt_floor_add_one z
  have h2z : y * (2 : ℝ) ^ (j + 1) = 2 * z := by
    simp only [z, pow_succ]
    ring
  simp only [binDigit, h2z]
  by_cases hhalf : 2 * z < ((2 * m + 1 : ℕ) : ℝ)
  · have hhalf' : 2 * z < ((2 * m : ℕ) : ℝ) + 1 := by push_cast at hhalf ⊢; exact hhalf
    have hfl : Nat.floor (2 * z) = 2 * m := by
      rw [Nat.floor_eq_iff (by linarith)]
      refine ⟨?_, hhalf'⟩
      push_cast
      linarith
    rw [hfl]
    omega
  · push Not at hhalf
    have hfl : Nat.floor (2 * z) = 2 * m + 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      refine ⟨hhalf, ?_⟩
      push_cast
      linarith
    rw [hfl]
    omega

private lemma floor_mul_two_pow_eq_of_binDigit_eq {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Ico (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ico (0 : ℝ) 1)
    (hd : ∀ j : ℕ, binDigit y₁ j = binDigit y₂ j) (j : ℕ) :
    Nat.floor (y₁ * (2 : ℝ) ^ j) = Nat.floor (y₂ * (2 : ℝ) ^ j) := by
  induction j with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [Nat.floor_eq_zero.mpr hy₁.2, Nat.floor_eq_zero.mpr hy₂.2]
  | succ j ih =>
    rw [floor_mul_two_pow_succ hy₁.1 j, floor_mul_two_pow_succ hy₂.1 j, ih, hd j]

private lemma binDigit_injective_on_Ico {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Set.Ico (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Ico (0 : ℝ) 1)
    (hd : ∀ j : ℕ, binDigit y₁ j = binDigit y₂ j) :
    y₁ = y₂ := by
  by_contra hne
  have habs_pos : 0 < |y₁ - y₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / |y₁ - y₂|)
  have hpow : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := N))
  have hgt1 : 1 < |y₁ - y₂| * (2 : ℝ) ^ N := by
    have h1 : 1 < (N : ℝ) * |y₁ - y₂| := (div_lt_iff₀ habs_pos).mp hN
    nlinarith
  have hfl := floor_mul_two_pow_eq_of_binDigit_eq hy₁ hy₂ hd N
  set m : ℕ := Nat.floor (y₁ * (2 : ℝ) ^ N)
  have h1_le : (m : ℝ) ≤ y₁ * (2 : ℝ) ^ N :=
    Nat.floor_le (mul_nonneg hy₁.1 (pow_nonneg (by norm_num) N))
  have h1_lt : y₁ * (2 : ℝ) ^ N < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2_le : (m : ℝ) ≤ y₂ * (2 : ℝ) ^ N := by
    rw [hfl]
    exact Nat.floor_le (mul_nonneg hy₂.1 (pow_nonneg (by norm_num) N))
  have h2_lt : y₂ * (2 : ℝ) ^ N < (m : ℝ) + 1 := by
    rw [hfl]
    exact Nat.lt_floor_add_one _
  have hdiff_lt : |y₁ - y₂| * (2 : ℝ) ^ N < 1 := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ N := pow_pos (by norm_num) N
    rw [← abs_of_pos h2pos, ← abs_mul, sub_mul, abs_lt]
    constructor <;> linarith
  linarith

/-- Constructive binary-interleaved coding map $\widetilde{\Phi} : Seq(\mathbb{R}) \to (0, 1)$
repairing the continuous sum $\Phi$:
$$\widetilde{\Phi}(a) := \frac{1}{4} + \sum_{k=0}^\infty 4^{-(k+1)}
  d_{\pi(k)_2}(\sigma(a_{\pi(k)_1})).$$ -/
noncomputable def repairedCodingMap (a : SeqR) : ℝ :=
  1 / 4 + ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * (seqBinDigit a k : ℝ)

private lemma summable_repairedCodingTerm (a : SeqR) :
    Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1) * (seqBinDigit a k : ℝ)) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hgeom
  have hdig : (seqBinDigit a k : ℝ) ≤ 1 := by exact_mod_cast seqBinDigit_le_one a k
  calc
    (1 / 4 : ℝ) ^ (k + 1) * (seqBinDigit a k : ℝ)
      ≤ (1 / 4 : ℝ) ^ (k + 1) * 1 := mul_le_mul_of_nonneg_left hdig (by positivity)
    _ = (1 / 4 : ℝ) ^ (k + 1) := mul_one _

/-- $\widetilde{\Phi}(a) \in (0, 1)$ for every sequence $a \in Seq(\mathbb{R})$. -/
theorem repairedCodingMap_mem_Ioo (a : SeqR) : repairedCodingMap a ∈ Set.Ioo (0 : ℝ) 1 := by
  have hs := summable_repairedCodingTerm a
  have hnonneg : 0 ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * (seqBinDigit a k : ℝ) :=
    tsum_nonneg fun _ ↦ by positivity
  have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
  have hle : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * (seqBinDigit a k : ℝ) ≤ 1 / 3 := by
    have hts := hs.tsum_le_tsum (fun k ↦ ?_) hgeom
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
        at hts
      linarith
    · have hdig : (seqBinDigit a k : ℝ) ≤ 1 := by exact_mod_cast seqBinDigit_le_one a k
      have hp : (1 / 4 : ℝ) ^ (k + 1) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by ring
      rw [hp]
      calc
        (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k * (seqBinDigit a k : ℝ)
          ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hdig (by positivity)
        _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := mul_one _
  simp only [Set.mem_Ioo, repairedCodingMap]
  exact ⟨by linarith, by linarith⟩

private lemma tail_base4_bound (a : SeqR) (m : ℕ) :
    0 ≤ (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + (m + 1) + 1) * (seqBinDigit a (k + (m + 1)) : ℝ)) ∧
    (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + (m + 1) + 1) * (seqBinDigit a (k + (m + 1)) : ℝ)) ≤
      (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) := by
  have hsum : Summable (fun k : ℕ ↦
      (1 / 4 : ℝ) ^ (k + (m + 1) + 1) * (seqBinDigit a (k + (m + 1)) : ℝ)) :=
    (summable_nat_add_iff (m + 1)).mpr (summable_repairedCodingTerm a)
  refine ⟨tsum_nonneg fun _ ↦ by positivity, ?_⟩
  have hgeom : Summable (fun k : ℕ ↦ ((1 / 4 : ℝ) ^ (m + 2)) * (1 / 4 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
  have hts := hsum.tsum_le_tsum (fun k ↦ ?_) hgeom
  · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
      at hts
    have hp : (1 / 4 : ℝ) ^ (m + 2) * (1 - (1 / 4 : ℝ))⁻¹ =
        (1 / 3 : ℝ) * (1 / 4 : ℝ) ^ (m + 1) := by
      rw [pow_succ']
      norm_num
      ring
    linarith
  · have hdk : (seqBinDigit a (k + (m + 1)) : ℝ) ≤ 1 := by
      exact_mod_cast seqBinDigit_le_one a (k + (m + 1))
    have hp : (1 / 4 : ℝ) ^ (k + (m + 1) + 1) = (1 / 4 : ℝ) ^ (m + 2) * (1 / 4 : ℝ) ^ k := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp]
    calc
      (1 / 4 : ℝ) ^ (m + 2) * (1 / 4 : ℝ) ^ k * (seqBinDigit a (k + (m + 1)) : ℝ)
        ≤ (1 / 4 : ℝ) ^ (m + 2) * (1 / 4 : ℝ) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hdk (by positivity)
      _ = (1 / 4 : ℝ) ^ (m + 2) * (1 / 4 : ℝ) ^ k := mul_one _

/-- Injectivity of the repaired coding map $\widetilde{\Phi} : Seq(\mathbb{R}) \to (0, 1)$. -/
theorem repairedCodingMap_injective : Function.Injective repairedCodingMap := by
  intro a b hab
  have hd_eq : ∀ k : ℕ, seqBinDigit a k = seqBinDigit b k := by
    by_contra hne
    push Not at hne
    classical
    let m := Nat.find hne
    have hm_ne : seqBinDigit a m ≠ seqBinDigit b m := Nat.find_spec hne
    have hm_lt : ∀ k < m, seqBinDigit a k = seqBinDigit b k :=
      fun k hk ↦ not_not.mp (Nat.find_min hne hk)
    have hsa := summable_repairedCodingTerm a
    have hsb := summable_repairedCodingTerm b
    have hsum_eq : ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ (i + 1) * (seqBinDigit a i : ℝ) =
        ∑ i ∈ Finset.range m, (1 / 4 : ℝ) ^ (i + 1) * (seqBinDigit b i : ℝ) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hm_lt i (Finset.mem_range.mp hi)]
    have h1 : ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * (seqBinDigit a k : ℝ) =
        ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * (seqBinDigit b k : ℝ) := by
      simp only [repairedCodingMap] at hab
      linarith
    rw [← hsa.sum_add_tsum_nat_add (m + 1), ← hsb.sum_add_tsum_nat_add (m + 1),
      Finset.sum_range_succ, Finset.sum_range_succ, hsum_eq] at h1
    have hdiff : (1 / 4 : ℝ) ^ (m + 1) * ((seqBinDigit a m : ℝ) - (seqBinDigit b m : ℝ)) =
        (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + (m + 1) + 1) * (seqBinDigit b (k + (m + 1)) : ℝ)) -
        (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + (m + 1) + 1) * (seqBinDigit a (k + (m + 1)) : ℝ)) := by
      linarith
    have hdA_lt : seqBinDigit a m < 2 := Nat.mod_lt _ (by norm_num)
    have hdB_lt : seqBinDigit b m < 2 := Nat.mod_lt _ (by norm_num)
    have habs_diff : 1 ≤ |(seqBinDigit a m : ℝ) - (seqBinDigit b m : ℝ)| := by
      have : (seqBinDigit a m = 0 ∧ seqBinDigit b m = 1) ∨
          (seqBinDigit a m = 1 ∧ seqBinDigit b m = 0) := by omega
      rcases this with ⟨h0, h1'⟩ | ⟨h1', h0⟩ <;> simp [h0, h1']
    have hbA := tail_base4_bound a m
    have hbB := tail_base4_bound b m
    have hp : 0 < (1 / 4 : ℝ) ^ (m + 1) := pow_pos (by norm_num) (m + 1)
    have hmul : (1 / 4 : ℝ) ^ (m + 1) ≤
        |(1 / 4 : ℝ) ^ (m + 1) * ((seqBinDigit a m : ℝ) - (seqBinDigit b m : ℝ))| := by
      rw [abs_mul, abs_of_pos hp]
      calc
        (1 / 4 : ℝ) ^ (m + 1) = (1 / 4 : ℝ) ^ (m + 1) * 1 := (mul_one _).symm
        _ ≤ (1 / 4 : ℝ) ^ (m + 1) * |(seqBinDigit a m : ℝ) - (seqBinDigit b m : ℝ)| :=
          mul_le_mul_of_nonneg_left habs_diff (le_of_lt hp)
    rw [hdiff] at hmul
    rcases le_abs.mp hmul with hge | hle
    · linarith [hbB.2, hbA.1]
    · linarith [hbB.2, hbA.1]
  ext n
  apply codingSigmoid_injective
  refine binDigit_injective_on_Ico
    ⟨le_of_lt (codingSigmoid_mem_Ioo (a n)).1, (codingSigmoid_mem_Ioo (a n)).2⟩
    ⟨le_of_lt (codingSigmoid_mem_Ioo (b n)).1, (codingSigmoid_mem_Ioo (b n)).2⟩ fun j ↦ ?_
  have hpair := hd_eq (Nat.pair n j)
  simpa [seqBinDigit, Nat.unpair_pair] using hpair

/-! ### Theorem 3.4: Constructive Injections between Blocks and Macroscale Matrix $U$ -/

private lemma limInf_limSup_even_odd_convergent {s : SeqR} {α β : ℝ} (hαβ : α ≤ β)
    (he : Filter.Tendsto (fun k ↦ s (2 * k)) Filter.atTop (nhds α))
    (ho : Filter.Tendsto (fun k ↦ s (2 * k + 1)) Filter.atTop (nhds β)) :
    limInfSeq s = (α : EReal) ∧ limSupSeq s = (β : EReal) := by
  have h1_le : limInfSeq s ≤ (α : EReal) := by
    refine le_of_forall_gt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hc).elim
    | top =>
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp he 1 zero_lt_one
      have hf : ∃ᶠ n in Filter.atTop, s n ≤ α + 1 := by
        rw [Filter.frequently_atTop]
        intro N
        refine ⟨2 * max K N, by omega, ?_⟩
        have hd := hK (max K N) (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at hd
        linarith [hd.1, hd.2]
      exact lt_of_le_of_lt (limInfSeq_le_of_frequently_le hf) (EReal.coe_lt_top (α + 1))
    | coe r =>
      have har : α < r := EReal.coe_lt_coe_iff.mp hc
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp he ((r - α) / 2) (by linarith)
      have hf : ∃ᶠ n in Filter.atTop, s n ≤ α + (r - α) / 2 := by
        rw [Filter.frequently_atTop]
        intro N
        let k := max K N
        refine ⟨2 * k, by omega, ?_⟩
        have hd := hK k (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at hd
        linarith [hd.1, hd.2]
      exact lt_of_le_of_lt (limInfSeq_le_of_frequently_le hf)
        (EReal.coe_lt_coe_iff.mpr (by linarith))
  have h1_ge : (α : EReal) ≤ limInfSeq s := by
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | top => exact (not_lt_of_ge le_top hc).elim
    | bot =>
      refine lt_of_lt_of_le (EReal.bot_lt_coe (α - 1)) (le_limInfSeq_of_eventually_ge ?_)
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp he 1 zero_lt_one
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ho 1 zero_lt_one
      rw [Filter.eventually_atTop]
      refine ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        rw [hne]
        have hd := hK₁ (n / 2) (by omega)
        rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1, hd.2]
      · have hne : n = 2 * (n / 2) + 1 := by omega
        rw [hne]
        have hd := hK₂ (n / 2) (by omega)
        rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1, hd.2]
    | coe r =>
      have hra : r < α := EReal.coe_lt_coe_iff.mp hc
      let ε := (α - r) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp he ε hε
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ho ε hε
      have hev : ∀ᶠ n in Filter.atTop, r + ε ≤ s n := by
        rw [Filter.eventually_atTop]
        refine ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
        rcases Nat.mod_two_eq_zero_or_one n with hm | hm
        · have hne : n = 2 * (n / 2) := by omega
          rw [hne]
          have hd := hK₁ (n / 2) (by omega)
          rw [Real.dist_eq, abs_lt] at hd; dsimp [ε] at hd ⊢; linarith [hd.1, hd.2]
        · have hne : n = 2 * (n / 2) + 1 := by omega
          rw [hne]
          have hd := hK₂ (n / 2) (by omega)
          rw [Real.dist_eq, abs_lt] at hd; dsimp [ε] at hd ⊢; linarith [hd.1, hd.2]
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))
        (le_limInfSeq_of_eventually_ge hev)
  have h2_ge : (β : EReal) ≤ limSupSeq s := by
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | top => exact (not_lt_of_ge le_top hc).elim
    | bot =>
      have hbot : (⊥ : EReal) < (α : EReal) := EReal.bot_lt_coe α
      have h1 : (α : EReal) ≤ limSupSeq s :=
        le_trans h1_ge (prop2_3_limInfSeq_le_limSupSeq s)
      exact lt_of_lt_of_le hbot h1
    | coe r =>
      have hrβ : r < β := EReal.coe_lt_coe_iff.mp hc
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp ho ((β - r) / 2) (by linarith)
      have hf : ∃ᶠ n in Filter.atTop, r + (β - r) / 2 ≤ s n := by
        rw [Filter.frequently_atTop]
        intro N
        let k := max K N
        refine ⟨2 * k + 1, by omega, ?_⟩
        have hd := hK k (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1, hd.2]
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith))
        (le_limSupSeq_of_frequently_ge hf)
  have h2_le : limSupSeq s ≤ (β : EReal) := by
    refine le_of_forall_gt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hc).elim
    | top =>
      refine lt_of_le_of_lt (limSupSeq_le_of_eventually_le ?_) (EReal.coe_lt_top (β + 1))
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp he 1 zero_lt_one
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ho 1 zero_lt_one
      rw [Filter.eventually_atTop]
      refine ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        rw [hne]
        have hd := hK₁ (n / 2) (by omega)
        rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1, hd.2]
      · have hne : n = 2 * (n / 2) + 1 := by omega
        rw [hne]
        have hd := hK₂ (n / 2) (by omega)
        rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1, hd.2]
    | coe r =>
      have hβr : β < r := EReal.coe_lt_coe_iff.mp hc
      let ε := (r - β) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp he ε hε
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp ho ε hε
      have hev : ∀ᶠ n in Filter.atTop, s n ≤ β + ε := by
        rw [Filter.eventually_atTop]
        refine ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
        rcases Nat.mod_two_eq_zero_or_one n with hm | hm
        · have hne : n = 2 * (n / 2) := by omega
          rw [hne]
          have hd := hK₁ (n / 2) (by omega)
          rw [Real.dist_eq, abs_lt] at hd; dsimp [ε] at hd ⊢; linarith [hd.1, hd.2]
        · have hne : n = 2 * (n / 2) + 1 := by omega
          rw [hne]
          have hd := hK₂ (n / 2) (by omega)
          rw [Real.dist_eq, abs_lt] at hd; dsimp [ε] at hd ⊢; linarith [hd.1, hd.2]
      exact lt_of_le_of_lt (limSupSeq_le_of_eventually_le hev)
        (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))
  exact ⟨le_antisymm h1_le h1_ge, le_antisymm h2_le h2_ge⟩

private lemma limInf_limSup_even_convergent_odd_atTop {s : SeqR} {α : ℝ}
    (he : Filter.Tendsto (fun k ↦ s (2 * k)) Filter.atTop (nhds α))
    (ho : Filter.Tendsto (fun k ↦ s (2 * k + 1)) Filter.atTop Filter.atTop) :
    limInfSeq s = (α : EReal) ∧ limSupSeq s = ⊤ := by
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h2 : limSupSeq s = ⊤ := limSupSeq_eq_top_of_subseq_atTop hodd ho
  have h1_le : limInfSeq s ≤ (α : EReal) := by
    refine le_of_forall_gt fun c hc ↦ ?_
    induction c using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hc).elim
    | top =>
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp he 1 zero_lt_one
      have hf : ∃ᶠ n in Filter.atTop, s n ≤ α + 1 := by
        rw [Filter.frequently_atTop]
        intro N
        refine ⟨2 * max K N, by omega, ?_⟩
        have hd := hK (max K N) (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at hd
        linarith [hd.1, hd.2]
      exact lt_of_le_of_lt (limInfSeq_le_of_frequently_le hf) (EReal.coe_lt_top (α + 1))
    | coe r =>
      have har : α < r := EReal.coe_lt_coe_iff.mp hc
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp he ((r - α) / 2) (by linarith)
      have hf : ∃ᶠ n in Filter.atTop, s n ≤ α + (r - α) / 2 := by
        rw [Filter.frequently_atTop]
        intro N
        let k := max K N
        refine ⟨2 * k, by omega, ?_⟩
        have hd := hK k (le_max_left _ _)
        rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1, hd.2]
      exact lt_of_le_of_lt (limInfSeq_le_of_frequently_le hf)
        (EReal.coe_lt_coe_iff.mpr (by linarith))
  have h1_ge : (α : EReal) ≤ limInfSeq s := by
    refine le_of_forall_lt fun c hc ↦ ?_
    induction c using EReal.rec with
    | top => exact (not_lt_of_ge le_top hc).elim
    | bot =>
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp he 1 zero_lt_one
      obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (ho.eventually (Filter.eventually_ge_atTop α))
      have hev : ∀ᶠ n in Filter.atTop, α - 1 ≤ s n := by
        rw [Filter.eventually_atTop]
        refine ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
        rcases Nat.mod_two_eq_zero_or_one n with hm | hm
        · have hne : n = 2 * (n / 2) := by omega
          rw [hne]
          have hd := hK₁ (n / 2) (by omega)
          rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1, hd.2]
        · have hne : n = 2 * (n / 2) + 1 := by omega
          rw [hne]
          have := hK₂ (n / 2) (by omega); linarith
      exact lt_of_lt_of_le (EReal.bot_lt_coe (α - 1)) (le_limInfSeq_of_eventually_ge hev)
    | coe r =>
      have hra : r < α := EReal.coe_lt_coe_iff.mp hc
      let ε := (α - r) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp he ε hε
      obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (ho.eventually (Filter.eventually_ge_atTop α))
      have hev : ∀ᶠ n in Filter.atTop, r + ε ≤ s n := by
        rw [Filter.eventually_atTop]
        refine ⟨2 * max K₁ K₂ + 2, fun n hn ↦ ?_⟩
        rcases Nat.mod_two_eq_zero_or_one n with hm | hm
        · have hne : n = 2 * (n / 2) := by omega
          rw [hne]
          have hd := hK₁ (n / 2) (by omega)
          rw [Real.dist_eq, abs_lt] at hd; dsimp [ε] at hd ⊢; linarith [hd.1, hd.2]
        · have hne : n = 2 * (n / 2) + 1 := by omega
          rw [hne]
          have := hK₂ (n / 2) (by omega); dsimp [ε]; linarith
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp [ε]; linarith))
        (le_limInfSeq_of_eventually_ge hev)
  exact ⟨le_antisymm h1_le h1_ge, h2⟩

/-- The constructive target-block map $T_X : Seq(\mathbb{R}) \to Seq(\mathbb{R})$ from the proof of
Theorem 3.4 (`preprintarticle.tex:688-742`), evaluated using the injective code
$c(a) = \widetilde{\Phi}(a) \in (0, 1)$. -/
noncomputable def macroMap (X : Block) (a : SeqR) : SeqR :=
  let c := repairedCodingMap a
  match X with
  | .G => fun _ ↦ c
  | .F => fun n ↦ ((n + 1 : ℕ) : ℝ) + c
  | .E => fun n ↦ -((n + 1 : ℕ) : ℝ) - c
  | .D => fun n ↦
      if n % 2 = 0 then ((n / 2 + 1 : ℕ) : ℝ) + c else -((n / 2 + 1 : ℕ) : ℝ) - c
  | .C => fun n ↦
      if n % 2 = 0 then c + 1 / ((n / 2 + 1 : ℕ) : ℝ) else ((n / 2 + 1 : ℕ) : ℝ)
  | .B => fun n ↦
      if n % 2 = 0 then c + 1 / ((n / 2 + 1 : ℕ) : ℝ)
      else (c + 1) - 1 / ((n / 2 + 1 : ℕ) : ℝ)
  | .A => fun n ↦
      if n % 2 = 0 then c - 1 / ((n / 2 + 1 : ℕ) : ℝ) else -((n / 2 + 1 : ℕ) : ℝ)

/-- Theorem 3.4, Step 1: for every $X \in \{A, B, C, D, E, F, G\}$ and $a \in Seq(\mathbb{R})$,
$T_X(a) \in X$. -/
theorem macroMap_mem_block (X : Block) (a : SeqR) : macroMap X a ∈ blockSet X := by
  let c := repairedCodingMap a
  have htwo : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hodd : Filter.Tendsto (fun k : ℕ ↦ 2 * k + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hcast1 : Filter.Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  cases X
  · -- Target A: L₁ = -∞, L₂ = c
    have he : Filter.Tendsto (fun k ↦ (-macroMap Block.A a) (2 * k))
        Filter.atTop (nhds (-c)) := by
      have hsub : (fun k ↦ (-macroMap Block.A a) (2 * k)) =
          fun k ↦ -c + 1 / ((k + 1 : ℕ) : ℝ) := by
        ext k
        have hm : (2 * k) % 2 = 0 := by omega
        have hd : (2 * k) / 2 = k := by omega
        simp only [Pi.neg_apply, macroMap, c, hm, ↓reduceIte, hd]
        ring
      rw [hsub]
      simpa using (tendsto_const_nhds (x := -c)).add hinv
    have ho : Filter.Tendsto (fun k ↦ (-macroMap Block.A a) (2 * k + 1))
        Filter.atTop Filter.atTop := by
      have hsub : (fun k ↦ (-macroMap Block.A a) (2 * k + 1)) =
          fun k ↦ ((k + 1 : ℕ) : ℝ) := by
        ext k
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp only [Pi.neg_apply, macroMap, hm, ↓reduceIte, hd, neg_neg]
      rw [hsub]
      exact hcast1
    obtain ⟨h1, h2⟩ := limInf_limSup_even_convergent_odd_atTop he ho
    refine ⟨?_, c, ?_⟩
    · have hnn : -(-macroMap Block.A a) = macroMap Block.A a := neg_neg _
      rw [← hnn, limInfSeq_neg, h2, EReal.neg_top]
    · have hnn : -(-macroMap Block.A a) = macroMap Block.A a := neg_neg _
      rw [← hnn, limSupSeq_neg, h1, ← EReal.coe_neg, neg_neg]
  · -- Target B: L₁ = c < L₂ = c + 1
    have he : Filter.Tendsto (fun k ↦ macroMap Block.B a (2 * k)) Filter.atTop (nhds c) := by
      have hsub : (fun k ↦ macroMap Block.B a (2 * k)) =
          fun k ↦ c + 1 / ((k + 1 : ℕ) : ℝ) := by
        ext k
        have hm : (2 * k) % 2 = 0 := by omega
        have hd : (2 * k) / 2 = k := by omega
        simp only [macroMap, c, hm, ↓reduceIte, hd]
      rw [hsub]
      simpa using (tendsto_const_nhds (x := c)).add hinv
    have ho : Filter.Tendsto (fun k ↦ macroMap Block.B a (2 * k + 1))
        Filter.atTop (nhds (c + 1)) := by
      have hsub : (fun k ↦ macroMap Block.B a (2 * k + 1)) =
          fun k ↦ (c + 1) - 1 / ((k + 1 : ℕ) : ℝ) := by
        ext k
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp only [macroMap, c, hm, ↓reduceIte, hd]
      rw [hsub]
      simpa using (tendsto_const_nhds (x := c + 1)).sub hinv
    obtain ⟨h1, h2⟩ := limInf_limSup_even_odd_convergent (by linarith) he ho
    exact ⟨c, c + 1, by linarith, h1, h2⟩
  · -- Target C: L₁ = c, L₂ = +∞
    have he : Filter.Tendsto (fun k ↦ macroMap Block.C a (2 * k)) Filter.atTop (nhds c) := by
      have hsub : (fun k ↦ macroMap Block.C a (2 * k)) =
          fun k ↦ c + 1 / ((k + 1 : ℕ) : ℝ) := by
        ext k
        have hm : (2 * k) % 2 = 0 := by omega
        have hd : (2 * k) / 2 = k := by omega
        simp only [macroMap, c, hm, ↓reduceIte, hd]
      rw [hsub]
      simpa using (tendsto_const_nhds (x := c)).add hinv
    have ho : Filter.Tendsto (fun k ↦ macroMap Block.C a (2 * k + 1))
        Filter.atTop Filter.atTop := by
      have hsub : (fun k ↦ macroMap Block.C a (2 * k + 1)) =
          fun k ↦ ((k + 1 : ℕ) : ℝ) := by
        ext k
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp only [macroMap, hm, ↓reduceIte, hd]
      rw [hsub]
      exact hcast1
    obtain ⟨h1, h2⟩ := limInf_limSup_even_convergent_odd_atTop he ho
    exact ⟨⟨c, h1⟩, h2⟩
  · -- Target D: L₁ = -∞, L₂ = +∞
    refine ⟨?_, ?_⟩
    · refine limInfSeq_eq_bot_of_subseq_atBot hodd ?_
      have hsub : (macroMap Block.D a ∘ fun k ↦ 2 * k + 1) =
          fun k ↦ -(((k + 1 : ℕ) : ℝ) + c) := by
        ext k
        have hm : (2 * k + 1) % 2 ≠ 0 := by omega
        have hd : (2 * k + 1) / 2 = k := by omega
        simp only [Function.comp_apply, macroMap, c, hm, ↓reduceIte, hd]
        ring
      rw [hsub]
      exact Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_atTop_add_const_right _ c hcast1)
    · refine limSupSeq_eq_top_of_subseq_atTop htwo ?_
      have hsub : (macroMap Block.D a ∘ fun k ↦ 2 * k) =
          fun k ↦ ((k + 1 : ℕ) : ℝ) + c := by
        ext k
        have hm : (2 * k) % 2 = 0 := by omega
        have hd : (2 * k) / 2 = k := by omega
        simp only [Function.comp_apply, macroMap, c, hm, ↓reduceIte, hd]
      rw [hsub]
      exact Filter.tendsto_atTop_add_const_right _ c hcast1
  · -- Target E: L₁ = L₂ = -∞
    refine limInf_limSup_eq_bot_of_tendsto_atBot ?_
    have hsub : macroMap Block.E a = fun n ↦ -(((n + 1 : ℕ) : ℝ) + c) := by
      ext n; simp only [macroMap, c]; ring
    rw [hsub]
    exact Filter.tendsto_neg_atTop_atBot.comp
      (Filter.tendsto_atTop_add_const_right _ c hcast1)
  · -- Target F: L₁ = L₂ = +∞
    refine limInf_limSup_eq_top_of_tendsto_atTop ?_
    exact Filter.tendsto_atTop_add_const_right _ c hcast1
  · -- Target G: L₁ = L₂ = c
    obtain ⟨h1, h2⟩ := thm2_4_of_tendsto (tendsto_const_nhds (x := c))
    exact ⟨c, h1, h2⟩

/-- Theorem 3.4, Step 2: for every $X \in \{A, B, C, D, E, F, G\}$, the map
$T_X : Seq(\mathbb{R}) \to Seq(\mathbb{R})$ is injective. -/
theorem macroMap_injective (X : Block) : Function.Injective (macroMap X) := by
  intro a b hab
  have h0 := congr_fun hab 0
  apply repairedCodingMap_injective
  cases X <;> simp only [macroMap, Nat.zero_mod, Nat.zero_div, ↓reduceIte, zero_add] at h0 <;>
    linarith

/-- Theorem 3.4, Step 3: constructive injective map
$T_{(Y, X)} : Y \hookrightarrow X$ for any two distinct blocks $Y \neq X$. -/
noncomputable def macroBlockInj {Y X : Block} (_hYX : Y ≠ X) : blockSet Y ↪ blockSet X where
  toFun y := ⟨macroMap X y.1, macroMap_mem_block X y.1⟩
  inj' _ _ h := Subtype.ext (macroMap_injective X (Subtype.ext_iff.mp h))

/-- Macroscale adjacency matrix $U = [u_{XY}]$ (`\label{matrix-u}`, Eq. 12), with $u_{XY} = 1$
for $X \neq Y$ and $u_{XX} = 0$. -/
def macroMatrix : Matrix Block Block ℕ :=
  Matrix.of fun X Y ↦ if X ≠ Y then 1 else 0

/-- There are 42 directed macroscale edges in $U$ (`Remark 3.5` / `Remark 3.11`). -/
theorem macroMatrix_sum_eq : ∑ X : Block, ∑ Y : Block, macroMatrix X Y = 42 := by
  decide

/-- Remark 3.6: any two blocks $X, Y \in \{A, B, C, D, E, F, G\}$ have the
same cardinality via Cantor–Bernstein applied to $T_{(Y, X)}$ and $T_{(X, Y)}$. -/
theorem rema3_6_card_eq (X Y : Block) : #(blockSet Y) = #(blockSet X) := by
  by_cases hXY : Y = X
  · subst hXY; rfl
  · exact le_antisymm
      (Cardinal.mk_le_of_injective (macroBlockInj hXY).injective)
      (Cardinal.mk_le_of_injective (macroBlockInj (Ne.symm hXY)).injective)

end Papers.arxiv_2511_21751
