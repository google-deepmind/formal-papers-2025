module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahadi Ddamulira, "Tribonacci-Lucas numbers
   that are palindromic concatenations of two distinct repdigits", arXiv:2509.05984,
   https://arxiv.org/abs/2509.05984. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.Repdigit
public import PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio
public import Mathlib.Data.List.Palindrome

/-!
# Tribonacci-Lucas Sequence, Repdigit Palindromes, and Verified Low-Range Search

This module formalizes the Tribonacci-Lucas sequence, repdigit and palindromic concatenation
identities, canonical bridges to `PaperLib.LinearRecurrence.tribonacciRec`, `Nat.repunit`,
`Nat.IsRepdigit`, and `IsPalindromicInBase`, and the verified low-range decimal search for Mahadi
Ddamulira's paper *Tribonacci-Lucas numbers that are palindromic concatenations of two distinct
repdigits* (`arXiv:2509.05984v1`). All results in this module rely solely on standard Lean axioms.

## Main declarations

- `Papers.arxiv_2509_05984.tribonacciLucas`: the Tribonacci-Lucas sequence $S_0 = 3$, $S_1 = 1$,
  $S_2 = 3$, $S_{n+3} = S_{n+2} + S_{n+1} + S_n$, with positivity, strict monotonicity on
  $[2, \infty)$, and `LinearRecurrence.tribonacciRec` solution bridges.
- `Papers.arxiv_2509_05984.repdigit`, `Papers.arxiv_2509_05984.palinRepdigitConcat`,
  `Papers.arxiv_2509_05984.IsPalinTwoDistinctRepdigits`: base-$10$ repdigits, palindromic
  concatenations, `Nat.repunit`, `Nat.IsRepdigit`, `Nat.IsPalindromicInBase`, and `Nat.digits 10`
  characterizations, Eq. (3), and decimal magnitude bounds.
- `Papers.arxiv_2509_05984.tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_500`,
  `Papers.arxiv_2509_05984.tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_660`: verified
  classification showing that $S_8 = 131$ is the unique solution up to $n \le 500$ and $n \le 660$.

## Source correspondence

- Section 1, lines 32–43: `Papers.arxiv_2509_05984.tribonacciLucas`,
  `Papers.arxiv_2509_05984.tribonacciLucas_initial_terms`,
  `Papers.arxiv_2509_05984.repdigit`, `Papers.arxiv_2509_05984.palinRepdigitConcat`,
  `Papers.arxiv_2509_05984.IsPalinTwoDistinctRepdigits`.
- Section 3.1, lines 218–220:
  `Papers.arxiv_2509_05984.tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_500`,
  `Papers.arxiv_2509_05984.tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_660`,
  `Papers.arxiv_2509_05984.isPalinTwoDistinctRepdigits_tribonacciLucas_iff_of_le_500`,
  `Papers.arxiv_2509_05984.isPalinTwoDistinctRepdigits_tribonacciLucas_iff_of_le_660`.
- Section 3.2, lines 222–228:
  `Papers.arxiv_2509_05984.palinRepdigitConcat_eq_repdigit_sum`,
  `Papers.arxiv_2509_05984.nine_mul_palinRepdigitConcat_int`,
  `Papers.arxiv_2509_05984.nine_mul_palinRepdigitConcat_real`.

## Formalization Notes

- In Section 1 (`\label{eq1}`, line 42), the displayed parameter constraints omit $d_1 \ne d_2$,
  which is stated in the main theorem ("two distinct repdigits", line 47) and in Section 3.1
  (line 219); `Papers.arxiv_2509_05984.IsPalinTwoDistinctRepdigits` includes `d₁ ≠ d₂`.
- In Section 3.1 (lines 218–219), the subsection heading writes $n \in [0, 300]$ while the body
  checks $n \le 500$ and assumes $n > 500$ thereafter; we verify both $n \le 500$ and $n \le 660$
  without requiring $\ell, m \le n$.
-/

public section

namespace Papers.arxiv_2509_05984

/-! ### 1. The Tribonacci-Lucas Sequence -/

/-- The Tribonacci-Lucas sequence $(S_n)_{n \ge 0}$ (OEIS A001644), defined by $S_0 = 3$,
$S_1 = 1$, $S_2 = 3$, and $S_{n+3} = S_{n+2} + S_{n+1} + S_n$ for all $n \ge 0$. -/
@[expose] def tribonacciLucas : ℕ → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 3
  | n + 3 => tribonacciLucas (n + 2) + tribonacciLucas (n + 1) + tribonacciLucas n

@[simp, grind =] theorem tribonacciLucas_zero : tribonacciLucas 0 = 3 := by rfl
@[simp, grind =] theorem tribonacciLucas_one : tribonacciLucas 1 = 1 := by rfl
@[simp, grind =] theorem tribonacciLucas_two : tribonacciLucas 2 = 3 := by rfl
@[simp, grind =] theorem tribonacciLucas_add_three (n : ℕ) :
    tribonacciLucas (n + 3) =
      tribonacciLucas (n + 2) + tribonacciLucas (n + 1) + tribonacciLucas n := by rfl

/-- The eighth Tribonacci-Lucas number is $S_8 = 131$. -/
theorem tribonacciLucas_eight : tribonacciLucas 8 = 131 := by rfl

/-- The first $18$ terms $(S_0, \ldots, S_{17})$ of the Tribonacci-Lucas sequence. -/
theorem tribonacciLucas_initial_terms :
    List.map tribonacciLucas (List.range 18) =
      [3, 1, 3, 7, 11, 21, 39, 71, 131, 241, 443, 815, 1499, 2757, 5071, 9327, 17155, 31553] := by
  rfl

/-- `tribonacciLucas` solves `PaperLib.LinearRecurrence.tribonacciRec ℕ`. -/
theorem isSolution_tribonacciRec_tribonacciLucas :
    (PaperLib.LinearRecurrence.tribonacciRec ℕ).IsSolution tribonacciLucas :=
  (PaperLib.LinearRecurrence.isSolution_tribonacciRec_iff tribonacciLucas).mpr
    tribonacciLucas_add_three

/-- The real cast `n ↦ (tribonacciLucas n : ℝ)` solves
`PaperLib.LinearRecurrence.tribonacciRec ℝ`. -/
theorem isSolution_tribonacciRec_tribonacciLucas_real :
    (PaperLib.LinearRecurrence.tribonacciRec ℝ).IsSolution (fun n ↦ (tribonacciLucas n : ℝ)) :=
  (PaperLib.LinearRecurrence.isSolution_tribonacciRec_iff _).mpr fun n ↦ by
    exact_mod_cast tribonacciLucas_add_three n

/-- Every Tribonacci-Lucas number is strictly positive. -/
theorem tribonacciLucas_pos (n : ℕ) : 0 < tribonacciLucas n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => decide
    | m + 3 => rw [tribonacciLucas_add_three]; have := ih m (by omega); omega

/-- For $n \ge 2$, the Tribonacci-Lucas sequence satisfies $S_n < S_{n+1}$. -/
theorem tribonacciLucas_lt_succ {n : ℕ} (hn : 2 ≤ n) :
    tribonacciLucas n < tribonacciLucas (n + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have := tribonacciLucas_pos (k + 1); have := tribonacciLucas_pos k
  rw [show 2 + k + 1 = k + 3 by omega, show 2 + k = k + 2 by omega, tribonacciLucas_add_three]
  omega

/-- The Tribonacci-Lucas sequence is strictly increasing on $\{n \in \mathbb{N} \mid 2 \le n\}$. -/
theorem tribonacciLucas_strictMonoOn : StrictMonoOn tribonacciLucas (Set.Ici 2) := by
  intro m hm n hn hmn; clear hn
  induction hmn with
  | refl => exact tribonacciLucas_lt_succ hm
  | @step k hmk ih => exact ih.trans (tribonacciLucas_lt_succ (le_trans hm (Nat.le_of_lt hmk)))

/-- If $2 \le m < n$, then $S_m < S_n$. -/
theorem tribonacciLucas_lt_tribonacciLucas {m n : ℕ} (hm : 2 ≤ m) (hmn : m < n) :
    tribonacciLucas m < tribonacciLucas n :=
  tribonacciLucas_strictMonoOn hm (le_trans hm hmn.le) hmn

/-! ### 2. Repdigits and Palindromic Concatenations -/

/-- The base-$10$ repdigit consisting of the digit `d` repeated `len` times. -/
@[expose] def repdigit (d len : ℕ) : ℕ := Nat.ofDigits 10 (List.replicate len d)
theorem repdigit_def (d len : ℕ) : repdigit d len = Nat.ofDigits 10 (List.replicate len d) := by
  rfl

@[simp, grind =] theorem repdigit_zero_right (d : ℕ) : repdigit d 0 = 0 := by rfl
@[simp, grind =] theorem repdigit_succ (d len : ℕ) :
    repdigit d (len + 1) = d + 10 * repdigit d len := by rfl

/-- Canonical expression `repdigit d len = d * Nat.repunit 10 len`. -/
theorem repdigit_eq_mul_repunit (d len : ℕ) : repdigit d len = d * Nat.repunit 10 len := by
  rw [repdigit_def, Nat.ofDigits_replicate]

/-- Closed form $9 \cdot \overline{d \cdots d} = d (10^{\mathrm{len}} - 1)$ for a base-$10$
repdigit. -/
theorem nine_mul_repdigit (d len : ℕ) : 9 * repdigit d len = d * (10 ^ len - 1) := by
  rw [repdigit_eq_mul_repunit, Nat.mul_left_comm, show (9 : ℕ) = 10 - 1 from rfl,
    Nat.sub_one_mul_repunit 10 len]

/-- Every base-$10$ repdigit with $1 \le d \le 9$ and $1 \le \mathrm{len}$ satisfies
`Nat.IsRepdigit 10`. -/
theorem isRepdigit_repdigit {d len : ℕ} (hd1 : 1 ≤ d) (hd9 : d ≤ 9) (hlen : 1 ≤ len) :
    Nat.IsRepdigit 10 (repdigit d len) :=
  Nat.isRepdigit_iff.mpr ⟨len, d, hlen, hd1, by omega, repdigit_eq_mul_repunit d len⟩

/-- The palindromic base-$10$ concatenation
$\overline{d_1 \cdots d_1 \, d_2 \cdots d_2 \, d_1 \cdots d_1}$ with outer blocks of length `ℓ`
and inner block of length `m`. -/
@[expose] def palinRepdigitConcat (d₁ d₂ ℓ m : ℕ) : ℕ :=
  Nat.ofDigits 10 (List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁)
theorem palinRepdigitConcat_def (d₁ d₂ ℓ m : ℕ) :
    palinRepdigitConcat d₁ d₂ ℓ m =
      Nat.ofDigits 10 (List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁) := by rfl

/-- Predicate asserting that `N` is a palindromic base-$10$ concatenation of two distinct
repdigits with $1 \le d_1 \le 9$, $d_2 \le 9$, $d_1 \ne d_2$, and $\ell, m \ge 1$. -/
def IsPalinTwoDistinctRepdigits (N : ℕ) : Prop :=
  ∃ d₁ d₂ ℓ m : ℕ,
    d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ d₁ ∧ d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧ N = palinRepdigitConcat d₁ d₂ ℓ m

@[simp, grind =] theorem isPalinTwoDistinctRepdigits_iff {N : ℕ} :
    IsPalinTwoDistinctRepdigits N ↔
      ∃ d₁ d₂ ℓ m : ℕ, d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ d₁ ∧ d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
        N = palinRepdigitConcat d₁ d₂ ℓ m := by rfl

private lemma getLast_replicate_succ (n d : ℕ) (h : List.replicate (n + 1) d ≠ []) :
    (List.replicate (n + 1) d).getLast h = d := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (d :: List.replicate (k + 1) d).getLast h = d
    rw [List.getLast_cons (by simp)]; exact ih (by simp)

/-- For $1 \le d_1 \le 9$, $d_2 \le 9$, and $1 \le \ell$, the canonical base-$10$ digit list of
`palinRepdigitConcat d₁ d₂ ℓ m` is
`List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁`. -/
theorem digits_palinRepdigitConcat {d₁ d₂ ℓ m : ℕ} (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9)
    (hd₂9 : d₂ ≤ 9) (hℓ : 1 ≤ ℓ) :
    Nat.digits 10 (palinRepdigitConcat d₁ d₂ ℓ m) =
      List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁ := by
  refine Nat.digits_ofDigits 10 (by decide) _ (fun x hx ↦ ?_) (fun h ↦ ?_)
  · simp only [List.mem_append, List.mem_replicate] at hx
    rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hℓ
    rw [List.getLast_append_of_ne_nil _ (by simp), getLast_replicate_succ]; omega

/-- Under $1 \le d_1 \le 9$, $d_2 \le 9$, and $1 \le \ell$, the base-$10$ expansion of
`palinRepdigitConcat d₁ d₂ ℓ m` is a palindrome. -/
theorem palindrome_digits_palinRepdigitConcat {d₁ d₂ ℓ m : ℕ} (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9)
    (hd₂9 : d₂ ≤ 9) (hℓ : 1 ≤ ℓ) :
    (Nat.digits 10 (palinRepdigitConcat d₁ d₂ ℓ m)).Palindrome := by
  rw [digits_palinRepdigitConcat hd₁ hd₁9 hd₂9 hℓ, List.Palindrome.iff_reverse_eq]
  simp [List.append_assoc]

/-- Decomposition of `palinRepdigitConcat d₁ d₂ ℓ m` into weighted base-$10$ repdigits. -/
theorem palinRepdigitConcat_eq_repdigit_sum (d₁ d₂ ℓ m : ℕ) :
    palinRepdigitConcat d₁ d₂ ℓ m =
      repdigit d₁ ℓ * 10 ^ (ℓ + m) + repdigit d₂ m * 10 ^ ℓ + repdigit d₁ ℓ := by
  rw [palinRepdigitConcat_def, Nat.ofDigits_append, Nat.ofDigits_append, List.length_append,
    List.length_replicate, List.length_replicate, ← repdigit_def, ← repdigit_def]; ring

/-- Integer closed form for nine times a palindromic concatenation of two repdigits. -/
theorem nine_mul_palinRepdigitConcat_int (d₁ d₂ ℓ m : ℕ) :
    9 * (palinRepdigitConcat d₁ d₂ ℓ m : ℤ) =
      (d₁ : ℤ) * 10 ^ (2 * ℓ + m) - ((d₁ : ℤ) - d₂) * 10 ^ (ℓ + m) +
        ((d₁ : ℤ) - d₂) * 10 ^ ℓ - d₁ := by
  have hsum := congrArg (fun x : ℕ ↦ (9 * x : ℤ)) (palinRepdigitConcat_eq_repdigit_sum d₁ d₂ ℓ m)
  have hr (d k : ℕ) : (9 * repdigit d k : ℤ) = (d : ℤ) * (10 ^ k - 1) := by
    have h := congrArg (Nat.cast (R := ℤ)) (nine_mul_repdigit d k)
    push_cast [Nat.cast_sub (Nat.one_le_pow k 10 (by decide))] at h; exact h
  push_cast at hsum
  have hlin : 9 * (palinRepdigitConcat d₁ d₂ ℓ m : ℤ) =
      (d₁ : ℤ) * (10 ^ ℓ - 1) * 10 ^ (ℓ + m) + (d₂ : ℤ) * (10 ^ m - 1) * 10 ^ ℓ +
        (d₁ : ℤ) * (10 ^ ℓ - 1) := by rw [← hr, ← hr]; linarith
  rw [hlin]
  have hp1 : (10 : ℤ) ^ ℓ * 10 ^ (ℓ + m) = 10 ^ (2 * ℓ + m) := by
    rw [← pow_add]; congr 1; omega
  have hp2 : (10 : ℤ) ^ m * 10 ^ ℓ = 10 ^ (ℓ + m) := by rw [← pow_add, add_comm]
  linear_combination (d₁ : ℤ) * hp1 + (d₂ : ℤ) * hp2

/-- Real closed form for nine times a palindromic concatenation of two repdigits. -/
theorem nine_mul_palinRepdigitConcat_real (d₁ d₂ ℓ m : ℕ) :
    9 * (palinRepdigitConcat d₁ d₂ ℓ m : ℝ) =
      (d₁ : ℝ) * 10 ^ (2 * ℓ + m) - ((d₁ : ℝ) - d₂) * 10 ^ (ℓ + m) +
        ((d₁ : ℝ) - d₂) * 10 ^ ℓ - d₁ := by
  exact_mod_cast nine_mul_palinRepdigitConcat_int d₁ d₂ ℓ m

/-- Lower decimal magnitude bound $10^{2\ell + m - 1} < \mathrm{palinRepdigitConcat}(d_1, d_2,
\ell, m)$ for $d_1 \ge 1$ and $\ell \ge 1$. -/
theorem ten_pow_lt_palinRepdigitConcat {d₁ d₂ ℓ m : ℕ} (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) :
    10 ^ (2 * ℓ + m - 1) < palinRepdigitConcat d₁ d₂ ℓ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hℓ; clear hℓ
  have hrep_ge : 10 ^ k ≤ repdigit d₁ (k + 1) := by
    clear m d₂; induction k with
    | zero => rw [pow_zero, repdigit_succ, repdigit_zero_right]; omega
    | succ _ ih => rw [pow_succ, repdigit_succ]; nlinarith
  have : 0 < repdigit d₁ (k + 1) := lt_of_lt_of_le (by positivity) hrep_ge
  rw [palinRepdigitConcat_eq_repdigit_sum, show 2 * (k + 1) + m - 1 = k + (k + 1 + m) by omega,
    pow_add]
  have := Nat.mul_le_mul_right (10 ^ (k + 1 + m)) hrep_ge; omega

/-- Upper decimal magnitude bound $\mathrm{palinRepdigitConcat}(d_1, d_2, \ell, m) < 10^{2\ell+m}$
for decimal digits $d_1, d_2 \le 9$. -/
theorem palinRepdigitConcat_lt_ten_pow {d₁ d₂ ℓ m : ℕ} (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) :
    palinRepdigitConcat d₁ d₂ ℓ m < 10 ^ (2 * ℓ + m) := by
  rw [palinRepdigitConcat_def,
    ← show (List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁).length =
      2 * ℓ + m by simp; omega]
  refine Nat.ofDigits_lt_base_pow_length (by decide) fun x hx ↦ ?_
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> omega

/-- Predicate asserting that `N` is a positive natural number whose base-`b` (`b ≥ 2`) digit
expansion is a palindrome. -/
def IsPalindromicInBase (b N : ℕ) : Prop :=
  2 ≤ b ∧ 0 < N ∧ (Nat.digits b N).Palindrome

@[simp, grind =] theorem isPalindromicInBase_iff {b N : ℕ} :
    IsPalindromicInBase b N ↔ 2 ≤ b ∧ 0 < N ∧ (Nat.digits b N).Palindrome := by rfl

/-- Under $1 \le d_1 \le 9$, $d_2 \le 9$, and $1 \le \ell$, `palinRepdigitConcat d₁ d₂ ℓ m` is
palindromic in base $10$ (`IsPalindromicInBase 10`). -/
theorem isPalindromicInBase_palinRepdigitConcat {d₁ d₂ ℓ m : ℕ} (hd₁ : 1 ≤ d₁)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hℓ : 1 ≤ ℓ) :
    IsPalindromicInBase 10 (palinRepdigitConcat d₁ d₂ ℓ m) :=
  isPalindromicInBase_iff.mpr
    ⟨by decide, Nat.zero_lt_of_lt (ten_pow_lt_palinRepdigitConcat hd₁ hℓ),
      palindrome_digits_palinRepdigitConcat hd₁ hd₁9 hd₂9 hℓ⟩

/-- Any integer satisfying `IsPalinTwoDistinctRepdigits` is palindromic in base $10$. -/
theorem isPalindromicInBase_of_isPalinTwoDistinctRepdigits {N : ℕ}
    (h : IsPalinTwoDistinctRepdigits N) : IsPalindromicInBase 10 N := by
  rcases isPalinTwoDistinctRepdigits_iff.mp h with
    ⟨d₁, d₂, ℓ, m, hd₁9, hd₂9, hd₁, -, hℓ, -, rfl⟩
  exact isPalindromicInBase_palinRepdigitConcat hd₁ hd₁9 hd₂9 hℓ

/-- Any Tribonacci-Lucas number equal to `palinRepdigitConcat d₁ d₂ ℓ m` with $d_1 \ge 1$,
$\ell \ge 1$, and $m \ge 1$ has index $n \ge 8$. -/
theorem eight_le_of_tribonacciLucas_eq_palinRepdigitConcat {n d₁ d₂ ℓ m : ℕ}
    (hd₁ : 1 ≤ d₁) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (heq : tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m) : 8 ≤ n := by
  have h100 : 100 < tribonacciLucas n := heq ▸ lt_of_le_of_lt
    (Nat.pow_le_pow_right (by decide : 0 < 10) (show 2 ≤ 2 * ℓ + m - 1 by omega))
    (ten_pow_lt_palinRepdigitConcat hd₁ hℓ)
  by_contra! hlt
  have : tribonacciLucas n < 100 := by interval_cases n <;> decide
  omega

/-! ### 3. Verified Low-Range Decimal Search ($n \le 500$ and $n \le 660$) -/

private def checkPalinTwoRepdigitList (L : List ℕ) : Bool :=
  match L with
  | [] => false
  | d₁ :: _ =>
    let ℓ := (L.takeWhile (· == d₁)).length
    match L.dropWhile (· == d₁) with
    | [] => false
    | d₂ :: tl =>
      let m := ((d₂ :: tl).takeWhile (· == d₂)).length
      decide (d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
        L = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁)

private lemma takeWhile_replicate_append {a b : ℕ} (hab : b ≠ a) (k : ℕ) (tl : List ℕ) :
    (List.replicate k a ++ (b :: tl)).takeWhile (· == a) = List.replicate k a := by
  induction k <;> simp_all [List.replicate_succ, beq_iff_eq]

private lemma dropWhile_replicate_append {a b : ℕ} (hab : b ≠ a) (k : ℕ) (tl : List ℕ) :
    (List.replicate k a ++ (b :: tl)).dropWhile (· == a) = b :: tl := by
  induction k <;> simp_all [List.replicate_succ, beq_iff_eq]

private lemma checkPalinTwoRepdigitList_iff (L : List ℕ) :
    checkPalinTwoRepdigitList L = true ↔
      ∃ d₁ d₂ ℓ m : ℕ, d₁ ≠ d₂ ∧ 1 ≤ ℓ ∧ 1 ≤ m ∧
        L = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · unfold checkPalinTwoRepdigitList at h
    rcases L with _ | ⟨d₁, tl⟩
    · simp at h
    · dsimp only at h
      rcases hrest : (d₁ :: tl).dropWhile (· == d₁) with _ | ⟨d₂, tl₂⟩ <;> rw [hrest] at h
      · simp at h
      · obtain ⟨hd₁₂, hℓ, hm, hL⟩ := of_decide_eq_true h; exact ⟨d₁, d₂, _, _, hd₁₂, hℓ, hm, hL⟩
  · rintro ⟨d₁, d₂, ℓ, m, hd₁₂, hℓ, hm, rfl⟩
    obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_one.mpr hℓ
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_one.mpr hm
    have hsplit : List.replicate (ℓ' + 1) d₁ ++ List.replicate (m' + 1) d₂ ++
        List.replicate (ℓ' + 1) d₁ = d₁ :: (List.replicate ℓ' d₁ ++
          (d₂ :: (List.replicate m' d₂ ++ List.replicate (ℓ' + 1) d₁))) := by
      simp [List.replicate_succ, List.append_assoc]
    have hcons : d₁ :: (List.replicate ℓ' d₁ ++
        (d₂ :: (List.replicate m' d₂ ++ List.replicate (ℓ' + 1) d₁))) =
        List.replicate (ℓ' + 1) d₁ ++
          (d₂ :: (List.replicate m' d₂ ++ List.replicate (ℓ' + 1) d₁)) := by
      simp [List.replicate_succ]
    have hcons2 : d₂ :: (List.replicate m' d₂ ++ List.replicate (ℓ' + 1) d₁) =
        List.replicate (m' + 1) d₂ ++ (d₁ :: List.replicate ℓ' d₁) := by simp [List.replicate_succ]
    rw [hsplit]; unfold checkPalinTwoRepdigitList; simp only
    rw [hcons, takeWhile_replicate_append hd₁₂.symm, dropWhile_replicate_append hd₁₂.symm,
      List.length_replicate]; simp only
    rw [hcons2, takeWhile_replicate_append hd₁₂, List.length_replicate]
    simp [List.replicate_succ, List.append_assoc, hd₁₂]

private def revDigits10Step : ℕ × List ℕ → ℕ × List ℕ
  | (0, acc) => (0, acc)
  | (k + 1, acc) =>
    match (k + 1) / 10 with
    | 0 => (0, ((k + 1) % 10) :: acc)
    | q + 1 => (q + 1, ((k + 1) % 10) :: acc)

private def revDigitsTree : ℕ → ℕ × List ℕ → ℕ × List ℕ
  | 0, st => revDigits10Step st
  | lvl + 1, st => match revDigitsTree lvl st with | (n, acc) => revDigitsTree lvl (n, acc)

private lemma revDigitsTree_inv (lvl : ℕ) (st : ℕ × List ℕ) :
    (Nat.digits 10 (revDigitsTree lvl st).1).reverse ++ (revDigitsTree lvl st).2 =
      (Nat.digits 10 st.1).reverse ++ st.2 := by
  induction lvl generalizing st with
  | zero =>
    rcases st with ⟨_ | k, acc⟩
    · rfl
    · rw [revDigitsTree, Nat.digits_def' (by decide) (Nat.succ_pos k)]; simp only [revDigits10Step]
      cases (k + 1) / 10 <;> simp [List.append_assoc]
  | succ lvl ih => simp only [revDigitsTree]; exact (ih (revDigitsTree lvl st)).trans (ih st)

private def revDigits10Bounded (n : ℕ) : Option (List ℕ) :=
  match revDigitsTree 8 (n, []) with | (0, acc) => some acc | (_ + 1, _) => none

private lemma revDigits10Bounded_eq_some {n : ℕ} {L : List ℕ}
    (h : revDigits10Bounded n = some L) : L = (Nat.digits 10 n).reverse := by
  unfold revDigits10Bounded at h; have hinv := revDigitsTree_inv 8 (n, [])
  rcases hres : revDigitsTree 8 (n, []) with ⟨_ | _, snd⟩ <;> rw [hres] at h hinv
  · simp only [Option.some.injEq] at h
    simp only [Nat.digits_zero, List.reverse_nil, List.nil_append, List.append_nil] at hinv
    exact h.symm.trans hinv
  · simp at h

private def tribNextStrict : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a, b, c) => match c + b + a with | 0 => (b, c, 0) | k + 1 => (b, c, k + 1)

private def tribTree : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, st => tribNextStrict st
  | lvl + 1, st => match tribTree lvl st with | (a, b, c) => tribTree lvl (a, b, c)

private lemma tribTree_eq (lvl idx : ℕ) :
    tribTree lvl (tribonacciLucas idx, tribonacciLucas (idx + 1), tribonacciLucas (idx + 2)) =
      (tribonacciLucas (idx + 2 ^ lvl), tribonacciLucas (idx + 2 ^ lvl + 1),
        tribonacciLucas (idx + 2 ^ lvl + 2)) := by
  induction lvl generalizing idx with
  | zero =>
    simp only [tribTree, tribNextStrict, Nat.pow_zero, ← tribonacciLucas_add_three]
    cases tribonacciLucas (idx + 3) <;> rfl
  | succ lvl ih =>
    simp only [tribTree]; rw [ih idx, ih (idx + 2 ^ lvl)]
    rw [show idx + 2 ^ lvl + 2 ^ lvl = idx + 2 ^ (lvl + 1) by rw [Nat.pow_succ]; omega]

private def checkTribOne (idx a : ℕ) : Bool :=
  match revDigits10Bounded a with
  | none => false
  | some L => checkPalinTwoRepdigitList L == decide (idx = 8)

private def checkTree : ℕ → ℕ → ℕ × ℕ × ℕ → Bool
  | idx, 0, st => checkTribOne idx st.1
  | idx, lvl + 1, st =>
    checkTree idx lvl st &&
      match tribTree lvl st with | (a, b, c) => checkTree (idx + 2 ^ lvl) lvl (a, b, c)

private lemma checkTree_sound :
    ∀ (lvl idx : ℕ),
      checkTree idx lvl
        (tribonacciLucas idx, tribonacciLucas (idx + 1), tribonacciLucas (idx + 2)) = true →
      ∀ n : ℕ, idx ≤ n → n < idx + 2 ^ lvl →
        ∀ d₁ d₂ ℓ m : ℕ, d₁ ≤ 9 → d₂ ≤ 9 → 1 ≤ d₁ → d₁ ≠ d₂ → 1 ≤ ℓ → 1 ≤ m →
          tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m → n = 8
  | 0, idx, hchk, n, hlo, hhi => fun d₁ d₂ ℓ m hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq ↦ by
    obtain rfl : n = idx := by omega
    unfold checkTree checkTribOne at hchk; dsimp only at hchk
    cases hrev : revDigits10Bounded (tribonacciLucas n) with
    | none => simp [hrev] at hchk
    | some L =>
      rw [hrev, beq_iff_eq] at hchk
      have hL : L = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁ := by
        rw [revDigits10Bounded_eq_some hrev, heq, digits_palinRepdigitConcat hd₁ hd₁9 hd₂9 hℓ]
        simp [List.append_assoc]
      rw [(checkPalinTwoRepdigitList_iff L).mpr ⟨d₁, d₂, ℓ, m, hd₁₂, hℓ, hm, hL⟩] at hchk
      exact of_decide_eq_true hchk.symm
  | lvl + 1, idx, hchk, n, hlo, hhi => fun d₁ d₂ ℓ m hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq ↦ by
    simp only [checkTree, Bool.and_eq_true] at hchk
    by_cases hmid : n < idx + 2 ^ lvl
    · exact checkTree_sound lvl idx hchk.1 n hlo hmid d₁ d₂ ℓ m hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq
    · have h2 := hchk.2; rw [tribTree_eq lvl idx] at h2
      exact checkTree_sound lvl (idx + 2 ^ lvl) h2 n (by omega)
        (by rw [Nat.pow_succ] at hhi; omega) d₁ d₂ ℓ m hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq

private def tribChunkSt : ℕ → ℕ × ℕ × ℕ
  | 0 => (3, 1, 3)
  | k + 1 => match tribChunkSt k with | (a, b, c) => tribTree 7 (a, b, c)

private lemma tribChunkSt_eq (k : ℕ) :
    tribChunkSt k = (tribonacciLucas (128 * k), tribonacciLucas (128 * k + 1),
      tribonacciLucas (128 * k + 2)) := by
  induction k with
  | zero => rw [tribChunkSt, Nat.mul_zero, tribonacciLucas_zero, tribonacciLucas_one]; rfl
  | succ k ih =>
    simp only [tribChunkSt]; rw [ih, tribTree_eq 7 (128 * k)]
    rw [show 128 * k + 2 ^ 7 = 128 * (k + 1) by omega]

private lemma check_chunks_six (k : Fin 6) :
    checkTree (128 * k.1) 7 (tribChunkSt k.1) = true := by
  fin_cases k <;> decide

private lemma palinRepdigitConcat_eq_131_iff {d₁ d₂ ℓ m : ℕ} (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9)
    (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    131 = palinRepdigitConcat d₁ d₂ ℓ m ↔ d₁ = 1 ∧ d₂ = 3 ∧ ℓ = 1 ∧ m = 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩
  have hdig : [1, 3, 1] = List.replicate ℓ d₁ ++ List.replicate m d₂ ++ List.replicate ℓ d₁ := by
    rw [← (by decide : Nat.digits 10 131 = [1, 3, 1]), heq,
      digits_palinRepdigitConcat hd₁ hd₁9 hd₂9 hℓ]
  have : 3 = 2 * ℓ + m := by have := congrArg List.length hdig; simp at this; omega
  obtain rfl : ℓ = 1 := by omega
  obtain rfl : m = 1 := by omega
  simp only [List.replicate, List.cons_append, List.nil_append, List.cons.injEq, and_true] at hdig
  exact ⟨hdig.1.symm, hdig.2.1.symm, rfl, rfl⟩

/-- Among all indices $n \le 660$, the equation
`tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m` (with $1 \le d_1 \le 9$, $d_2 \le 9$,
$d_1 \ne d_2$, and $\ell, m \ge 1$) holds if and only if $(n, d_1, d_2, \ell, m) =
(8, 1, 3, 1, 1)$. -/
theorem tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_660 {n d₁ d₂ ℓ m : ℕ} (hn : n ≤ 660)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m ↔
      n = 8 ∧ d₁ = 1 ∧ d₂ = 3 ∧ ℓ = 1 ∧ m = 1 := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  · let k : Fin 6 := ⟨n / 128, by omega⟩
    have hc := tribChunkSt_eq k.1 ▸ check_chunks_six k
    have hn8 : n = 8 := checkTree_sound 7 (128 * k.1) hc n (by dsimp [k]; omega)
      (by dsimp [k]; omega) d₁ d₂ ℓ m hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm heq
    subst hn8; rw [tribonacciLucas_eight] at heq
    exact ⟨rfl, (palinRepdigitConcat_eq_131_iff hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm).mp heq⟩
  · subst h1 h2 h3 h4 h5; rw [tribonacciLucas_eight]
    exact (palinRepdigitConcat_eq_131_iff hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm).mpr ⟨rfl, rfl, rfl, rfl⟩

/-- Among all indices $n \le 500$, the equation
`tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m` (with $1 \le d_1 \le 9$, $d_2 \le 9$,
$d_1 \ne d_2$, and $\ell, m \ge 1$) holds if and only if $(n, d_1, d_2, \ell, m) =
(8, 1, 3, 1, 1)$. -/
theorem tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_500 {n d₁ d₂ ℓ m : ℕ} (hn : n ≤ 500)
    (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ ≠ d₂) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) :
    tribonacciLucas n = palinRepdigitConcat d₁ d₂ ℓ m ↔
      n = 8 ∧ d₁ = 1 ∧ d₂ = 3 ∧ ℓ = 1 ∧ m = 1 :=
  tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_660 (le_trans hn (by decide))
    hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm

/-- For $n \le 660$, $S_n$ is a palindromic concatenation of two distinct repdigits if and only if
$n = 8$. -/
theorem isPalinTwoDistinctRepdigits_tribonacciLucas_iff_of_le_660 {n : ℕ} (hn : n ≤ 660) :
    IsPalinTwoDistinctRepdigits (tribonacciLucas n) ↔ n = 8 := by
  rw [isPalinTwoDistinctRepdigits_iff]
  refine ⟨fun ⟨d₁, d₂, ℓ, m, hd₁9, hd₂9, hd₁, hd₁₂, hℓ, hm, heq⟩ ↦
    ((tribonacciLucas_eq_palinRepdigitConcat_iff_of_le_660 hn hd₁9 hd₂9 hd₁ hd₁₂ hℓ hm).mp heq).1,
    fun h ↦ ⟨1, 3, 1, 1, by decide, by decide, by decide, by decide, by decide, by decide,
      h ▸ tribonacciLucas_eight⟩⟩

/-- For $n \le 500$, $S_n$ is a palindromic concatenation of two distinct repdigits if and only if
$n = 8$. -/
theorem isPalinTwoDistinctRepdigits_tribonacciLucas_iff_of_le_500 {n : ℕ} (hn : n ≤ 500) :
    IsPalinTwoDistinctRepdigits (tribonacciLucas n) ↔ n = 8 :=
  isPalinTwoDistinctRepdigits_tribonacciLucas_iff_of_le_660 (le_trans hn (by decide))

end Papers.arxiv_2509_05984
