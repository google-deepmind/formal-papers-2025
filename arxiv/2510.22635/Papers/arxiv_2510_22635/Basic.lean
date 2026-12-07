module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "A Sieve on
   Rational Imbalances and the First Appearance of Denominators", arXiv:2510.22635 (v2),
   https://arxiv.org/abs/2510.22635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The Imbalance Sieve and Basic Arithmetic Structure

Formalization of Sections 2 and 3 of Paul Alexander Bilokon,
*A Sieve on Rational Imbalances and the First Appearance of Denominators*
(`arXiv:2510.22635v2`), covering the imbalance function $\delta(p,q) = (p-q)/(p+q)$,
the lexicographic iteration index $i(p,q)$, the reduced numerator and denominator,
and the greatest common divisor structure of $p+q$ and $p-q$.

## Main declarations

* `Papers.arxiv_2510_22635.imbalance`: the rational imbalance $\delta(p,q) = (p-q)/(p+q)$.
* `Papers.arxiv_2510_22635.iterationIndex`: the lexicographic index
  $i(p,q) = (p-2)(p-1)/2 + (q-1)$ for pairs $(p,q)$ with $p \ge 2$ and $1 \le q < p$.
* `Papers.arxiv_2510_22635.reducedNumerator`, `Papers.arxiv_2510_22635.reducedDenominator`:
  lowest-terms numerator and denominator of $\delta(p,q)$.
* `Papers.arxiv_2510_22635.sievePairEquiv`: order-preserving bijection between admissible
  lexicographic pairs $(p,q)$ and $\mathbb{N}$.
* `Papers.arxiv_2510_22635.gcd_add_sub_eq_gcd_add_two_mul`:
  $\gcd(p+q, p-q) = \gcd(p+q, 2q)$ (`\ref{lem:gcd}`).
* `Papers.arxiv_2510_22635.gcd_add_sub_mem_pair`:
  $\gcd(p+q, p-q) \in \{1, 2\}$ under $\gcd(p,q) = 1$ (`\ref{lem:gcd}`).
* `Papers.arxiv_2510_22635.reducedDenominator_of_odd`,
  `Papers.arxiv_2510_22635.reducedDenominator_of_even`:
  case split for the reduced denominator under $\gcd(p,q) = 1$ (`\ref{cor:cases}`).

## Source correspondence

* Section 2, Definition (Iteration index), `main__8_.tex:70-76`.
* Section 2, Definition (Reduced imbalance), `main__8_.tex:78-84`.
* Section 3, Lemma `\ref{lem:gcd}`, `main__8_.tex:91-96`.
* Section 3, Corollary `\ref{cor:cases}`, `main__8_.tex:104-113`.

## Formalization notes

* Lemma `\ref{lem:gcd}` (`main__8_.tex:91-96`) and Corollary `\ref{cor:cases}`
  (`main__8_.tex:104-113`) omit the coprimality hypothesis $\gcd(p,q) = 1$. For non-coprime
  pairs such as $(p,q) = (6,3)$ (which appears at index $i = 12$ in Appendix A),
  $\gcd(6+3, 6-3) = 3 \notin \{1,2\}$ and $d(6,3) = 3 \ne 6 + 3$. We prove the exact identity
  $d(p,q) = |p+q| / \gcd(p+q, p-q)$ unconditionally and recover the two-case formula under
  $\gcd(p,q) = 1$.
-/

public section

namespace Papers.arxiv_2510_22635

/-- The rational imbalance $\delta(p,q) = \frac{p-q}{p+q}$ for integers $p, q$. -/
def imbalance (p q : ℤ) : ℚ :=
  ((p - q : ℤ) : ℚ) / ((p + q : ℤ) : ℚ)

theorem imbalance_def (p q : ℤ) :
    imbalance p q = ((p - q : ℤ) : ℚ) / ((p + q : ℤ) : ℚ) := by
  unfold imbalance; rfl

@[simp]
theorem imbalance_apply (p q : ℤ) :
    imbalance p q = ((p - q : ℤ) : ℚ) / ((p + q : ℤ) : ℚ) := by
  unfold imbalance; rfl

theorem imbalance_pos {p q : ℤ} (hq : 0 < q) (hqp : q < p) : 0 < imbalance p q := by
  rw [imbalance_def]
  exact div_pos (Int.cast_pos.mpr (by omega)) (Int.cast_pos.mpr (by omega))

theorem imbalance_lt_one {p q : ℤ} (hq : 0 < q) (hqp : q < p) : imbalance p q < 1 := by
  rw [imbalance_def, div_lt_one (Int.cast_pos.mpr (by omega))]
  exact_mod_cast (by omega : p - q < p + q)

theorem imbalance_ne_zero {p q : ℤ} (hpq : p ≠ q) (hadd : p + q ≠ 0) :
    imbalance p q ≠ 0 := by
  rw [imbalance_def]
  exact div_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hpq)) (Int.cast_ne_zero.mpr hadd)

theorem imbalance_swap {p q : ℤ} (hpq : p + q ≠ 0) : imbalance q p = -imbalance p q := by
  have hne : ((p + q : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpq
  rw [imbalance_def, imbalance_def]
  have hsub : ((q - p : ℤ) : ℚ) = -((p - q : ℤ) : ℚ) := by push_cast; ring
  have hadd : ((q + p : ℤ) : ℚ) = ((p + q : ℤ) : ℚ) := by push_cast; ring
  rw [hsub, hadd, div_eq_iff hne, neg_mul, div_mul_cancel₀ _ hne]

theorem imbalance_neg_snd {p q : ℤ} (hpq : p + q ≠ 0) (hpq_sub : p - q ≠ 0) :
    imbalance p (-q) = (imbalance p q)⁻¹ := by
  have hadd_ne : ((p + q : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpq
  have hsub_ne : ((p - q : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpq_sub
  apply eq_inv_of_mul_eq_one_left
  rw [imbalance_def, imbalance_def]
  have h1 : ((p - -q : ℤ) : ℚ) = ((p + q : ℤ) : ℚ) := by push_cast; ring
  have h2 : ((p + -q : ℤ) : ℚ) = ((p - q : ℤ) : ℚ) := by push_cast; ring
  rw [h1, h2, div_mul_div_cancel₀ hsub_ne, div_self hadd_ne]

theorem imbalance_mul_left {k p q : ℤ} (hk : k ≠ 0) (hpq : p + q ≠ 0) :
    imbalance (k * p) (k * q) = imbalance p q := by
  have hk_ne : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hpq_ne : ((p + q : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hpq
  rw [imbalance_def, imbalance_def]
  have h1 : ((k * p - k * q : ℤ) : ℚ) = (k : ℚ) * ((p - q : ℤ) : ℚ) := by push_cast; ring
  have h2 : ((k * p + k * q : ℤ) : ℚ) = (k : ℚ) * ((p + q : ℤ) : ℚ) := by push_cast; ring
  rw [h1, h2, div_eq_div_iff (mul_ne_zero hk_ne hpq_ne) hpq_ne]
  ring

/-- The lexicographic iteration index $i(p,q) = \frac{(p-2)(p-1)}{2} + (q-1)$ assigned to a
pair $(p,q)$ with $p \ge 2$ and $1 \le q < p$. -/
def iterationIndex (p q : ℕ) : ℕ :=
  (p - 2) * (p - 1) / 2 + (q - 1)

theorem iterationIndex_def (p q : ℕ) :
    iterationIndex p q = (p - 2) * (p - 1) / 2 + (q - 1) := by
  unfold iterationIndex; rfl

@[simp]
theorem iterationIndex_apply (p q : ℕ) :
    iterationIndex p q = (p - 2) * (p - 1) / 2 + (q - 1) := by
  unfold iterationIndex; rfl

theorem iterationIndex_two_one : iterationIndex 2 1 = 0 := by
  rw [iterationIndex_def]

theorem iterationIndex_three_one : iterationIndex 3 1 = 1 := by
  rw [iterationIndex_def]

theorem iterationIndex_three_two : iterationIndex 3 2 = 2 := by
  rw [iterationIndex_def]

/-- Evenness of `(p - 2) * (p - 1)` for every natural number `p`. -/
theorem two_dvd_sub_two_mul_sub_one (p : ℕ) : 2 ∣ (p - 2) * (p - 1) := by
  rcases Nat.even_or_odd p with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · cases k with
    | zero => simp
    | succ k =>
      refine ⟨k * (2 * k + 1), ?_⟩
      have h1 : k + 1 + (k + 1) - 2 = 2 * k := by omega
      have h2 : k + 1 + (k + 1) - 1 = 2 * k + 1 := by omega
      rw [h1, h2]
      ring
  · cases k with
    | zero => simp
    | succ k =>
      refine ⟨(2 * k + 1) * (k + 1), ?_⟩
      have h1 : 2 * (k + 1) + 1 - 2 = 2 * k + 1 := by omega
      have h2 : 2 * (k + 1) + 1 - 1 = 2 * (k + 1) := by omega
      rw [h1, h2]
      ring

/-- Step identity `(p - 2) * (p - 1) / 2 + (p - 1) = (p - 1) * p / 2` for `2 ≤ p`. -/
theorem iterationIndex_row_end {p : ℕ} (hp : 2 ≤ p) :
    iterationIndex p (p - 1) + 1 = iterationIndex (p + 1) 1 := by
  rw [iterationIndex_def, iterationIndex_def]
  have h1 : p + 1 - 2 = p - 1 := by omega
  have h2 : p + 1 - 1 = p := by omega
  have h3 : p - 1 - 1 = p - 2 := by omega
  rw [h1, h2, h3]
  have hdvd₁ := two_dvd_sub_two_mul_sub_one p
  have hdvd₂ := two_dvd_sub_two_mul_sub_one (p + 1)
  rw [h1, h2] at hdvd₂
  have halg : (p - 2) * (p - 1) + 2 * (p - 1) = (p - 1) * p := by
    zify [hp, show 1 ≤ p by omega]
    ring
  omega

/-- Strict lexicographic monotonicity of `iterationIndex` on admissible pairs `(p, q)` with
`2 ≤ p` and `1 ≤ q < p`. -/
theorem iterationIndex_strictMono {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hqp₁ : q₁ < p₁) (hq₂ : 1 ≤ q₂) (hqp₂ : q₂ < p₂)
    (hlex : p₁ < p₂ ∨ (p₁ = p₂ ∧ q₁ < q₂)) :
    iterationIndex p₁ q₁ < iterationIndex p₂ q₂ := by
  rcases hlex with hp | ⟨rfl, hq⟩
  · have hle₁ : iterationIndex p₁ q₁ ≤ iterationIndex p₁ (p₁ - 1) := by
      rw [iterationIndex_def, iterationIndex_def]
      omega
    have hstep : iterationIndex p₁ (p₁ - 1) < iterationIndex (p₁ + 1) 1 := by
      have hrow := iterationIndex_row_end (show 2 ≤ p₁ by omega)
      omega
    have hmono : iterationIndex (p₁ + 1) 1 ≤ iterationIndex p₂ q₂ := by
      have hdvd₁ := two_dvd_sub_two_mul_sub_one (p₁ + 1)
      have hdvd₂ := two_dvd_sub_two_mul_sub_one p₂
      have hmul : (p₁ + 1 - 2) * (p₁ + 1 - 1) ≤ (p₂ - 2) * (p₂ - 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [iterationIndex_def, iterationIndex_def]
      omega
    exact lt_of_le_of_lt hle₁ (lt_of_lt_of_le hstep hmono)
  · rw [iterationIndex_def, iterationIndex_def]
    omega

/-- Full equivalence between `iterationIndex` ordering and lexicographic ordering on
admissible pairs `(p, q)` with `2 ≤ p` and `1 ≤ q < p`. -/
theorem iterationIndex_lt_iff {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hqp₁ : q₁ < p₁) (hq₂ : 1 ≤ q₂) (hqp₂ : q₂ < p₂) :
    iterationIndex p₁ q₁ < iterationIndex p₂ q₂ ↔
      p₁ < p₂ ∨ (p₁ = p₂ ∧ q₁ < q₂) := by
  refine ⟨fun hlt ↦ ?_, iterationIndex_strictMono hq₁ hqp₁ hq₂ hqp₂⟩
  rcases lt_trichotomy p₁ p₂ with hp | rfl | hp
  · exact Or.inl hp
  · rcases lt_trichotomy q₁ q₂ with hq | rfl | hq
    · exact Or.inr ⟨rfl, hq⟩
    · omega
    · have hgt := iterationIndex_strictMono hq₂ hqp₂ hq₁ hqp₁ (Or.inr ⟨rfl, hq⟩)
      omega
  · have hgt := iterationIndex_strictMono hq₂ hqp₂ hq₁ hqp₁ (Or.inl hp)
    omega

theorem iterationIndex_inj {p₁ q₁ p₂ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hqp₁ : q₁ < p₁) (hq₂ : 1 ≤ q₂) (hqp₂ : q₂ < p₂)
    (heq : iterationIndex p₁ q₁ = iterationIndex p₂ q₂) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  by_contra hne
  rcases lt_trichotomy p₁ p₂ with hp | rfl | hp
  · exact Nat.ne_of_lt (iterationIndex_strictMono hq₁ hqp₁ hq₂ hqp₂ (Or.inl hp)) heq
  · rcases lt_trichotomy q₁ q₂ with hq | rfl | hq
    · exact Nat.ne_of_lt (iterationIndex_strictMono hq₁ hqp₁ hq₂ hqp₂ (Or.inr ⟨rfl, hq⟩)) heq
    · exact hne ⟨rfl, rfl⟩
    · exact Nat.ne_of_gt (iterationIndex_strictMono hq₂ hqp₂ hq₁ hqp₁ (Or.inr ⟨rfl, hq⟩)) heq
  · exact Nat.ne_of_gt (iterationIndex_strictMono hq₂ hqp₂ hq₁ hqp₁ (Or.inl hp)) heq

/-- Recursive inverse recovering the admissible pair `(p, q)` at iteration index `n`. -/
def sievePairOfIndex : ℕ → ℕ × ℕ
  | 0 => (2, 1)
  | n + 1 =>
    let pq := sievePairOfIndex n
    if pq.2 + 1 < pq.1 then (pq.1, pq.2 + 1) else (pq.1 + 1, 1)

theorem sievePairOfIndex_zero : sievePairOfIndex 0 = (2, 1) := by
  unfold sievePairOfIndex; rfl

theorem sievePairOfIndex_succ (n : ℕ) :
    sievePairOfIndex (n + 1) =
      let pq := sievePairOfIndex n
      if pq.2 + 1 < pq.1 then (pq.1, pq.2 + 1) else (pq.1 + 1, 1) := by
  unfold sievePairOfIndex
  cases n <;> rfl

theorem sievePairOfIndex_admissible (n : ℕ) :
    let pq := sievePairOfIndex n
    2 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.2 < pq.1 := by
  induction n with
  | zero =>
    rw [sievePairOfIndex_zero]
    omega
  | succ n ih =>
    rw [sievePairOfIndex_succ]
    dsimp only
    split_ifs with h <;> omega

theorem iterationIndex_sievePairOfIndex (n : ℕ) :
    iterationIndex (sievePairOfIndex n).1 (sievePairOfIndex n).2 = n := by
  induction n with
  | zero =>
    rw [sievePairOfIndex_zero]
    exact iterationIndex_two_one
  | succ n ih =>
    have hadm := sievePairOfIndex_admissible n
    rw [sievePairOfIndex_succ]
    dsimp only
    split_ifs with h
    · dsimp only
      simp only [iterationIndex_apply] at ih ⊢
      omega
    · dsimp only
      have hEq : (sievePairOfIndex n).2 = (sievePairOfIndex n).1 - 1 := by omega
      have hrow := iterationIndex_row_end hadm.1
      rw [← hEq] at hrow
      omega

/-- The bijection between admissible sieve pairs `(p, q)` (`2 ≤ p`, `1 ≤ q < p`) and `ℕ`
induced by `iterationIndex`. -/
def sievePairEquiv : {pq : ℕ × ℕ // 2 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.2 < pq.1} ≃ ℕ where
  toFun pq := iterationIndex pq.1.1 pq.1.2
  invFun n := ⟨sievePairOfIndex n, sievePairOfIndex_admissible n⟩
  left_inv pq := by
    ext
    · exact (iterationIndex_inj (sievePairOfIndex_admissible _).2.1
        (sievePairOfIndex_admissible _).2.2 pq.2.2.1 pq.2.2.2
        (iterationIndex_sievePairOfIndex _)).1
    · exact (iterationIndex_inj (sievePairOfIndex_admissible _).2.1
        (sievePairOfIndex_admissible _).2.2 pq.2.2.1 pq.2.2.2
        (iterationIndex_sievePairOfIndex _)).2
  right_inv n := iterationIndex_sievePairOfIndex n

@[simp]
theorem sievePairEquiv_apply
    (pq : {pq : ℕ × ℕ // 2 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.2 < pq.1}) :
    sievePairEquiv pq = iterationIndex pq.1.1 pq.1.2 := by
  unfold sievePairEquiv; rfl

@[simp]
theorem sievePairEquiv_symm_apply (n : ℕ) :
    (sievePairEquiv.symm n : ℕ × ℕ) = sievePairOfIndex n := by
  unfold sievePairEquiv; rfl

theorem sievePairOfIndex_iterationIndex {p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q < p) :
    sievePairOfIndex (iterationIndex p q) = (p, q) :=
  congrArg Subtype.val (sievePairEquiv.left_inv ⟨(p, q), hp, hq, hqp⟩)

/-- Order-preservation equivalence for `sievePairOfIndex`: `m < n` if and only if
`sievePairOfIndex m` precedes `sievePairOfIndex n` in lexicographic order. -/
theorem sievePairOfIndex_lt_iff {m n : ℕ} :
    m < n ↔
      (sievePairOfIndex m).1 < (sievePairOfIndex n).1 ∨
        ((sievePairOfIndex m).1 = (sievePairOfIndex n).1 ∧
          (sievePairOfIndex m).2 < (sievePairOfIndex n).2) := by
  have hm := sievePairOfIndex_admissible m
  have hn := sievePairOfIndex_admissible n
  have h := iterationIndex_lt_iff hm.2.1 hm.2.2 hn.2.1 hn.2.2
  rwa [iterationIndex_sievePairOfIndex m, iterationIndex_sievePairOfIndex n] at h

/-- The first seven admissible pairs enumerated by `sievePairOfIndex` match the
lexicographic prefix in Section 2 (`main__8_.tex:66`). -/
theorem sievePairOfIndex_prefix :
    (List.range 7).map sievePairOfIndex =
      [(2, 1), (3, 1), (3, 2), (4, 1), (4, 2), (4, 3), (5, 1)] := by
  decide

/-- The reduced numerator $a(p,q)$ of $\delta(p,q)$ in lowest terms. -/
def reducedNumerator (p q : ℤ) : ℤ :=
  (imbalance p q).num

/-- The reduced denominator $d(p,q)$ of $\delta(p,q)$ in lowest terms. -/
def reducedDenominator (p q : ℤ) : ℕ :=
  (imbalance p q).den

theorem reducedNumerator_def (p q : ℤ) : reducedNumerator p q = (imbalance p q).num := by
  unfold reducedNumerator; rfl

theorem reducedDenominator_def (p q : ℤ) : reducedDenominator p q = (imbalance p q).den := by
  unfold reducedDenominator; rfl

theorem imbalance_eq_reduced (p q : ℤ) :
    imbalance p q = (reducedNumerator p q : ℚ) / (reducedDenominator p q : ℚ) := by
  rw [reducedNumerator_def, reducedDenominator_def]
  exact (Rat.num_div_den (imbalance p q)).symm

theorem reducedNumerator_coprime_reducedDenominator (p q : ℤ) :
    Nat.Coprime (reducedNumerator p q).natAbs (reducedDenominator p q) := by
  rw [reducedNumerator_def, reducedDenominator_def]
  exact (imbalance p q).reduced

/-- Uniqueness of the lowest-terms expression $a(p,q) / d(p,q)$ of $\delta(p,q)$. -/
theorem reducedNumerator_reducedDenominator_unique {p q a : ℤ} {d : ℕ}
    (hadd : p + q ≠ 0) (hd : 0 < d) (hcop : Nat.Coprime a.natAbs d)
    (heq : imbalance p q = (a : ℚ) / (d : ℚ)) :
    a = reducedNumerator p q ∧ d = reducedDenominator p q := by
  have hpq_ne : ((p + q : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hadd
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hden₀_pos : 0 < reducedDenominator p q := by
    rw [reducedDenominator_def]
    exact Nat.pos_of_ne_zero (imbalance p q).den_nz
  have hden₀_ne : (reducedDenominator p q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden₀_pos.ne'
  have hcross₁ : (p - q) * (d : ℤ) = a * (p + q) := by
    have hq : ((p - q : ℤ) : ℚ) / ((p + q : ℤ) : ℚ) = (a : ℚ) / (d : ℚ) := by
      rwa [← imbalance_def]
    rw [div_eq_div_iff hpq_ne hd_ne] at hq
    exact_mod_cast hq
  have hcross₂ : (p - q) * (reducedDenominator p q : ℤ) =
      reducedNumerator p q * (p + q) := by
    have hq : ((p - q : ℤ) : ℚ) / ((p + q : ℤ) : ℚ) =
        (reducedNumerator p q : ℚ) / (reducedDenominator p q : ℚ) := by
      rw [← imbalance_def, imbalance_eq_reduced]
    rw [div_eq_div_iff hpq_ne hden₀_ne] at hq
    exact_mod_cast hq
  have hcross : a * (reducedDenominator p q : ℤ) = reducedNumerator p q * (d : ℤ) := by
    apply mul_right_cancel₀ hadd
    calc a * (reducedDenominator p q : ℤ) * (p + q)
        = a * (p + q) * (reducedDenominator p q : ℤ) := by ring
      _ = (p - q) * (d : ℤ) * (reducedDenominator p q : ℤ) := by rw [hcross₁]
      _ = (p - q) * (reducedDenominator p q : ℤ) * (d : ℤ) := by ring
      _ = reducedNumerator p q * (p + q) * (d : ℤ) := by rw [hcross₂]
      _ = reducedNumerator p q * (d : ℤ) * (p + q) := by ring
  have hnat : a.natAbs * reducedDenominator p q = (reducedNumerator p q).natAbs * d := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hcross
  have hcop₀ : Nat.Coprime (reducedNumerator p q).natAbs (reducedDenominator p q) :=
    reducedNumerator_coprime_reducedDenominator p q
  have hd_dvd : d ∣ reducedDenominator p q := by
    have hd_mul : d ∣ a.natAbs * reducedDenominator p q :=
      ⟨(reducedNumerator p q).natAbs, by rw [hnat, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left hd_mul
  have hd₀_dvd : reducedDenominator p q ∣ d := by
    have hd₀_mul : reducedDenominator p q ∣ (reducedNumerator p q).natAbs * d :=
      ⟨a.natAbs, by rw [← hnat, mul_comm]⟩
    exact hcop₀.symm.dvd_of_dvd_mul_left hd₀_mul
  have hd_eq : d = reducedDenominator p q := Nat.dvd_antisymm hd_dvd hd₀_dvd
  have ha_eq : a = reducedNumerator p q := by
    rw [← hd_eq] at hcross
    exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd.ne') hcross
  exact ⟨ha_eq, hd_eq⟩

theorem reducedNumerator_pos {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    0 < reducedNumerator p q := by
  rw [reducedNumerator_def]
  exact Rat.num_pos.mpr (imbalance_pos hq hqp)

theorem two_le_reducedDenominator {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    2 ≤ reducedDenominator p q := by
  by_contra hlt
  have hpos : 0 < reducedDenominator p q := by
    rw [reducedDenominator_def]
    exact Nat.pos_of_ne_zero (imbalance p q).den_nz
  have hden1 : reducedDenominator p q = 1 := by omega
  have h1 : imbalance p q = (reducedNumerator p q : ℚ) := by
    rw [imbalance_eq_reduced, hden1]
    simp
  have hgt0 : 0 < reducedNumerator p q := reducedNumerator_pos hq hqp
  have hlt1 : imbalance p q < 1 := imbalance_lt_one hq hqp
  rw [h1] at hlt1
  have hnum_lt : reducedNumerator p q < 1 := by exact_mod_cast hlt1
  omega

/-- **Lemma (`\ref{lem:gcd}`, first equality)**: For all integers $p$ and $q$,
$\gcd(p+q, p-q) = \gcd(p+q, 2q)$. -/
theorem gcd_add_sub_eq_gcd_add_two_mul (p q : ℤ) :
    Int.gcd (p + q) (p - q) = Int.gcd (p + q) (2 * q) := by
  have h1 : p - q = (p + q) - 2 * q := by ring
  rw [h1]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd1 : (Int.gcd (p + q) (p + q - 2 * q) : ℤ) ∣ p + q := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd (p + q) (p + q - 2 * q) : ℤ) ∣ p + q - 2 * q := Int.gcd_dvd_right _ _
    have hd3 : (Int.gcd (p + q) (p + q - 2 * q) : ℤ) ∣ 2 * q := by
      simpa using Int.dvd_sub hd1 hd2
    exact Int.ofNat_dvd_left.mp hd3
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have hd1 : (Int.gcd (p + q) (2 * q) : ℤ) ∣ p + q := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd (p + q) (2 * q) : ℤ) ∣ 2 * q := Int.gcd_dvd_right _ _
    have hd3 : (Int.gcd (p + q) (2 * q) : ℤ) ∣ p + q - 2 * q := Int.dvd_sub hd1 hd2
    exact Int.ofNat_dvd_left.mp hd3

/-- **Lemma (`\ref{lem:gcd}`, parity dichotomy under $\gcd(p,q)=1$)**:
When $\gcd(p,q) = 1$, $\gcd(p+q, p-q) \in \{1, 2\}$. -/
theorem gcd_add_sub_mem_pair {p q : ℤ} (hcop : Int.gcd p q = 1) :
    Int.gcd (p + q) (p - q) = 1 ∨ Int.gcd (p + q) (p - q) = 2 := by
  rw [gcd_add_sub_eq_gcd_add_two_mul]
  have hdvd_two : Int.gcd (p + q) (2 * q) ∣ 2 := by
    have hd1 : (Int.gcd (p + q) (2 * q) : ℤ) ∣ p + q := Int.gcd_dvd_left _ _
    have hd2 : (Int.gcd (p + q) (2 * q) : ℤ) ∣ 2 * q := Int.gcd_dvd_right _ _
    have h2p : (Int.gcd (p + q) (2 * q) : ℤ) ∣ 2 * p := by
      have : 2 * p = 2 * (p + q) - 2 * q := by ring
      rw [this]
      exact Int.dvd_sub (dvd_mul_of_dvd_right hd1 2) hd2
    have h2p_nat : Int.gcd (p + q) (2 * q) ∣ 2 * p.natAbs := by
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp h2p
    have h2q_nat : Int.gcd (p + q) (2 * q) ∣ 2 * q.natAbs := by
      simpa [Int.natAbs_mul] using Int.ofNat_dvd_left.mp hd2
    have hg := Nat.dvd_gcd h2p_nat h2q_nat
    rwa [Nat.gcd_mul_left, show Nat.gcd p.natAbs q.natAbs = Int.gcd p q from rfl, hcop,
      mul_one] at hg
  have hpos : 0 < Int.gcd (p + q) (2 * q) := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0] at hdvd_two
    exact absurd (Nat.eq_zero_of_zero_dvd hdvd_two) (by decide)
  have hle : Int.gcd (p + q) (2 * q) ≤ 2 := Nat.le_of_dvd (by omega) hdvd_two
  omega

theorem gcd_add_sub_eq_one_of_not_even {p q : ℤ} (hcop : Int.gcd p q = 1)
    (hodd : ¬ Even (p + q)) :
    Int.gcd (p + q) (p - q) = 1 := by
  rcases gcd_add_sub_mem_pair hcop with h1 | h2
  · exact h1
  · exfalso
    have hd : ((2 : ℕ) : ℤ) ∣ p + q := by
      rw [← h2]
      exact Int.gcd_dvd_left _ _
    exact hodd (even_iff_two_dvd.mpr (by simpa using hd))

theorem gcd_add_sub_eq_two_of_even {p q : ℤ} (hcop : Int.gcd p q = 1)
    (heven : Even (p + q)) :
    Int.gcd (p + q) (p - q) = 2 := by
  rcases gcd_add_sub_mem_pair hcop with h1 | h2
  · exfalso
    rw [gcd_add_sub_eq_gcd_add_two_mul] at h1
    have hd : 2 ∣ Int.gcd (p + q) (2 * q) := by
      refine Nat.dvd_gcd ?_ ?_
      · exact Int.ofNat_dvd_left.mp (even_iff_two_dvd.mp heven)
      · exact ⟨q.natAbs, by simp [Int.natAbs_mul]⟩
    omega
  · exact h2

/-- Exact reduced numerator and denominator formula in terms of $g = \gcd(p+q, p-q)$
for any integers $p > q > 0$. -/
theorem reducedNumerator_and_denominator_eq {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    reducedNumerator p q = (p - q) / (Int.gcd (p + q) (p - q) : ℤ) ∧
      reducedDenominator p q = (p + q).natAbs / Int.gcd (p + q) (p - q) := by
  set g : ℕ := Int.gcd (p + q) (p - q)
  have hg_pos : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro h0
    have hsum0 : p + q = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    omega
  have hg_dvd_sum : (g : ℤ) ∣ p + q := Int.gcd_dvd_left _ _
  have hg_dvd_sub : (g : ℤ) ∣ p - q := Int.gcd_dvd_right _ _
  set a' : ℤ := (p - q) / (g : ℤ)
  set d' : ℤ := (p + q) / (g : ℤ)
  have ha' : p - q = (g : ℤ) * a' := (Int.mul_ediv_cancel' hg_dvd_sub).symm
  have hd' : p + q = (g : ℤ) * d' := (Int.mul_ediv_cancel' hg_dvd_sum).symm
  have hd'_pos : 0 < d' := by
    have : 0 < (g : ℤ) * d' := by omega
    exact pos_of_mul_pos_right this (by exact_mod_cast hg_pos.le)
  have hcop' : Nat.Coprime a'.natAbs d'.natAbs := by
    have hg_eq : g = Int.gcd ((g : ℤ) * d') ((g : ℤ) * a') := by rw [← hd', ← ha']
    rw [Int.gcd, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
      Nat.gcd_mul_left] at hg_eq
    have h1 : g * 1 = g * Nat.gcd d'.natAbs a'.natAbs := by simpa using hg_eq
    have hgcd1 : Nat.gcd d'.natAbs a'.natAbs = 1 := Nat.eq_of_mul_eq_mul_left hg_pos h1.symm
    rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
  have himb : imbalance p q = (a' : ℚ) / (d' : ℚ) := by
    rw [imbalance_def, ha', hd']
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hg_pos.ne')
  have hden_z : ((imbalance p q).den : ℤ) = d' := by
    rw [himb]
    exact Rat.den_div_eq_of_coprime hd'_pos hcop'
  have hden_nat : reducedDenominator p q = (p + q).natAbs / g := by
    rw [reducedDenominator_def]
    have hd'_nat : d'.natAbs = (p + q).natAbs / g := by
      have h1 : (p + q).natAbs = g * d'.natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hd'
      rw [h1, Nat.mul_div_cancel_left _ hg_pos]
    omega
  have hnum_z : reducedNumerator p q = a' := by
    have h1 : ((reducedNumerator p q : ℚ) / (reducedDenominator p q : ℚ)) =
        (a' : ℚ) / (d' : ℚ) := by
      rw [← imbalance_eq_reduced, himb]
    have hden_q : (reducedDenominator p q : ℚ) = (d' : ℚ) := by
      rw [reducedDenominator_def]
      exact_mod_cast hden_z
    rw [hden_q] at h1
    have hne : (d' : ℚ) ≠ 0 := by exact_mod_cast hd'_pos.ne'
    have hnum_q : (reducedNumerator p q : ℚ) = (a' : ℚ) := (div_left_inj₀ hne).mp h1
    exact_mod_cast hnum_q
  exact ⟨hnum_z, hden_nat⟩

theorem reducedNumerator_eq_div_gcd {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    reducedNumerator p q = (p - q) / (Int.gcd (p + q) (p - q) : ℤ) :=
  (reducedNumerator_and_denominator_eq hq hqp).1

theorem reducedDenominator_eq_div_gcd {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    reducedDenominator p q = (p + q).natAbs / Int.gcd (p + q) (p - q) :=
  (reducedNumerator_and_denominator_eq hq hqp).2

theorem gcd_mul_reducedNumerator {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    (Int.gcd (p + q) (p - q) : ℤ) * reducedNumerator p q = p - q := by
  rw [reducedNumerator_eq_div_gcd hq hqp]
  exact Int.mul_ediv_cancel' (Int.gcd_dvd_right _ _)

theorem gcd_mul_reducedDenominator {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    (Int.gcd (p + q) (p - q) : ℤ) * (reducedDenominator p q : ℤ) = p + q := by
  rw [reducedDenominator_eq_div_gcd hq hqp]
  have hdvd : Int.gcd (p + q) (p - q) ∣ (p + q).natAbs :=
    Int.ofNat_dvd_left.mp (Int.gcd_dvd_left _ _)
  have hnat : Int.gcd (p + q) (p - q) * ((p + q).natAbs / Int.gcd (p + q) (p - q)) =
      (p + q).natAbs := Nat.mul_div_cancel' hdvd
  have hcast := congrArg (fun n : ℕ ↦ (n : ℤ)) hnat
  rw [Nat.cast_mul, Int.natAbs_of_nonneg (by omega)] at hcast
  exact hcast

/-- **Corollary (`\ref{cor:cases}`, odd case)**: When $\gcd(p,q) = 1$ and $p + q$ is odd,
$d(p,q) = p + q$. -/
theorem reducedDenominator_of_odd {p q : ℤ} (hq : 0 < q) (hqp : q < p)
    (hcop : Int.gcd p q = 1) (hodd : Odd (p + q)) :
    reducedDenominator p q = (p + q).natAbs := by
  rw [reducedDenominator_eq_div_gcd hq hqp,
    gcd_add_sub_eq_one_of_not_even hcop (Int.not_even_iff_odd.mpr hodd), Nat.div_one]

/-- **Corollary (`\ref{cor:cases}`, even case)**: When $\gcd(p,q) = 1$ and $p + q$ is even,
$d(p,q) = (p + q)/2$. -/
theorem reducedDenominator_of_even {p q : ℤ} (hq : 0 < q) (hqp : q < p)
    (hcop : Int.gcd p q = 1) (heven : Even (p + q)) :
    reducedDenominator p q = (p + q).natAbs / 2 := by
  rw [reducedDenominator_eq_div_gcd hq hqp, gcd_add_sub_eq_two_of_even hcop heven]

/-- **Corollary (`\ref{cor:cases}`, combined)**: Under $\gcd(p,q) = 1$,
$d(p,q) = (p+q)/2$ if $p+q$ is even and $d(p,q) = p+q$ if $p+q$ is odd. -/
theorem reducedDenominator_cases {p q : ℤ} (hq : 0 < q) (hqp : q < p)
    (hcop : Int.gcd p q = 1) :
    reducedDenominator p q =
      if Even (p + q) then (p + q).natAbs / 2 else (p + q).natAbs := by
  split_ifs with heven
  · exact reducedDenominator_of_even hq hqp hcop heven
  · exact reducedDenominator_of_odd hq hqp hcop (Int.not_even_iff_odd.mp heven)

/-- Counterexample showing coprimality $\gcd(p,q) = 1$ is necessary in Lemma `\ref{lem:gcd}`
and Corollary `\ref{cor:cases}`: for $(p,q) = (6,3)$, $\gcd(6+3, 6-3) = 3 \notin \{1,2\}$
and $d(6,3) = 3 \ne 6 + 3$. -/
theorem gcd_and_reducedDenominator_six_three :
    Int.gcd (6 + 3) (6 - 3) = 3 ∧ reducedDenominator 6 3 = 3 := by
  refine ⟨by decide, ?_⟩
  have h := reducedDenominator_eq_div_gcd (p := 6) (q := 3) (by omega) (by omega)
  rw [h]
  decide

/-- Explicit universal-quantifier refutation of Lemma `\ref{lem:gcd}` without coprimality. -/
theorem not_forall_gcd_add_sub_mem_pair :
    ¬ ∀ p q : ℤ, p > q → q > 0 →
      Int.gcd (p + q) (p - q) = 1 ∨ Int.gcd (p + q) (p - q) = 2 := by
  intro hall
  have h := hall 6 3 (by omega) (by omega)
  have hgcd : Int.gcd (6 + 3) (6 - 3) = 3 := gcd_and_reducedDenominator_six_three.1
  omega

/-- Explicit universal-quantifier refutation of Corollary `\ref{cor:cases}` without
coprimality. -/
theorem not_forall_reducedDenominator_cases :
    ¬ ∀ p q : ℤ, p > q → q > 0 →
      reducedDenominator p q =
        if Even (p + q) then (p + q).natAbs / 2 else (p + q).natAbs := by
  intro hall
  have h := hall 6 3 (by omega) (by omega)
  have hden : reducedDenominator 6 3 = 3 := gcd_and_reducedDenominator_six_three.2
  split_ifs at h with heven
  · have : ((6 : ℤ) + 3).natAbs / 2 = 4 := by decide
    omega
  · have : ((6 : ℤ) + 3).natAbs = 9 := by decide
    omega

/-- Standing-hypothesis and coprimality non-vacuity witness for Section 3:
`(p, q) = (3, 2)` satisfies `2 ≤ p`, `1 ≤ q < p`, and `gcd(p, q) = 1`. -/
theorem exists_admissible_coprime_pair :
    ∃ p q : ℤ, 2 ≤ p ∧ 1 ≤ q ∧ q < p ∧ Int.gcd p q = 1 :=
  ⟨3, 2, by decide⟩

end Papers.arxiv_2510_22635
