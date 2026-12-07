module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarosh Adenwalla, "On a Generalisation of a
   Function of Ron Graham's", arXiv:2504.19196 (v2), https://arxiv.org/abs/2504.19196v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2504_19196.Defs
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.Tactic
import Papers.arxiv_2504_19196.Appendix

/-!
# Characterization of $g_2(n) = 2n$ and Upper Bounds for $g_m(n)$

This module formalizes Sections 3 and 4 of Sarosh Adenwalla, *On a Generalisation of a Function of
Ron Graham's* (`arXiv:2504.19196v2`), proved under standard Lean axioms.

Section 3 resolves the conjecture of Kagey and Rajesh characterizing all $n \in \mathbb{N}$ for
which Graham's original function satisfies $g_2(n) = 2n$: this holds if and only if $n > 3$ is
prime, $n = 0$, or $n = 6$.

Section 4 establishes asymptotic and uniform upper bounds for the generalized function $g_m(n)$ for
all exponents $m \ge 2$:
- Tightness examples $g_2(p(p - 1)) = p(p + 1)$ and $g_2(p(2p - 1)) = p(2p + 2)$ (when $p$ and
  $2p + 1$ are prime) for Selfridge's upper bound on $g_2(n)$.
- The explicit threshold $C(m, k) = (1 - (k / (k + 1))^{1/m})^{-m}$ (`rBoundConst`) above which
  $g_m(kr) \le (k + 1)r$, its strict monotonicity in $m$, and the improved bound $C(v(m), k)$ via
  the smallest prime factor $v(m) = \mathrm{minFac}(m)$.
- The complete characterization of $g_m(n) \le 2n$ across all $m \ge 2$ and $n \in \mathbb{N}$:
  $g_m(n) \le 2n$ if and only if $(m, n) \notin \{(2, 2), (2, 3), (3, 4)\}$.
- The exact prime formula $g_m(p) = 2p$ for $(m, p) \notin \{(2, 2), (2, 3)\}$, the general
  conjecture `DoubleFixedConjecture` characterizing $g_m(n) = 2n$ together with its unconditional
  reverse implication `g_eq_two_mul_of_cases`, and its full resolution for exponents $2m$ with
  $m \ge 2$ (`g_two_mul_eq_two_mul_iff`).

## Main declarations

- `Papers.arxiv_2504_19196.g_two_prime_of_gt_three`: $g_2(p) = 2p$ for primes $p > 3$.
- `Papers.arxiv_2504_19196.g_two_mul_le` and
  `Papers.arxiv_2504_19196.g_two_le_add_one_mul_add_one`: Erdős–Selfridge product bound
  $g_2(ab) \le (a + 1)(b + 1)$ for $a \le b$.
- `Papers.arxiv_2504_19196.g_two_lt_two_mul`: $g_2(n) < 2n$ for non-prime $n \notin \{0, 6\}$.
- `Papers.arxiv_2504_19196.g_two_eq_two_mul_iff`: $g_2(n) = 2n \iff (n > 3 \text{ prime}) \lor
  n = 0 \lor n = 6$.
- `Papers.arxiv_2504_19196.g_two_prime_mul_pred` and
  `Papers.arxiv_2504_19196.g_two_prime_mul_two_mul_pred`: Selfridge lower-bound / tightness
  evaluations $g_2(p(p - 1)) = p(p + 1)$ and $g_2(p(2p - 1)) = p(2p + 2)$.
- `Papers.arxiv_2504_19196.rBoundConst`,
  `Papers.arxiv_2504_19196.g_mul_le_succ_mul_of_gt_rBoundConst`,
  `Papers.arxiv_2504_19196.exists_bound_g_mul_le_succ_mul`,
  `Papers.arxiv_2504_19196.rBoundConst_lt_rBoundConst`, and
  `Papers.arxiv_2504_19196.g_mul_le_succ_mul_of_gt_rBoundConst_minFac`: threshold bound
  $g_m(kr) \le (k + 1)r$ for $r > C(m, k)$ and its composite refinement.
- `Papers.arxiv_2504_19196.g_two_le_two_mul`,
  `Papers.arxiv_2504_19196.g_three_le_two_mul_iff`,
  `Papers.arxiv_2504_19196.g_prime_two_pow_le`, and
  `Papers.arxiv_2504_19196.g_prime_le_two_mul_of_not_pow_two`: prime-exponent $2n$ upper bounds
  for $m = 2$, $m = 3$, and primes $p \ge 5$.
- `Papers.arxiv_2504_19196.g_le_two_mul_iff` and
  `Papers.arxiv_2504_19196.g_prime_eq_two_mul_iff`: uniform upper bound $g_m(n) \le 2n$ and prime
  evaluation $g_m(p) = 2p$.
- `Papers.arxiv_2504_19196.DoubleFixedConjecture` and
  `Papers.arxiv_2504_19196.g_eq_two_mul_of_cases`: conjectured characterization of $g_m(n) = 2n$
  and proof of its sufficient conditions.
- `Papers.arxiv_2504_19196.g_two_mul_eq_two_mul_iff` and
  `Papers.arxiv_2504_19196.not_forall_g_two_mul_prime_iff_printed`: characterization of
  $g_{2m}(n) = 2n$ for $m \ge 2$ and refutation of the literal printed $(p, n)$ variable mixup.

## Source correspondence

- Section 3, Lemma 3.1 (line 151): `g_two_prime_of_gt_three`.
- Section 3, Lemma 3.2 (`\label{lemma:ab}`, line 159): `g_two_mul_le`,
  `g_two_le_add_one_mul_add_one`.
- Section 3, Lemma 3.3 (line 170): `g_two_lt_two_mul`.
- Section 3, Theorem 3.4 (`\label{conj}`, line 180): `g_two_eq_two_mul_iff`.
- Section 4, Lemma 4.1 (`\label{lemma:p}`, line 194), Corollary 4.2 (`\label{lemma:n+p}`,
  line 203), and Corollary 4.3 (`\label{lemma:2p}`, line 210): proved in
  `Papers.arxiv_2504_19196.Defs`.
- Section 4, Selfridge tightness examples and Kagey prime-multiple remark (lines 218–222):
  `g_two_prime_mul_pred`, `g_two_prime_mul_two_mul_pred`, `g_mul_prime_eq_succ_mul`.
- Section 4, Lemma 4.4 (`\label{lemma:r bound}`, lines 225–232) and composite remark (line 306):
  `rBoundConst`, `g_mul_le_succ_mul_of_gt_rBoundConst`, `exists_bound_g_mul_le_succ_mul`,
  `rBoundConst_lt_rBoundConst`, `g_mul_le_succ_mul_of_gt_rBoundConst_minFac`.
- Section 4, Lemma 4.5 (`\label{lemma:2n}`, line 237): `g_two_le_two_mul`.
- Section 4, Lemma 4.6 (`\label{lemma:3}`, line 245): `g_three_le_two_mul_iff`.
- Section 4, Lemma 4.7 (`\label{lemma:2^k}`, line 256): `g_prime_two_pow_le`.
- Section 4, Lemma 4.8 (`\label{lemma:not 2^k}`, line 270): `g_prime_le_two_mul_of_not_pow_two`.
- Section 4, Lemma 4.9 (`\label{lemma:divisible}`, line 299): `g_le_g_of_dvd` in
  `Papers.arxiv_2504_19196.Defs`.
- Section 4, Theorem 4.10 (`\label{theorem:upper}`, line 309): `g_le_two_mul_iff`.
- Section 4, Corollary 4.11 (`\label{corollary:p}`, line 318): `g_prime_eq_two_mul_iff`.
- Section 4, Conjecture 4.12 and reverse direction (lines 329–342): `DoubleFixedConjecture`,
  `doubleFixedConjecture_def`, `doubleFixedConjecture_iff`, `g_eq_two_mul_of_cases`.
- Section 4, Theorem 4.13 (lines 346–353): `g_two_mul_eq_two_mul_iff`,
  `not_forall_g_two_mul_prime_iff_printed`.

## Formalization Notes

- In Theorem 4.13 (`arXiv:2504.19196v2`, Section 4, line 347), the statement is printed as:
  "For all $m \ge 2$ and all primes $p$, we have $g_{2m}(p) = 2p$ if and only if $n$ is prime,
  $n = 0$ or $(2m, n) = (6, 6)$", mixing the prime binder $p$ on the left-hand side with the
  general natural-number argument $n$ on the right-hand side. As written, $g_{2m}(p) = 2p$ holds
  for every $m \ge 2$ and prime $p$ (witnessed at $m = 2, p = 2$), while the right-hand side fails
  at $n = 1$ (`not_forall_g_two_mul_prime_iff_printed`). Both the preceding sentence (line 344) and
  the proof (lines 350–353) establish the intended characterization for all $n \in \mathbb{N}$,
  formalized as `g_two_mul_eq_two_mul_iff`.
-/

public section

namespace Papers.arxiv_2504_19196

/-! ### Internal `buildSeq` upper-bound constructors -/

private theorem g_le_of_pair {m a₁ a₂ : ℕ} (r₁ r₂ R : ℕ)
    (h12 : a₁ < a₂)
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ m - 1) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ m - 1)
    (hprod : a₁ ^ r₁ * a₂ ^ r₂ = R ^ m) :
    g m a₁ ≤ a₂ := by
  obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
    (terms := [(a₁, r₁), (a₂, r₂)])
    (by simp [h12])
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hr₁.2
        · exact hr₂.2)
    rfl hr₁.1 rfl hr₂.1
    ⟨R, by simpa [mul_assoc] using hprod⟩
  exact g_le_of_isMProductSeq hA hh hl

private theorem g_le_of_triple {m a₁ a₂ a₃ : ℕ} (r₁ r₂ r₃ R : ℕ)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃)
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ m - 1) (hr₂ : r₂ ≤ m - 1) (hr₃ : 1 ≤ r₃ ∧ r₃ ≤ m - 1)
    (hprod : a₁ ^ r₁ * a₂ ^ r₂ * a₃ ^ r₃ = R ^ m) :
    g m a₁ ≤ a₃ := by
  have h13 : a₁ < a₃ := lt_trans h12 h23
  obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
    (terms := [(a₁, r₁), (a₂, r₂), (a₃, r₃)])
    (by simp [h12, h23, h13])
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hr₁.2
        · exact hr₂
        · exact hr₃.2)
    rfl hr₁.1 rfl hr₃.1
    ⟨R, by simpa [mul_assoc] using hprod⟩
  exact g_le_of_isMProductSeq hA hh hl

private theorem g_le_of_quad {m a₁ a₂ a₃ a₄ : ℕ} (r₁ r₂ r₃ r₄ R : ℕ)
    (h12 : a₁ < a₂) (h23 : a₂ < a₃) (h34 : a₃ < a₄)
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ m - 1) (hr₂ : r₂ ≤ m - 1) (hr₃ : r₃ ≤ m - 1)
    (hr₄ : 1 ≤ r₄ ∧ r₄ ≤ m - 1)
    (hprod : a₁ ^ r₁ * a₂ ^ r₂ * a₃ ^ r₃ * a₄ ^ r₄ = R ^ m) :
    g m a₁ ≤ a₄ := by
  have h13 : a₁ < a₃ := lt_trans h12 h23
  have h14 : a₁ < a₄ := lt_trans h13 h34
  have h24 : a₂ < a₄ := lt_trans h23 h34
  obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
    (terms := [(a₁, r₁), (a₂, r₂), (a₃, r₃), (a₄, r₄)])
    (by simp [h12, h23, h34, h13, h14, h24])
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact hr₁.2
        · exact hr₂
        · exact hr₃
        · exact hr₄.2)
    rfl hr₁.1 rfl hr₄.1
    ⟨R, by simpa [mul_assoc] using hprod⟩
  exact g_le_of_isMProductSeq hA hh hl

/-! ### Section 3: Characterization of $g_2(n) = 2n$ -/

/-- For every prime $p > 3$, $g_2(p) = 2p$. -/
theorem g_two_prime_of_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : g 2 p = 2 * p := by
  apply le_antisymm
  · let k := Nat.sqrt p
    have hk_le : k * k ≤ p := Nat.sqrt_le p
    have hk_lt_succ : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
    have hk_ne : k * k ≠ p := by
      intro heq
      exact hp.not_isSquare ⟨k, heq.symm⟩
    have hk_sq_lt : k ^ 2 < p := by
      have hlt : k * k < p := lt_of_le_of_ne hk_le hk_ne
      simpa [sq] using hlt
    have hk2 : 2 ≤ k := by nlinarith
    have hp_lt_two_sq : p < 2 * k ^ 2 := by
      rcases eq_or_lt_of_le hk2 with h2 | hk3
      · have hk_eq : k = 2 := h2.symm
        rw [hk_eq] at hk_lt_succ ⊢
        rcases hp.eq_two_or_odd with rfl | hodd <;> omega
      · nlinarith
    exact g_le_of_triple 1 1 1 (2 * k * p) hp_lt_two_sq (by omega : 2 * k ^ 2 < 2 * p)
      ⟨le_rfl, le_rfl⟩ le_rfl ⟨le_rfl, le_rfl⟩ (by ring)
  · exact two_mul_le_g_of_prime (by decide : 2 ≤ 2) hp

/-- Erdős–Selfridge product bound: for all $a, b \in \mathbb{N}$ with $a \le b$,
$g_2(ab) \le (a + 1)(b + 1)$. -/
theorem g_two_mul_le {a b : ℕ} (hab : a ≤ b) : g 2 (a * b) ≤ (a + 1) * (b + 1) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [g_zero (by decide : 2 ≤ 2)]
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · have hg : g 2 (a * a) = a * a := by
        simpa [sq] using g_pow_self (by decide : 2 ≤ 2) a
      rw [hg]
      nlinarith
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      exact g_le_of_quad (a₂ := a * (b + 1)) (a₃ := (a + 1) * b)
        1 1 1 1 (a * (a + 1) * b * (b + 1))
        (by nlinarith) (by nlinarith) (by nlinarith)
        ⟨le_rfl, le_rfl⟩ le_rfl le_rfl ⟨le_rfl, le_rfl⟩ (by ring)

/-- Explicit-factorization form of the Erdős–Selfridge product bound: if $n = ab$ with $a \le b$,
then $g_2(n) \le (a + 1)(b + 1)$. -/
theorem g_two_le_add_one_mul_add_one {n a b : ℕ} (hn : n = a * b) (hab : a ≤ b) :
    g 2 n ≤ (a + 1) * (b + 1) :=
  hn ▸ g_two_mul_le hab

/-- If $n \in \mathbb{N}$ is not prime and $n \notin \{0, 6\}$, then $g_2(n) < 2n$. -/
theorem g_two_lt_two_mul {n : ℕ} (hnp : ¬ n.Prime) (hn0 : n ≠ 0) (hn6 : n ≠ 6) :
    g 2 n < 2 * n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [g_one (by decide : 2 ≤ 2)]; decide
  · let a := n.minFac
    let b := n / a
    have ha_prime : a.Prime := Nat.minFac_prime hn1
    have ha_two : 2 ≤ a := ha_prime.two_le
    have hdvd : a ∣ n := Nat.minFac_dvd n
    have hn_eq : n = a * b := (Nat.mul_div_cancel' hdvd).symm
    have ha_sq : a ^ 2 ≤ n := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hn0) hnp
    have hab : a ≤ b := by nlinarith
    rcases eq_or_lt_of_le ha_two with ha2 | ha3
    · have ha_eq : a = 2 := ha2.symm
      rw [ha_eq] at hn_eq hab
      rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with hb2 | hb3 | hb4
      · rw [hb2] at hn_eq
        rw [hn_eq, g_four_of_even (by decide : 2 ≤ 2) (by decide : 2 ∣ 2)]; decide
      · rw [hb3] at hn_eq; exact absurd hn_eq hn6
      · exact lt_of_le_of_lt (g_two_le_add_one_mul_add_one hn_eq hab) (by omega)
    · exact lt_of_le_of_lt (g_two_le_add_one_mul_add_one hn_eq hab) (by nlinarith)

/-- Complete characterization of $g_2(n) = 2n$: for all $n \in \mathbb{N}$, $g_2(n) = 2n$ holds if
and only if $n > 3$ is prime, $n = 0$, or $n = 6$. -/
theorem g_two_eq_two_mul_iff (n : ℕ) :
    g 2 n = 2 * n ↔ (3 < n ∧ n.Prime) ∨ n = 0 ∨ n = 6 := by
  constructor
  · intro hg
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inr (Or.inl rfl)
    rcases eq_or_ne n 6 with rfl | hn6
    · exact Or.inr (Or.inr rfl)
    have hp : n.Prime := by
      by_contra hnp
      exact (g_two_lt_two_mul hnp hn0 hn6).ne hg
    have hn2 : n ≠ 2 := by rintro rfl; rw [g_two_two] at hg; omega
    have hn3 : n ≠ 3 := by rintro rfl; rw [g_two_three] at hg; omega
    have hge2 : 2 ≤ n := hp.two_le
    exact Or.inl ⟨by omega, hp⟩
  · rintro (⟨hn3, hp⟩ | rfl | rfl)
    · exact g_two_prime_of_gt_three hp hn3
    · exact g_zero (by decide : 2 ≤ 2)
    · exact g_two_six

/-! ### Section 4: Selfridge tightness examples -/

private theorem exists_coprime_mul_prime_or_cube_le {q c : ℕ} {A : List ℕ}
    (hq : q.Prime) (hcop : Nat.Coprime c q) (hcorr : IsCorrespondingSeq 2 (q * c) A) :
    (∃ r : ℕ, r * q ∈ A ∧ c < r ∧ Nat.Coprime r q) ∨ q ^ 3 ≤ g 2 (q * c) := by
  have hmem : c * q ^ 1 ∈ A := (by ring : c * q ^ 1 = q * c) ▸ hcorr.head_mem
  have hmin : ∀ x ∈ A, q ∣ x → c * q ^ 1 ≤ x := fun x hx _ ↦
    (by ring : c * q ^ 1 = q * c) ▸ (hcorr.bounds_of_mem hx).1
  obtain ⟨r, s, hrs_mem, hrs_ne, hr_cop, hs_ndvd⟩ :=
    exists_distinct_mul_prime_pow_of_min_dvd (by decide : 2 ≤ 2) hq hcorr.isMProductSeq hcop
      (by decide : Nat.Coprime 1 2) hmem hmin
  have hrs_le : r * q ^ s ≤ g 2 (q * c) := (hcorr.bounds_of_mem hrs_mem).2
  have hr_pos : 1 ≤ r := by
    rcases eq_or_ne r 0 with rfl | _
    · exact absurd (by simpa using hr_cop) hq.ne_one
    · omega
  rcases (by omega : s = 1 ∨ 3 ≤ s) with rfl | hs3
  · have hge_head : c * q ≤ r * q := by
      have hb := (hcorr.bounds_of_mem hrs_mem).1
      rw [pow_one] at hrs_mem hb
      linarith
    have hlt_mul : c * q < r * q :=
      lt_of_le_of_ne hge_head (by simpa [pow_one] using hrs_ne.symm)
    exact Or.inl ⟨r, by simpa [pow_one] using hrs_mem, (Nat.mul_lt_mul_right hq.pos).mp hlt_mul,
      hr_cop⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hs3
    have hpow_ge : q ^ 3 ≤ r * q ^ (d + 3) := by
      calc
        q ^ 3 = 1 * (1 * q ^ 3) := by ring
        _ ≤ r * (q ^ d * q ^ 3) :=
          Nat.mul_le_mul hr_pos (Nat.mul_le_mul_right (q ^ 3) (Nat.one_le_pow d q hq.pos))
        _ = r * q ^ (d + 3) := by rw [pow_add]
    exact Or.inr (le_trans hpow_ge hrs_le)

/-- For every prime $p$, $g_2(p(p - 1)) = p(p + 1)$, realized by the sequence
$p(p - 1), (p - 1)(p + 1), p(p + 1)$. -/
theorem g_two_prime_mul_pred {p : ℕ} (hp : p.Prime) :
    g 2 (p * (p - 1)) = p * (p + 1) := by
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨u, rfl⟩ : ∃ u, p = u + 2 := Nat.exists_eq_add_of_le' hp2
  apply le_antisymm
  · have hsub : u + 2 - 1 = u + 1 := by omega
    rw [hsub]
    exact g_le_of_triple (a₂ := (u + 1) * (u + 2 + 1)) 1 1 1 ((u + 2) * (u + 1) * (u + 3))
      (by nlinarith) (by nlinarith)
      ⟨le_rfl, le_rfl⟩ le_rfl ⟨le_rfl, le_rfl⟩ (by ring)
  · set q := u + 2
    obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by decide : 2 ≤ 2) (q * (q - 1))
    have hcop : Nat.Coprime (q - 1) q := by
      have hsub : q - 1 + 1 = q := by omega
      simpa [hsub] using (Nat.coprime_self_add_right (m := q - 1) (n := 1)).mpr
        (Nat.coprime_one_right (q - 1))
    rcases exists_coprime_mul_prime_or_cube_le hp hcop hcorr with
      ⟨r, hr_mem, hr_gt, hr_cop⟩ | hcube
    · have hr_ne_q : r ≠ q := by rintro rfl; exact hp.ne_one (by simpa using hr_cop)
      have hr_ge_succ : q + 1 ≤ r := by omega
      have hmul : q * (q + 1) ≤ r * q := by
        have := Nat.mul_le_mul_right q hr_ge_succ; linarith
      exact le_trans hmul (hcorr.bounds_of_mem hr_mem).2
    · have hq3 : q * (q + 1) ≤ q ^ 3 := by
        change (u + 2) * (u + 2 + 1) ≤ (u + 2) ^ 3; ring_nf; omega
      exact le_trans hq3 hcube

/-- If both $p$ and $2p + 1$ are prime, then $g_2(p(2p - 1)) = p(2p + 2)$, realized by the
sequence $p(2p - 1), 2p^2, (p + 1)(2p - 1), p(2p + 2)$. -/
theorem g_two_prime_mul_two_mul_pred {p : ℕ} (hp : p.Prime) (hp2 : (2 * p + 1).Prime) :
    g 2 (p * (2 * p - 1)) = p * (2 * p + 2) := by
  rcases eq_or_lt_of_le hp.two_le with h2 | hp3
  · subst h2
    simpa using g_two_six
  · obtain ⟨u, rfl⟩ : ∃ u, p = u + 3 := Nat.exists_eq_add_of_le' hp3
    apply le_antisymm
    · have hsub : 2 * (u + 3) - 1 = 2 * u + 5 := by omega
      rw [hsub]
      exact g_le_of_quad (a₂ := 2 * (u + 3) ^ 2) (a₃ := (u + 4) * (2 * u + 5))
        1 1 1 1 (2 * (u + 3) ^ 2 * (u + 4) * (2 * u + 5))
        (by nlinarith) (by nlinarith) (by nlinarith)
        ⟨le_rfl, le_rfl⟩ le_rfl le_rfl ⟨le_rfl, le_rfl⟩ (by ring)
    · set q := u + 3
      have hq_pos : 0 < q := by omega
      obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by decide : 2 ≤ 2) (q * (2 * q - 1))
      have hcop : Nat.Coprime (2 * q - 1) q := by
        refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
        have h2q : q ∣ 2 * q := dvd_mul_left q 2
        rw [show 2 * q = (2 * q - 1) + 1 by omega] at h2q
        exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).mp h2q)
      rcases exists_coprime_mul_prime_or_cube_le hp hcop hcorr with
        ⟨r, hr_mem, hr_gt, hr_cop⟩ | hcube
      · have hr_ne_2q : r ≠ 2 * q := by
          rintro rfl
          have hd : q ∣ Nat.gcd (2 * q) q := Nat.dvd_gcd (dvd_mul_left q 2) (dvd_refl q)
          rw [hr_cop.gcd_eq_one] at hd
          exact hp.not_dvd_one hd
        rcases (by omega : r = 2 * q + 1 ∨ 2 * q + 2 ≤ r) with rfl | hr_big
        · have hmem2 : q * (2 * q + 1) ^ 1 ∈ A :=
            (by ring : q * (2 * q + 1) ^ 1 = (2 * q + 1) * q) ▸ hr_mem
          have hcop2 : Nat.Coprime q (2 * q + 1) := by
            refine (hp2.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
            have := Nat.le_of_dvd hq_pos hdvd; omega
          have hmin2 : ∀ x ∈ A, (2 * q + 1) ∣ x → q * (2 * q + 1) ^ 1 ≤ x := by
            rintro x hx ⟨v, rfl⟩
            have hbx : q * (2 * q - 1) ≤ (2 * q + 1) * v := (hcorr.bounds_of_mem hx).1
            have hv : q ≤ v := by
              rw [show 2 * q - 1 = 2 * u + 5 by omega] at hbx
              change (u + 3) * (2 * u + 5) ≤ (2 * (u + 3) + 1) * v at hbx
              change u + 3 ≤ v; nlinarith
            calc
              q * (2 * q + 1) ^ 1 = (2 * q + 1) * q := by ring
              _ ≤ (2 * q + 1) * v := Nat.mul_le_mul_left (2 * q + 1) hv
          obtain ⟨w, hw_mem, -, hw_ge⟩ :=
            exists_gt_dvd_of_min_dvd (by decide : 2 ≤ 2) hp2 hcorr.isMProductSeq hcop2 le_rfl
              (by decide : Nat.Coprime 1 2) hmem2 hmin2
          have hgoal : q * (2 * q + 2) ≤ q * (2 * q + 1) ^ 1 + (2 * q + 1) := by
            rw [pow_one]; nlinarith
          exact le_trans (le_trans hgoal hw_ge) (hcorr.bounds_of_mem hw_mem).2
        · have hmul : q * (2 * q + 2) ≤ r * q := by
            have := Nat.mul_le_mul_right q hr_big; linarith
          exact le_trans hmul (hcorr.bounds_of_mem hr_mem).2
      · have hq3 : q * (2 * q + 2) ≤ q ^ 3 := by
          change (u + 3) * (2 * (u + 3) + 2) ≤ (u + 3) ^ 3; ring_nf; omega
        exact le_trans hq3 hcube

/-! ### Section 4: Threshold upper bound $g_m(kr) \le (k + 1)r$ -/

/-- Explicit real threshold $C(m, k) = (1 - (k / (k + 1))^{1/m})^{-m}$ above which
$g_m(kr) \le (k + 1)r$. -/
noncomputable def rBoundConst (m k : ℕ) : ℝ :=
  (1 - ((k : ℝ) / ((k : ℝ) + 1)) ^ (1 / (m : ℝ))) ^ (-(m : ℤ))

/-- Definitional unfolding of `rBoundConst`. -/
theorem rBoundConst_def (m k : ℕ) :
    rBoundConst m k = (1 - ((k : ℝ) / ((k : ℝ) + 1)) ^ (1 / (m : ℝ))) ^ (-(m : ℤ)) := by
  rfl

private theorem exists_nat_in_open_interval {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1 < b) :
    ∃ l : ℕ, a < (l : ℝ) ∧ (l : ℝ) < b := by
  refine ⟨⌊a⌋₊ + 1, ?_, ?_⟩
  · exact_mod_cast Nat.lt_floor_add_one a
  · push_cast
    linarith [Nat.floor_le ha]

private theorem rpow_one_div_pow_eq {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : m ≠ 0) :
    (x ^ (1 / (m : ℝ))) ^ m = x := by
  have hm_real : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hm_real, Real.rpow_one]

/-- For every $m \ge 2$, $k \ge 1$, and $r \in \mathbb{N}$ satisfying $r > C(m, k)$,
$g_m(kr) \le (k + 1)r$. -/
theorem g_mul_le_succ_mul_of_gt_rBoundConst {m k r : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hr : rBoundConst m k < (r : ℝ)) : g m (k * r) ≤ (k + 1) * r := by
  rw [rBoundConst_def] at hr
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let c : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hc_pos : 0 < c := div_pos hk_pos hk1_pos
  have hc_lt_one : c < 1 := (div_lt_one hk1_pos).mpr (by linarith)
  let x : ℝ := c ^ (1 / (m : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hc_pos _
  have hx_lt_one : x < 1 := Real.rpow_lt_one hc_pos.le hc_lt_one (by positivity)
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx_lt_one
  have hpow_pos : 0 < (1 - x) ^ m := pow_pos h1x_pos m
  have hzpow : (1 - x) ^ (-(m : ℤ)) = ((1 - x) ^ m)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [hzpow] at hr
  have hr_pos : 0 < (r : ℝ) := lt_trans (inv_pos.mpr hpow_pos) hr
  have hr_nat_pos : 1 ≤ r := Nat.succ_le_of_lt (Nat.cast_pos.mp hr_pos)
  let R : ℝ := (r : ℝ) ^ (1 / (m : ℝ))
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr_pos _
  have hRm : R ^ m = (r : ℝ) := rpow_one_div_pow_eq hr_pos.le hm_ne
  have hxm : x ^ m = c := rpow_one_div_pow_eq hc_pos.le hm_ne
  have hprod_gt_one : 1 < (R * (1 - x)) ^ m := by
    rw [mul_pow, hRm]
    exact (inv_lt_iff_one_lt_mul₀ hpow_pos).mp hr
  have hgap : 1 < R * (1 - x) := by
    by_contra hle
    push Not at hle
    have hpow_le : (R * (1 - x)) ^ m ≤ 1 := pow_le_one₀ (mul_pos hR_pos h1x_pos).le hle
    linarith
  have hgap2 : R * x + 1 < R := by linarith
  have hgap1 : R + 1 < R / x := by
    have hdiv : 1 < R * (1 - x) / x := (one_lt_div hx_pos).mpr (by linarith)
    have hid : R / x - R = R * (1 - x) / x := by field_simp
    linarith
  obtain ⟨l₁, hl₁_lo, hl₁_hi⟩ := exists_nat_in_open_interval hR_pos.le hgap1
  obtain ⟨l₂, hl₂_lo, hl₂_hi⟩ := exists_nat_in_open_interval (mul_pos hR_pos hx_pos).le hgap2
  have hl₁_pow_lo : (r : ℝ) < (l₁ : ℝ) ^ m := by
    rw [← hRm]
    exact pow_lt_pow_left₀ hl₁_lo hR_pos.le hm_ne
  have hl₁_pow_hi : (k : ℝ) * (l₁ : ℝ) ^ m < ((k : ℝ) + 1) * (r : ℝ) := by
    have hlt : (l₁ : ℝ) ^ m < (R / x) ^ m :=
      pow_lt_pow_left₀ hl₁_hi (lt_trans hR_pos hl₁_lo).le hm_ne
    rw [div_pow, hRm, hxm] at hlt
    have hmul1 : (l₁ : ℝ) ^ m * c < (r : ℝ) := (lt_div_iff₀ hc_pos).mp hlt
    have hmul2 : (l₁ : ℝ) ^ m * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) <
        (r : ℝ) * ((k : ℝ) + 1) := mul_lt_mul_of_pos_right hmul1 hk1_pos
    have hsimp : (l₁ : ℝ) ^ m * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) =
        (k : ℝ) * (l₁ : ℝ) ^ m := by field_simp
    linarith
  have hl₂_pow_lo : (k : ℝ) * (r : ℝ) < ((k : ℝ) + 1) * (l₂ : ℝ) ^ m := by
    have hlt : (R * x) ^ m < (l₂ : ℝ) ^ m :=
      pow_lt_pow_left₀ hl₂_lo (mul_pos hR_pos hx_pos).le hm_ne
    rw [mul_pow, hRm, hxm] at hlt
    have hmul : (r : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) <
        (l₂ : ℝ) ^ m * ((k : ℝ) + 1) := mul_lt_mul_of_pos_right hlt hk1_pos
    have hsimp : (r : ℝ) * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) =
        (k : ℝ) * (r : ℝ) := by field_simp
    linarith
  have hl₂_pow_hi : (l₂ : ℝ) ^ m < (r : ℝ) := by
    rw [← hRm]
    exact pow_lt_pow_left₀ hl₂_hi (lt_trans (mul_pos hR_pos hx_pos) hl₂_lo).le hm_ne
  have hr_lt_l₁ : r < l₁ ^ m := by exact_mod_cast hl₁_pow_lo
  have ht₁_lo : k * r < k * l₁ ^ m := Nat.mul_lt_mul_of_pos_left hr_lt_l₁ (by omega)
  have ht₁_hi : k * l₁ ^ m < (k + 1) * r := by exact_mod_cast hl₁_pow_hi
  have ht₂_lo : k * r < (k + 1) * l₂ ^ m := by exact_mod_cast hl₂_pow_lo
  have hl₂_lt_r : l₂ ^ m < r := by exact_mod_cast hl₂_pow_hi
  have ht₂_hi : (k + 1) * l₂ ^ m < (k + 1) * r := Nat.mul_lt_mul_of_pos_left hl₂_lt_r (by omega)
  let t₁ := k * l₁ ^ m
  let t₂ := (k + 1) * l₂ ^ m
  let S := k * (k + 1) * r * l₁ ^ (m - 1) * l₂
  have hprod_id : (k * r) ^ 1 * t₁ ^ (m - 1) * t₂ ^ 1 * ((k + 1) * r) ^ (m - 1) = S ^ m := by
    dsimp [t₁, t₂, S]
    have hm1 : m - 1 + 1 = m := by omega
    calc
      (k * r) ^ 1 * (k * l₁ ^ m) ^ (m - 1) * ((k + 1) * l₂ ^ m) ^ 1 *
          ((k + 1) * r) ^ (m - 1)
        = (k ^ (m - 1) * k) * ((k + 1) ^ (m - 1) * (k + 1)) * (r ^ (m - 1) * r) *
            (l₁ ^ (m - 1)) ^ m * l₂ ^ m := by
          simp only [pow_one, mul_pow]
          rw [← pow_mul, mul_comm m (m - 1), pow_mul]
          ring
      _ = k ^ m * (k + 1) ^ m * r ^ m * (l₁ ^ (m - 1)) ^ m * l₂ ^ m := by
          rw [← pow_succ, ← pow_succ, ← pow_succ, hm1]
      _ = (k * (k + 1) * r * l₁ ^ (m - 1) * l₂) ^ m := by
          simp only [mul_pow]
  rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
  · exact g_le_of_quad 1 (m - 1) 1 (m - 1) S ht₁_lo hlt ht₂_hi
      ⟨le_rfl, by omega⟩ le_rfl (by omega) ⟨by omega, le_rfl⟩ hprod_id
  · have ht₁_pow : t₁ ^ (m - 1) * t₂ ^ 1 = t₁ ^ m := by
      rw [← heq, pow_one, ← pow_succ, show m - 1 + 1 = m by omega]
    have hmul_eq : t₁ ^ m * ((k * r) ^ 1 * ((k + 1) * r) ^ (m - 1)) = S ^ m := by
      calc
        t₁ ^ m * ((k * r) ^ 1 * ((k + 1) * r) ^ (m - 1))
          = (k * r) ^ 1 * (t₁ ^ (m - 1) * t₂ ^ 1) * ((k + 1) * r) ^ (m - 1) := by
            rw [ht₁_pow]; ring
        _ = S ^ m := by rw [← hprod_id]; ring
    have hdvd_pow : t₁ ^ m ∣ S ^ m := ⟨(k * r) ^ 1 * ((k + 1) * r) ^ (m - 1), hmul_eq.symm⟩
    rw [Nat.pow_dvd_iff_dvd_floorRoot, Nat.floorRoot_pow_self (by omega)] at hdvd_pow
    obtain ⟨Q, hQ⟩ := hdvd_pow
    have ht₁_pos : 0 < t₁ ^ m := pow_pos (by omega : 0 < t₁) m
    have hQ_pow : (k * r) ^ 1 * ((k + 1) * r) ^ (m - 1) = Q ^ m :=
      Nat.eq_of_mul_eq_mul_left ht₁_pos (by rw [hmul_eq, hQ, mul_pow])
    exact g_le_of_pair 1 (m - 1) Q (by omega : k * r < (k + 1) * r)
      ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ hQ_pow
  · exact g_le_of_quad 1 1 (m - 1) (m - 1) S ht₂_lo hgt ht₁_hi
      ⟨le_rfl, by omega⟩ (by omega) le_rfl ⟨by omega, le_rfl⟩
      (by linear_combination hprod_id)

/-- Existential asymptotic bound: for every $m \ge 2$ and $k \ge 1$, there exists $C \in \mathbb{R}$
such that $g_m(kr) \le (k + 1)r$ for all $r \in \mathbb{N}$ with $r > C$. -/
theorem exists_bound_g_mul_le_succ_mul (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ r : ℕ, C < (r : ℝ) → g m (k * r) ≤ (k + 1) * r :=
  ⟨rBoundConst m k, fun _ hr ↦ g_mul_le_succ_mul_of_gt_rBoundConst hm hk hr⟩

/-- For fixed $k \ge 1$, the threshold $C(m, k)$ is strictly increasing in $m \ge 1$. -/
theorem rBoundConst_lt_rBoundConst {m₁ m₂ k : ℕ} (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) (hk : 1 ≤ k) :
    rBoundConst m₁ k < rBoundConst m₂ k := by
  rw [rBoundConst_def, rBoundConst_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  let c : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  have hc_pos : 0 < c := div_pos hk_pos hk1_pos
  have hc_lt_one : c < 1 := (div_lt_one hk1_pos).mpr (by linarith)
  have hm₁_pos : (0 : ℝ) < (m₁ : ℝ) := by positivity
  have hm₁_lt_m₂ : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hlt
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := lt_trans hm₁_pos hm₁_lt_m₂
  have hinv_lt : 1 / (m₂ : ℝ) < 1 / (m₁ : ℝ) := one_div_lt_one_div_of_lt hm₁_pos hm₁_lt_m₂
  have hrpow_lt : c ^ (1 / (m₁ : ℝ)) < c ^ (1 / (m₂ : ℝ)) :=
    Real.rpow_lt_rpow_of_exponent_gt hc_pos hc_lt_one hinv_lt
  let u₁ : ℝ := 1 - c ^ (1 / (m₁ : ℝ))
  let u₂ : ℝ := 1 - c ^ (1 / (m₂ : ℝ))
  have hu₂_pos : 0 < u₂ := sub_pos.mpr
    (Real.rpow_lt_one hc_pos.le hc_lt_one (by positivity))
  have hu₂_lt_one : u₂ < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos hc_pos _)
  have hu₂_lt_u₁ : u₂ < u₁ := sub_lt_sub_left hrpow_lt 1
  have hpow1 : u₂ ^ m₂ < u₂ ^ m₁ := pow_lt_pow_right_of_lt_one₀ hu₂_pos hu₂_lt_one hlt
  have hpow2 : u₂ ^ m₁ < u₁ ^ m₁ := pow_lt_pow_left₀ hu₂_lt_u₁ hu₂_pos.le (by omega)
  have hpow_lt : u₂ ^ m₂ < u₁ ^ m₁ := lt_trans hpow1 hpow2
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  exact inv_strictAnti₀ (pow_pos hu₂_pos m₂) hpow_lt

/-- Composite-exponent threshold refinement: letting $v(m) = \mathrm{minFac}(m)$ be the smallest
prime dividing $m \ge 2$, if $k \ge 1$ and $r > C(\mathrm{minFac}(m), k)$, then
$g_m(kr) \le (k + 1)r$. -/
theorem g_mul_le_succ_mul_of_gt_rBoundConst_minFac {m k r : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (hr : rBoundConst m.minFac k < (r : ℝ)) : g m (k * r) ≤ (k + 1) * r := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  exact le_trans (g_le_g_of_dvd hp.two_le (Nat.minFac_dvd m) (k * r))
    (g_mul_le_succ_mul_of_gt_rBoundConst hp.two_le hk hr)

/-- Exact evaluation for large prime multiples: for every $m \ge 2$, $k \ge 1$, and prime $p$ with
$k < p$ and $C(m, k) < p$, $g_m(kp) = (k + 1)p$. -/
theorem g_mul_prime_eq_succ_mul {m k p : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) (hp : p.Prime)
    (hkp : k < p) (hr : rBoundConst m k < (p : ℝ)) : g m (k * p) = (k + 1) * p := by
  apply le_antisymm (g_mul_le_succ_mul_of_gt_rBoundConst hm hk hr)
  have hcop : Nat.Coprime k p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ not_le_of_gt hkp (Nat.le_of_dvd (by omega) hdvd)).symm
  have hexact : ExactPrimePowDvd p 1 (k * p) := by
    simpa using exactPrimePowDvd_mul_prime_pow (k := 1) hp hcop
  have hge := add_prime_le_g hm hp le_rfl (Nat.coprime_one_left m) hexact
  linarith

/-! ### Section 4: Prime-exponent $2n$ upper bounds -/

/-- For every $n \ge 4$, $g_2(n) \le 2n$. -/
theorem g_two_le_two_mul {n : ℕ} (hn : 4 ≤ n) : g 2 n ≤ 2 * n := by
  by_cases hp : n.Prime
  · exact (g_two_prime_of_gt_three hp (by omega)).le
  · rcases eq_or_ne n 6 with rfl | hn6
    · exact g_two_six.le
    · exact (g_two_lt_two_mul hp (by omega) hn6).le

private theorem rBoundConst_three_one_lt_114 : rBoundConst 3 1 < 114 := by
  rw [rBoundConst_def]
  push_cast
  have hc_eq : ((1 : ℝ) / (1 + 1)) = 1 / 2 := by norm_num
  rw [hc_eq]
  let x : ℝ := ((1 / 2 : ℝ)) ^ (1 / (3 : ℝ))
  have hx_cube : x ^ 3 = 1 / 2 := rpow_one_div_pow_eq (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  have hx_lt : x < 127 / 160 := by
    by_contra hge
    push Not at hge
    have hcube_le : (127 / 160 : ℝ) ^ 3 ≤ x ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hge 3
    rw [hx_cube] at hcube_le
    norm_num at hcube_le
  have h1x_gt : (33 / 160 : ℝ) < 1 - x := by linarith
  have hpow_gt : (33 / 160 : ℝ) ^ 3 < (1 - x) ^ 3 :=
    pow_lt_pow_left₀ h1x_gt (by norm_num) (by decide : (3 : ℕ) ≠ 0)
  have hinv_lt : (114 : ℝ)⁻¹ < (1 - x) ^ 3 := lt_trans (by norm_num) hpow_gt
  rw [zpow_neg (1 - x) 3]
  simpa using (inv_lt_comm₀ (pow_pos (by linarith) 3) (by norm_num)).mpr hinv_lt

/-- For all $n \in \mathbb{N}$, $g_3(n) \le 2n$ holds if and only if $n \ne 4$. -/
theorem g_three_le_two_mul_iff (n : ℕ) : g 3 n ≤ 2 * n ↔ n ≠ 4 := by
  constructor
  · rintro hle rfl
    rw [g_three_four] at hle
    omega
  · intro hn4
    rcases lt_or_ge n 114 with hlt114 | hge114
    · rcases (by omega :
          n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
          (9 ≤ n ∧ n ≤ 15) ∨ n = 16 ∨ (17 ≤ n ∧ n ≤ 31) ∨
          (32 ≤ n ∧ n ≤ 53) ∨ n = 54 ∨ (55 ≤ n ∧ n ≤ 107) ∨ (108 ≤ n ∧ n ≤ 113)) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        h9 | rfl | h17 | h32 | rfl | h55 | h108
      · simp [g_zero (by decide : 2 ≤ 3)]
      · rw [g_one (by decide : 2 ≤ 3)]; decide
      · rw [g_two_of_gt_two (by decide : 2 < 3)]
      · rw [g_three_of_gt_two (by decide : 2 < 3)]
      · rw [g_five (by decide : 2 ≤ 3)]
      · rw [g_three_six]
      · rw [g_seven (by decide : 2 ≤ 3)]
      · have hg8 : g 3 (2 ^ 3) = 2 ^ 3 := g_pow_self (by decide : 2 ≤ 3) 2
        norm_num at hg8; omega
      · exact g_le_of_triple (a₂ := 16) 1 1 2 (4 * n) (by omega) (by omega)
          ⟨le_rfl, by decide⟩ (by decide) ⟨by decide, le_rfl⟩ (by ring)
      · exact g_le_of_pair 2 2 64 (by decide : 16 < 32)
          ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ (by norm_num)
      · exact g_le_of_triple (a₂ := 32) 2 1 1 (4 * n) (by omega) (by omega)
          ⟨by decide, le_rfl⟩ (by decide) ⟨le_rfl, by decide⟩ (by ring)
      · exact g_le_of_triple (a₂ := 54) 1 1 2 (6 * n) (by omega) (by omega)
          ⟨le_rfl, by decide⟩ (by decide) ⟨by decide, le_rfl⟩ (by ring)
      · exact g_le_of_pair 2 2 324 (by decide : 54 < 108)
          ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ (by norm_num)
      · exact g_le_of_triple (a₂ := 108) 2 1 1 (6 * n) (by omega) (by omega)
          ⟨by decide, le_rfl⟩ (by decide) ⟨le_rfl, by decide⟩ (by ring)
      · exact g_le_of_triple (a₂ := 128) 1 1 2 (8 * n) (by omega) (by omega)
          ⟨le_rfl, by decide⟩ (by decide) ⟨by decide, le_rfl⟩ (by ring)
    · have hr : rBoundConst 3 1 < (n : ℝ) :=
        lt_of_lt_of_le rBoundConst_three_one_lt_114 (by exact_mod_cast hge114)
      simpa using g_mul_le_succ_mul_of_gt_rBoundConst (by decide : 2 ≤ 3) le_rfl hr

/-- For every prime $p \ge 5$ and every $k \in \mathbb{N}$, $g_p(2^k) \le 2^{k+1}$. -/
theorem g_prime_two_pow_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (k : ℕ) :
    g p (2 ^ k) ≤ 2 ^ (k + 1) := by
  let a := k % p
  have ha_lt : a < p := Nat.mod_lt k hp.pos
  rcases eq_or_ne a 0 with ha0 | ha_ne0
  · obtain ⟨q, rfl⟩ : p ∣ k := Nat.dvd_of_mod_eq_zero ha0
    have hg : g p ((2 ^ q) ^ p) = (2 ^ q) ^ p := g_pow_self hp.two_le (2 ^ q)
    rw [← pow_mul, mul_comm q p] at hg
    rw [hg]
    exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_succ _)
  · rcases eq_or_ne a (p - 1) with hap1 | ha_nep1
    · let s := k / p + 1
      have hs_pos : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le _)
      have hsp : k + 1 = s * p := by
        have hdiv := Nat.div_add_mod k p
        change p * (k / p) + a = k at hdiv
        rw [hap1] at hdiv
        dsimp [s]
        linarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
      have hsp5 : 5 ≤ s * p := by nlinarith
      obtain ⟨d, hd⟩ : ∃ d, s * p = d + 5 := Nat.exists_eq_add_of_le' hsp5
      have hk_eq : k = d + 4 := by omega
      have hpow_pos : 0 < 2 ^ d := pow_pos (by decide : 0 < 2) d
      have hu12 : 2 ^ k < 9 * 2 ^ (d + 1) := by
        rw [hk_eq, pow_add, pow_add]; linarith
      have hu23 : 9 * 2 ^ (d + 1) < 3 * 2 ^ (d + 3) := by rw [pow_add, pow_add]; linarith
      have hu34 : 3 * 2 ^ (d + 3) < 27 * 2 ^ d := by rw [pow_add]; linarith
      have hu45 : 27 * 2 ^ d ≤ 2 ^ (k + 1) := by
        rw [hsp, hd, pow_add]; linarith
      let e := (p - 2) * s - 2
      have he_eq : e * p = (d + 4) + (d + 1) + (p - 5) * (d + 3) + d := by
        dsimp [e]
        have hp3 : 3 ≤ p - 2 := by omega
        have hge : 2 ≤ (p - 2) * s := by nlinarith
        zify [hge, hp5, (by omega : 2 ≤ p)] at hd ⊢
        linear_combination ((p : ℤ) - 2) * hd
      have hprod : (2 ^ k) ^ 1 * (9 * 2 ^ (d + 1)) ^ 1 *
          (3 * 2 ^ (d + 3)) ^ (p - 5) * (27 * 2 ^ d) ^ 1 = (3 * 2 ^ e) ^ p := by
        rw [hk_eq]
        calc
          (2 ^ (d + 4)) ^ 1 * (9 * 2 ^ (d + 1)) ^ 1 *
              (3 * 2 ^ (d + 3)) ^ (p - 5) * (27 * 2 ^ d) ^ 1
            = (3 ^ 2 * 3 ^ (p - 5) * 3 ^ 3) *
                (2 ^ (d + 4) * 2 ^ (d + 1) * (2 ^ (d + 3)) ^ (p - 5) * 2 ^ d) := by
              simp only [pow_one, mul_pow]; ring
          _ = 3 ^ (2 + (p - 5) + 3) *
                2 ^ ((d + 4) + (d + 1) + (p - 5) * (d + 3) + d) := by
              simp only [← pow_add, ← pow_mul, mul_comm (d + 3) (p - 5)]
          _ = (3 * 2 ^ e) ^ p := by
              rw [show 2 + (p - 5) + 3 = p by omega, ← he_eq, mul_pow, ← pow_mul,
                mul_comm e p]
      exact le_trans
        (g_le_of_quad 1 1 (p - 5) 1 (3 * 2 ^ e) hu12 hu23 hu34
          ⟨le_rfl, by omega⟩ (by omega) (by omega) ⟨le_rfl, by omega⟩ hprod)
        hu45
    · have h1 : 1 ≤ a + 1 ∧ a + 1 ≤ p - 1 := by omega
      have h2 : 1 ≤ p - a ∧ p - a ≤ p - 1 := by omega
      have hexp : k * (a + 1) + (k + 1) * (p - a) = (k + 1 + k / p) * p := by
        have hdiv := Nat.div_add_mod k p
        change p * (k / p) + a = k at hdiv
        zify [show a ≤ p by omega] at hdiv ⊢
        linear_combination -hdiv
      have hprod : (2 ^ k) ^ (a + 1) * (2 ^ (k + 1)) ^ (p - a) =
          (2 ^ (k + 1 + k / p)) ^ p := by
        rw [← pow_mul, ← pow_mul, ← pow_add, hexp, pow_mul]
      exact g_le_of_pair (a + 1) (p - a) (2 ^ (k + 1 + k / p))
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)) h1 h2 hprod

private theorem prod_three_two_eq_pow {n p e b r₁ r₂ r₄ d₁ d₂ e₁ e₂ : ℕ}
    (hn : b + r₄ = p) (h3 : d₁ * r₁ + d₂ * r₂ = p)
    (h2 : e₁ * r₁ + e₂ * r₂ + r₄ = e * p) :
    n ^ b * (3 ^ d₁ * 2 ^ e₁) ^ r₁ * (3 ^ d₂ * 2 ^ e₂) ^ r₂ * (2 * n) ^ r₄ =
      (3 * n * 2 ^ e) ^ p := by
  calc
    n ^ b * (3 ^ d₁ * 2 ^ e₁) ^ r₁ * (3 ^ d₂ * 2 ^ e₂) ^ r₂ * (2 * n) ^ r₄
      = ((3 ^ d₁) ^ r₁ * (3 ^ d₂) ^ r₂) * (n ^ b * n ^ r₄) *
          ((2 ^ e₁) ^ r₁ * (2 ^ e₂) ^ r₂ * 2 ^ r₄) := by
        simp only [mul_pow]; ring
    _ = 3 ^ (d₁ * r₁ + d₂ * r₂) * n ^ (b + r₄) * 2 ^ (e₁ * r₁ + e₂ * r₂ + r₄) := by
        simp only [← pow_mul, ← pow_add]
    _ = (3 * n * 2 ^ e) ^ p := by
        rw [h3, hn, h2, mul_pow, mul_pow, ← pow_mul, mul_comm e p]

/-- For every prime $p \ge 5$ and every $n \in \mathbb{N}$ that is not a power of $2$,
$g_p(n) \le 2n$. -/
theorem g_prime_le_two_mul_of_not_pow_two {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hn : ¬ ∃ k : ℕ, n = 2 ^ k) : g p n ≤ 2 * n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [g_zero (by omega : 2 ≤ p)]
  have hn3 : 3 ≤ n := by
    by_contra hlt
    rcases (by omega : n = 1 ∨ n = 2) with rfl | rfl
    · exact hn ⟨0, rfl⟩
    · exact hn ⟨1, rfl⟩
  let l := Nat.log 2 n
  let k := l + 1
  have hpow_le : 2 ^ l ≤ n := Nat.pow_log_le_self 2 hn0
  have hpow_ne : 2 ^ l ≠ n := fun heq ↦ hn ⟨l, heq.symm⟩
  have hpow_lt : 2 ^ l < n := lt_of_le_of_ne hpow_le hpow_ne
  have hn_lt_2k : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have h2k_lt_2n : 2 ^ k < 2 * n := by
    change 2 ^ (l + 1) < 2 * n
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left hpow_lt (by decide : 0 < 2)
  by_cases hpk : p ∣ k
  · obtain ⟨q, hkq⟩ := hpk
    have hq_pos : 1 ≤ q := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp at hkq
      · omega
    have hk5 : 5 ≤ k := by rw [hkq]; nlinarith
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, k = m₀ + 5 := Nat.exists_eq_add_of_le' hk5
    have h2m₀_pos : 0 < 2 ^ m₀ := pow_pos (by decide : 0 < 2) m₀
    let a := p % 3
    let t := p / 3
    have hdiv3 : 3 * t + a = p := Nat.div_add_mod p 3
    have ha_ne0 : a ≠ 0 := by
      intro ha0
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero ha0
      have heq := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3p
      omega
    have ha_bounds : a = 1 ∨ a = 2 := by
      have := Nat.mod_lt p (by decide : 0 < 3)
      omega
    have ht_pos : 1 ≤ t := by omega
    let e := (t + a) * q - 1
    have he_pos : 1 ≤ (t + a) * q := by nlinarith
    have hp_le_tak : p ≤ (t + a) * k := by
      rw [hkq, ← hdiv3]; nlinarith
    have hexp_common : e * p = (t + a) * k - p := by
      dsimp [e]
      rw [hkq, Nat.sub_mul, one_mul, mul_assoc, mul_comm q p, ← mul_assoc]
    have hpow_2k : 2 ^ k = 32 * 2 ^ m₀ := by rw [hm₀, pow_add]; ring
    have h24 : 24 * 2 ^ m₀ = 3 ^ 1 * 2 ^ (m₀ + 3) := by rw [pow_add]; ring
    have h27 : 27 * 2 ^ m₀ = 3 ^ 3 * 2 ^ m₀ := by ring
    have h48 : 48 * 2 ^ m₀ = 3 ^ 1 * 2 ^ (m₀ + 4) := by rw [pow_add]; ring
    have h54 : 54 * 2 ^ m₀ = 3 ^ 3 * 2 ^ (m₀ + 1) := by rw [pow_add]; ring
    rcases lt_or_ge (24 * 2 ^ m₀) n with hgt24 | hle24
    · rcases lt_or_ge (27 * 2 ^ m₀) n with hgt27 | hle27
      · -- Case 1: n < 3 * 2^(k-1) < 27 * 2^(k-4) < 2 * n
        have hexp1 : (m₀ + 4) * a + (m₀ + 1) * t + t = e * p := by
          rw [hexp_common]; zify [hp_le_tak]; rw [hm₀, ← hdiv3]; push_cast; ring
        have hprod1 : n ^ (2 * t + a) * (48 * 2 ^ m₀) ^ a *
            (54 * 2 ^ m₀) ^ t * (2 * n) ^ t = (3 * n * 2 ^ e) ^ p := by
          rw [h48, h54]
          exact prod_three_two_eq_pow (by omega) (by omega) hexp1
        exact g_le_of_quad (2 * t + a) a t t (3 * n * 2 ^ e)
          (by linarith) (by linarith) (by linarith)
          ⟨by omega, by omega⟩ (by omega) (by omega) ⟨by omega, by omega⟩ hprod1
      · -- Case 2: n ≤ 27 * 2^(k-5) < 3 * 2^(k-1) < 2 * n
        have h23 : 27 * 2 ^ m₀ < 48 * 2 ^ m₀ := by linarith
        have h34 : 48 * 2 ^ m₀ < 2 * n := by linarith
        have hexp2 : m₀ * t + (m₀ + 4) * a + 2 * t = e * p := by
          rw [hexp_common]; zify [hp_le_tak]; rw [hm₀, ← hdiv3]; push_cast; ring
        have hprod2 : n ^ (t + a) * (27 * 2 ^ m₀) ^ t *
            (48 * 2 ^ m₀) ^ a * (2 * n) ^ (2 * t) = (3 * n * 2 ^ e) ^ p := by
          rw [h27, h48]
          exact prod_three_two_eq_pow (by omega) (by omega) hexp2
        rcases eq_or_lt_of_le hle27 with heq27 | hlt27
        · rw [heq27] at h34 hprod2 ⊢
          exact g_le_of_triple (2 * t + a) a (2 * t) (3 * (27 * 2 ^ m₀) * 2 ^ e) h23 h34
            ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega⟩
            (by rw [← pow_add, show t + a + t = 2 * t + a by ring] at hprod2; exact hprod2)
        · exact g_le_of_quad (t + a) t a (2 * t) (3 * n * 2 ^ e) hlt27 h23 h34
            ⟨by omega, by omega⟩ (by omega) (by omega) ⟨by omega, by omega⟩ hprod2
    · -- Case 4 (Case 3 is vacuous since n ≤ 24 * 2^m₀ < 27 * 2^m₀):
      have h23 : 24 * 2 ^ m₀ < 27 * 2 ^ m₀ := by linarith
      have h34 : 27 * 2 ^ m₀ < 2 * n := by linarith
      have hexp4 : (m₀ + 3) * a + m₀ * t + (2 * t + a) = e * p := by
        rw [hexp_common]; zify [hp_le_tak]; rw [hm₀, ← hdiv3]; push_cast; ring
      have hprod4 : n ^ t * (24 * 2 ^ m₀) ^ a *
          (27 * 2 ^ m₀) ^ t * (2 * n) ^ (2 * t + a) = (3 * n * 2 ^ e) ^ p := by
        rw [h24, h27]
        exact prod_three_two_eq_pow (by omega) (by omega) hexp4
      rcases eq_or_lt_of_le hle24 with heq24 | hlt24
      · rw [heq24] at h34 hprod4 ⊢
        exact g_le_of_triple (t + a) t (2 * t + a) (3 * (24 * 2 ^ m₀) * 2 ^ e) h23 h34
          ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega⟩
          (by rw [← pow_add] at hprod4; exact hprod4)
      · exact g_le_of_quad t a t (2 * t + a) (3 * n * 2 ^ e) hlt24 h23 h34
          ⟨by omega, by omega⟩ (by omega) (by omega) ⟨by omega, by omega⟩ hprod4
  · let a := k % p
    have ha_lt : a < p := Nat.mod_lt k (by omega)
    have ha_pos : 1 ≤ a := by
      rcases eq_or_ne a 0 with ha0 | hne
      · exact absurd (Nat.dvd_of_mod_eq_zero ha0) hpk
      · omega
    have hexp : k + (p - a) = (k / p + 1) * p := by
      have hdiv := Nat.div_add_mod k p
      change p * (k / p) + a = k at hdiv
      rw [add_mul, one_mul, mul_comm (k / p) p]
      omega
    have hprod : n ^ a * (2 ^ k) ^ 1 * (2 * n) ^ (p - a) =
        (n * 2 ^ (k / p + 1)) ^ p := by
      calc
        n ^ a * (2 ^ k) ^ 1 * (2 * n) ^ (p - a)
          = (n ^ a * n ^ (p - a)) * (2 ^ k * 2 ^ (p - a)) := by rw [mul_pow]; ring
        _ = n ^ (a + (p - a)) * 2 ^ (k + (p - a)) := by rw [← pow_add, ← pow_add]
        _ = (n * 2 ^ (k / p + 1)) ^ p := by
            rw [show a + (p - a) = p by omega, hexp, mul_pow, ← pow_mul,
              mul_comm (k / p + 1) p]
    exact g_le_of_triple a 1 (p - a) (n * 2 ^ (k / p + 1)) hn_lt_2k h2k_lt_2n
      ⟨ha_pos, by omega⟩ (by omega) ⟨by omega, by omega⟩ hprod

/-! ### Section 4: Uniform $2n$ upper bound, prime values, and `DoubleFixedConjecture` -/

/-- Complete characterization of $g_m(n) \le 2n$: for all $m \ge 2$ and $n \in \mathbb{N}$,
$g_m(n) \le 2n$ holds if and only if $(m, n) \notin \{(2, 2), (2, 3), (3, 4)\}$. -/
theorem g_le_two_mul_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    g m n ≤ 2 * n ↔ (m, n) ≠ (2, 2) ∧ (m, n) ≠ (2, 3) ∧ (m, n) ≠ (3, 4) := by
  constructor
  · intro hle
    refine ⟨?_, ?_, ?_⟩
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rw [g_two_two] at hle; omega
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rw [g_two_three] at hle; omega
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rw [g_three_four] at hle; omega
  · rintro ⟨hne22, hne23, hne34⟩
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with
      rfl | rfl | rfl | rfl | rfl | hn5
    · simp [g_zero hm]
    · rw [g_one hm]; decide
    · have hm2 : 2 < m := by
        rcases eq_or_lt_of_le hm with rfl | hgt
        · exact absurd rfl hne22
        · exact hgt
      rw [g_two_of_gt_two hm2]
    · have hm2 : 2 < m := by
        rcases eq_or_lt_of_le hm with rfl | hgt
        · exact absurd rfl hne23
        · exact hgt
      rw [g_three_of_gt_two hm2]
    · have hm3 : m ≠ 3 := fun h ↦ hne34 (by rw [h])
      rw [g_four_eq hm]
      split_ifs <;> omega
    · let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp2 : 2 ≤ p := hp.two_le
      have hdvd : p ∣ m := Nat.minFac_dvd m
      have hgm_le : g m n ≤ g p n := g_le_g_of_dvd hp2 hdvd n
      have hgp_le : g p n ≤ 2 * n := by
        rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with hp_eq2 | hp_eq3 | hp_eq4 | hp5
        · rw [hp_eq2]; exact g_two_le_two_mul (by omega)
        · rw [hp_eq3]; exact (g_three_le_two_mul_iff n).mpr (by omega)
        · exfalso; rw [hp_eq4] at hp; exact absurd hp (by decide : ¬ (4 : ℕ).Prime)
        · by_cases hpow : ∃ k : ℕ, n = 2 ^ k
          · obtain ⟨k, rfl⟩ := hpow
            simpa [pow_succ'] using g_prime_two_pow_le hp hp5 k
          · exact g_prime_le_two_mul_of_not_pow_two hp hp5 hpow
      exact le_trans hgm_le hgp_le

/-- For every $m \ge 2$ and every prime $p$, $g_m(p) = 2p$ holds if and only if
$(m, p) \notin \{(2, 2), (2, 3)\}$. -/
theorem g_prime_eq_two_mul_iff {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime) :
    g m p = 2 * p ↔ (m, p) ≠ (2, 2) ∧ (m, p) ≠ (2, 3) := by
  have hge : 2 * p ≤ g m p := two_mul_le_g_of_prime hm hp
  have hne34 : (m, p) ≠ (3, 4) := by
    intro h; rcases Prod.mk.inj h with ⟨_, rfl⟩; exact absurd hp (by decide : ¬ (4 : ℕ).Prime)
  constructor
  · intro heq
    have h := (g_le_two_mul_iff hm p).mp heq.le
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm ((g_le_two_mul_iff hm p).mpr ⟨h1, h2, hne34⟩) hge

/-- Conjectured complete characterization of all pairs $(m, n)$ with $m \ge 2$ satisfying
$g_m(n) = 2n$ (Adenwalla, `arXiv:2504.19196v2`). -/
def DoubleFixedConjecture : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ,
    g m n = 2 * n ↔
      (n.Prime ∧ (m, n) ≠ (2, 2) ∧ (m, n) ≠ (2, 3)) ∨
        n = 0 ∨
        (n = 4 ∧ 3 < m ∧ ¬ 2 ∣ m) ∨
        (m, n) = (2, 6) ∨ (m, n) = (3, 6) ∨ (m, n) = (6, 6)

/-- Definitional unfolding of `DoubleFixedConjecture`. -/
theorem doubleFixedConjecture_def :
    DoubleFixedConjecture =
      (∀ m : ℕ, 2 ≤ m → ∀ n : ℕ,
        g m n = 2 * n ↔
          (n.Prime ∧ (m, n) ≠ (2, 2) ∧ (m, n) ≠ (2, 3)) ∨
            n = 0 ∨
            (n = 4 ∧ 3 < m ∧ ¬ 2 ∣ m) ∨
            (m, n) = (2, 6) ∨ (m, n) = (3, 6) ∨ (m, n) = (6, 6)) := by
  rfl

/-- Logical characterization of `DoubleFixedConjecture`. -/
@[simp, grind =]
theorem doubleFixedConjecture_iff :
    DoubleFixedConjecture ↔
      ∀ m : ℕ, 2 ≤ m → ∀ n : ℕ,
        g m n = 2 * n ↔
          (n.Prime ∧ (m, n) ≠ (2, 2) ∧ (m, n) ≠ (2, 3)) ∨
            n = 0 ∨
            (n = 4 ∧ 3 < m ∧ ¬ 2 ∣ m) ∨
            (m, n) = (2, 6) ∨ (m, n) = (3, 6) ∨ (m, n) = (6, 6) := by
  rfl

/-- Unconditional sufficient conditions for $g_m(n) = 2n$ when $m \ge 2$, proving the reverse
implication of `DoubleFixedConjecture`. -/
theorem g_eq_two_mul_of_cases {m n : ℕ} (hm : 2 ≤ m)
    (h : (n.Prime ∧ (m, n) ≠ (2, 2) ∧ (m, n) ≠ (2, 3)) ∨
      n = 0 ∨
      (n = 4 ∧ 3 < m ∧ ¬ 2 ∣ m) ∨
      (m, n) = (2, 6) ∨ (m, n) = (3, 6) ∨ (m, n) = (6, 6)) :
    g m n = 2 * n := by
  rcases h with ⟨hp, h1, h2⟩ | rfl | ⟨rfl, hm3, hodd⟩ | h26 | h36 | h66
  · exact (g_prime_eq_two_mul_iff hm hp).mpr ⟨h1, h2⟩
  · simp [g_zero hm]
  · exact g_four_of_odd_gt_three hm3 hodd
  · rcases Prod.mk.inj h26 with ⟨rfl, rfl⟩; exact g_two_six
  · rcases Prod.mk.inj h36 with ⟨rfl, rfl⟩; exact g_three_six
  · rcases Prod.mk.inj h66 with ⟨rfl, rfl⟩; exact g_six_six

/-- Complete characterization of $g_{2m}(n) = 2n$ for all $m \ge 2$ and $n \in \mathbb{N}$:
$g_{2m}(n) = 2n$ holds if and only if $n$ is prime, $n = 0$, or $(2m, n) = (6, 6)$. -/
theorem g_two_mul_eq_two_mul_iff {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    g (2 * m) n = 2 * n ↔ n.Prime ∨ n = 0 ∨ (2 * m = 6 ∧ n = 6) := by
  constructor
  · intro hg
    by_contra hnot
    push Not at hnot
    obtain ⟨hnp, hn0, h6⟩ := hnot
    rcases eq_or_ne n 6 with rfl | hn6
    · have hm6 : 2 * m ≠ 6 := fun h ↦ h6 h rfl
      have hg9 : g (2 * m) 6 = 9 :=
        g_six_of_ne (by omega) (by omega) (by omega) hm6
      omega
    · have hle : g (2 * m) n ≤ g 2 n :=
        g_le_g_of_dvd (by decide : 2 ≤ 2) (dvd_mul_right 2 m) n
      have hlt : g 2 n < 2 * n := g_two_lt_two_mul hnp hn0 hn6
      omega
  · rintro (hp | rfl | ⟨hm6, rfl⟩)
    · refine g_eq_two_mul_of_cases (by omega : 2 ≤ 2 * m) (Or.inl ⟨hp, ?_, ?_⟩)
      · intro h; rcases Prod.mk.inj h with ⟨hm2, _⟩; omega
      · intro h; rcases Prod.mk.inj h with ⟨hm2, _⟩; omega
    · exact g_zero (by omega : 2 ≤ 2 * m)
    · rw [hm6]; exact g_six_six

/-- Counterexample to the literal printed `(p, n)` mixup for $g_{2m}$, witnessed at
$m = 2$, $p = 2$, and $n = 1$, where $g_4(2) = 4 = 2 \cdot 2$ holds while $n = 1$ satisfies none
of the right-hand disjuncts. -/
theorem not_forall_g_two_mul_prime_iff_printed :
    ¬ ∀ m ≥ 2, ∀ p : ℕ, p.Prime → ∀ n : ℕ,
      (g (2 * m) p = 2 * p ↔ n.Prime ∨ n = 0 ∨ (2 * m = 6 ∧ n = 6)) := by
  intro hall
  have hiff := hall 2 (by decide) 2 Nat.prime_two 1
  have hg42 : g (2 * 2) 2 = 2 * 2 := g_two_of_gt_two (by decide : 2 < 2 * 2)
  have hrhs := hiff.mp hg42
  norm_num at hrhs

end Papers.arxiv_2504_19196
