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

public import Papers.arxiv_2504_19196.Defs
import Mathlib.Tactic

/-!
# Appendix: Small-Argument Evaluations of Generalized Graham Functions

This module formalizes the prime-elimination tools, exact evaluations of the generalized Graham
function $g_m(n)$ for $n \in \{2, 3, 4, 5, 6, 7, 12, 18, 48\}$ across all exponents $m \ge 2$, and
explicit corresponding-sequence witnesses studied by Sarosh Adenwalla (`arXiv:2504.19196v2`),
proved under standard Lean axioms. Note that the base evaluations $g_m(0) = 0$ (`g_zero`) and
$g_m(1) = 1$ (`g_one`) are already provided in `Papers.arxiv_2504_19196.Defs`.

## Main declarations

- `Papers.arxiv_2504_19196.exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime`,
  `Papers.arxiv_2504_19196.not_mem_of_exactPrimePowDvd_of_lt_add_prime`, and
  `Papers.arxiv_2504_19196.not_mem_of_prime_mul_gt_getLast`: reusable prime-power elimination
  lemmas excluding integers $x \in [n, s]$ with $p^j \parallel x$, $\gcd(j, m) = 1$, $x < n + p$,
  and $s < x + p$ from any $m$-product sequence on $[n, s]$.
- `Papers.arxiv_2504_19196.g_two_eq`, `Papers.arxiv_2504_19196.g_three_eq`,
  `Papers.arxiv_2504_19196.g_four_eq`, `Papers.arxiv_2504_19196.g_five`,
  `Papers.arxiv_2504_19196.g_six_eq`, and `Papers.arxiv_2504_19196.g_seven`: complete closed
  formulas and case evaluations for $g_m(n)$ with $2 \le n \le 7$ and $m \ge 2$.
- `Papers.arxiv_2504_19196.g_twelve_eq`, `Papers.arxiv_2504_19196.g_eighteen_eq`, and
  `Papers.arxiv_2504_19196.g_fortyEight_eq`: complete closed formulas and case evaluations for
  $g_m(12)$, $g_m(18)$, and $g_m(48)$ for all $m \ge 2$.
- `Papers.arxiv_2504_19196.isCorrespondingSeq_five_eighteen`,
  `Papers.arxiv_2504_19196.isCorrespondingSeq_eleven_fortyEight`,
  `Papers.arxiv_2504_19196.isCorrespondingSeq_three_two`,
  `Papers.arxiv_2504_19196.isCorrespondingSeq_five_four`, and
  `Papers.arxiv_2504_19196.isCorrespondingSeq_three_twelve`: explicit two-value corresponding
  sequences realizing minimal length $2$.

## Source correspondence

- Section 7, Appendix, general prime-valuation method (lines 666–671): prime-elimination and
  modular multiplicity lemmas.
- Section 7, Appendix, Items 0–1 (lines 678–680): `g_zero` and `g_one` (in `Defs.lean`).
- Section 7, Appendix, Item 2 (lines 682–687): `g_two_two`, `g_two_of_gt_two`, `g_two_eq`.
- Section 7, Appendix, Item 3 (lines 688–691): `g_two_three`, `g_three_of_gt_two`, `g_three_eq`.
- Section 7, Appendix, Item 4 (lines 692–700): `g_four_of_even`, `g_three_four`,
  `g_four_of_odd_gt_three`, `g_four_eq`.
- Section 7, Appendix, Item 5 (line 702): `g_five`.
- Section 7, Appendix, Item 6 (lines 704–713): `g_two_six`, `g_three_six`, `g_six_six`,
  `g_six_of_ne`, `g_six_eq`.
- Section 7, Appendix, Item 7 (line 714): `g_seven`.
- Section 7, Appendix, Item 8 (lines 716–723): `g_eight_twelve`, `g_four_twelve`, `g_two_twelve`,
  `g_twelve_of_ne`, `g_twelve_eq`.
- Section 7, Appendix, Item 9 (lines 726–731): `g_eighteen_of_five_dvd`, `g_four_eighteen`,
  `g_two_eighteen`, `g_eighteen_of_not_five_dvd_of_ne`, `g_eighteen_eq`.
- Section 7, Appendix, Item 10 (lines 732–739): `g_fortyEight_of_eleven_dvd`,
  `g_fortyEight_of_even`, `g_three_fortyEight`, `g_nine_fortyEight`,
  `g_fortyEight_of_odd_of_not_eleven_dvd_of_ne`, `g_fortyEight_eq`.
- Section 6, Lemma 6.7 (`\label{lemma:18}`, lines 587–610): `isCorrespondingSeq_five_eighteen`,
  `isCorrespondingSeq_eleven_fortyEight`, `isCorrespondingSeq_three_two`,
  `isCorrespondingSeq_five_four`, `isCorrespondingSeq_three_twelve`.
-/

public section

namespace Papers.arxiv_2504_19196

/-! ### Reusable prime-elimination lemmas -/

/-- If $p$ is prime, $p^j \parallel x$ with $j \ge 1$ and $\gcd(j, m) = 1$, and $x < n + p$ belongs
to an $m$-product sequence $A$ ($m \ge 2$) starting at $n$, then $x$ is the smallest multiple of $p$
in $A$ and $A$ contains another multiple $y$ of $p$ satisfying $x + p \le y$. -/
theorem exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime {m p j n x : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hp : p.Prime) (hA : IsMProductSeq m A) (hhead : A.head? = some n)
    (hj : 1 ≤ j) (hjm : Nat.Coprime j m) (hx : ExactPrimePowDvd p j x)
    (hxn : x < n + p) (hmem : x ∈ A) :
    ∃ y ∈ A, p ∣ y ∧ x + p ≤ y := by
  obtain ⟨hk_cop, hk_eq⟩ := hx.coprime_div hp
  have hpx : p ∣ x := dvd_trans (dvd_pow_self p (by omega)) hx.dvd
  have hmin : ∀ y ∈ A, p ∣ y → x / p ^ j * p ^ j ≤ y := by
    intro y hy hpy
    rw [hk_eq]
    have hny : n ≤ y := hA.head_le_of_mem hhead hy
    by_contra hlt
    push Not at hlt
    obtain ⟨u, rfl⟩ := hpx
    obtain ⟨v, rfl⟩ := hpy
    have hvlt : v < u := (Nat.mul_lt_mul_left hp.pos).mp hlt
    have hvle : p * (v + 1) ≤ p * u := Nat.mul_le_mul_left p hvlt
    have hexp : p * v + p ≤ p * u := by linear_combination hvle
    omega
  have hmem' : x / p ^ j * p ^ j ∈ A := hk_eq.symm ▸ hmem
  obtain ⟨y, hy_mem, hpy, hge⟩ :=
    exists_gt_dvd_of_min_dvd hm hp hA hk_cop hj hjm hmem' hmin
  exact ⟨y, hy_mem, hpy, by rwa [hk_eq] at hge⟩

/-- Prime-power elimination bound: if $2 \le m$, $A$ is an $m$-product sequence starting at $n$ and
ending at $s$, $p$ is prime, $p^j \parallel x$ with $j \ge 1$ and $\gcd(j, m) = 1$, $x < n + p$, and
$s < x + p$, then $x \notin A$. -/
theorem not_mem_of_exactPrimePowDvd_of_lt_add_prime {m p j n s x : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hp : p.Prime) (hA : IsMProductSeq m A)
    (hhead : A.head? = some n) (hlast : A.getLast? = some s)
    (hj : 1 ≤ j) (hjm : Nat.Coprime j m) (hx : ExactPrimePowDvd p j x)
    (hxn : x < n + p) (hxs : s < x + p) :
    x ∉ A := by
  intro hmem
  obtain ⟨y, hy_mem, -, hge⟩ :=
    exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime hm hp hA hhead hj hjm hx hxn hmem
  have hys : y ≤ s := hA.le_getLast_of_mem hlast hy_mem
  omega

/-- Unit-valuation prime elimination bound: if $2 \le m$, $A$ is an $m$-product sequence starting at
$n$ and ending at $s$, $p$ is prime, $p \parallel x$, $x < n + p$, and $s < x + p$, then
$x \notin A$. -/
theorem not_mem_of_prime_mul_gt_getLast {m p n s x : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hp : p.Prime) (hA : IsMProductSeq m A)
    (hhead : A.head? = some n) (hlast : A.getLast? = some s)
    (hx : ExactPrimePowDvd p 1 x) (hxn : x < n + p) (hxs : s < x + p) :
    x ∉ A :=
  not_mem_of_exactPrimePowDvd_of_lt_add_prime hm hp hA hhead hlast le_rfl (Nat.coprime_one_left m)
    hx hxn hxs

/-! ### Internal arithmetic, sequence, and valuation helpers -/

private theorem not_mem_of_prime_one_bounds {m p n s x : ℕ} {A : List ℕ}
    (hm : 2 ≤ m) (hp : p.Prime) (hA : IsMProductSeq m A)
    (hhead : A.head? = some n) (hlast : A.getLast? = some s)
    (hdvd : p ∣ x ∧ ¬ p ^ 2 ∣ x) (hb : x < n + p ∧ s < x + p) :
    x ∉ A :=
  not_mem_of_prime_mul_gt_getLast hm hp hA hhead hlast
    (exactPrimePowDvd_iff.mpr ⟨by simpa using hdvd.1, hdvd.2⟩) hb.1 hb.2

private theorem not_exists_eq_pow {n m a : ℕ}
    (hlt : a ^ m < n) (hgt : n < (a + 1) ^ m) : ¬ ∃ k : ℕ, n = k ^ m := by
  rintro ⟨k, rfl⟩
  rcases le_or_gt k a with hle | hge
  · exact absurd (Nat.pow_le_pow_left hle m) (not_le_of_gt hlt)
  · exact absurd (Nat.pow_le_pow_left hge m) (not_le_of_gt hgt)

private theorem factorization_eq_of_exact {p k x : ℕ} (hp : p.Prime)
    (hdvd : p ^ k ∣ x ∧ ¬ p ^ (k + 1) ∣ x) : x.factorization p = k :=
  (exactPrimePowDvd_iff.mpr hdvd).factorization_eq hp

private theorem dvd_two_three_of_subset {m n : ℕ} {A U : List ℕ}
    (hcorr : IsCorrespondingSeq m n A) (hn : 0 < n) (hnd : U.Nodup) (hsub : ∀ x ∈ A, x ∈ U) :
    m ∣ (U.map fun x ↦ A.count x * x.factorization 2).sum ∧
      m ∣ (U.map fun x ↦ A.count x * x.factorization 3).sum :=
  ⟨dvd_sum_count_mul_factorization_of_subset hcorr.isMProductSeq (hcorr.pos_of_pos hn) hnd hsub
      Nat.prime_two,
    dvd_sum_count_mul_factorization_of_subset hcorr.isMProductSeq (hcorr.pos_of_pos hn) hnd hsub
      Nat.prime_three⟩

private theorem dvd_two_three_five_of_subset {m n : ℕ} {A U : List ℕ}
    (hcorr : IsCorrespondingSeq m n A) (hn : 0 < n) (hnd : U.Nodup) (hsub : ∀ x ∈ A, x ∈ U) :
    m ∣ (U.map fun x ↦ A.count x * x.factorization 2).sum ∧
      m ∣ (U.map fun x ↦ A.count x * x.factorization 3).sum ∧
      m ∣ (U.map fun x ↦ A.count x * x.factorization 5).sum :=
  ⟨(dvd_two_three_of_subset hcorr hn hnd hsub).1,
    (dvd_two_three_of_subset hcorr hn hnd hsub).2,
    dvd_sum_count_mul_factorization_of_subset hcorr.isMProductSeq (hcorr.pos_of_pos hn) hnd hsub
      (by norm_num : (5 : ℕ).Prime)⟩

private theorem isMProductSeq_of_concrete (m n r₁ s rₖ R : ℕ) (terms : List (ℕ × ℕ))
    (hpw : (terms.map Prod.fst).Pairwise (· < ·) := by decide)
    (hmult : ∀ p ∈ terms, p.2 ≤ m - 1 := by decide)
    (hhead : terms.head? = some (n, r₁) := by rfl)
    (hr₁ : 1 ≤ r₁ := by decide)
    (hlast : terms.getLast? = some (s, rₖ) := by rfl)
    (hrₖ : 1 ≤ rₖ := by decide)
    (hprod : (terms.map fun p ↦ p.1 ^ p.2).prod = R ^ m := by norm_num) :
    IsMProductSeq m (buildSeq terms) ∧
      (buildSeq terms).head? = some n ∧
      (buildSeq terms).getLast? = some s :=
  isMProductSeq_buildSeq_of_prod_eq_pow hpw hmult hhead hr₁ hlast hrₖ ⟨R, hprod⟩

private theorem g_le_of_concrete (m n r₁ s rₖ R : ℕ) (terms : List (ℕ × ℕ))
    (hpw : (terms.map Prod.fst).Pairwise (· < ·) := by decide)
    (hmult : ∀ p ∈ terms, p.2 ≤ m - 1 := by decide)
    (hhead : terms.head? = some (n, r₁) := by rfl)
    (hr₁ : 1 ≤ r₁ := by decide)
    (hlast : terms.getLast? = some (s, rₖ) := by rfl)
    (hrₖ : 1 ≤ rₖ := by decide)
    (hprod : (terms.map fun p ↦ p.1 ^ p.2).prod = R ^ m := by norm_num) :
    g m n ≤ s := by
  obtain ⟨hA, hh, hl⟩ :=
    isMProductSeq_of_concrete m n r₁ s rₖ R terms hpw hmult hhead hr₁ hlast hrₖ hprod
  exact g_le_of_isMProductSeq hA hh hl

private theorem isCorrespondingSeq_of_concrete (m n r₁ s rₖ R : ℕ)
    (terms : List (ℕ × ℕ)) (A : List ℕ) (hg : g m n = s)
    (hseq : buildSeq terms = A := by simp [List.replicate_succ])
    (hpw : (terms.map Prod.fst).Pairwise (· < ·) := by decide)
    (hmult : ∀ p ∈ terms, p.2 ≤ m - 1 := by decide)
    (hhead : terms.head? = some (n, r₁) := by rfl)
    (hr₁ : 1 ≤ r₁ := by decide)
    (hlast : terms.getLast? = some (s, rₖ) := by rfl)
    (hrₖ : 1 ≤ rₖ := by decide)
    (hprod : (terms.map fun p ↦ p.1 ^ p.2).prod = R ^ m := by norm_num) :
    IsCorrespondingSeq m n A := by
  obtain ⟨hA, hh, hl⟩ :=
    isMProductSeq_of_concrete m n r₁ s rₖ R terms hpw hmult hhead hr₁ hlast hrₖ hprod
  rw [hseq] at hA hh hl
  exact isCorrespondingSeq_iff.mpr ⟨hA, hh, hg ▸ hl⟩

private theorem mem_primes_of_dvd_prod_pow {q : ℕ} (hq : q.Prime) {P : List ℕ}
    (hP : ∀ r ∈ P, r.Prime) {k : ℕ} (hdvd : q ∣ (P.map (· ^ k)).prod) : q ∈ P := by
  induction P with
  | nil => simp only [List.map_nil, List.prod_nil] at hdvd; exact absurd hdvd hq.not_dvd_one
  | cons r rs ih =>
    simp only [List.map_cons, List.prod_cons, List.mem_cons] at hdvd ⊢
    have hr_prime : r.Prime := hP r (List.mem_cons_self ..)
    have hrs_prime : ∀ s ∈ rs, s.Prime := fun s hs ↦ hP s (List.mem_cons_of_mem r hs)
    rcases hq.dvd_mul.mp hdvd with hr_pow | hrs_prod
    · exact Or.inl ((Nat.Prime.dvd_iff_eq hr_prime hq.ne_one).mp (hq.dvd_of_dvd_pow hr_pow)).symm
    · exact Or.inr (ih hrs_prime hrs_prod)

private theorem not_dvd_of_forall_divisors_ne {k m : ℕ} (hk : 0 < k)
    (hne : ∀ d ∈ Nat.divisors k, m ≠ d) : ¬ m ∣ k :=
  fun hd ↦ hne m (Nat.mem_divisors.mpr ⟨hd, hk.ne'⟩) rfl

private theorem mod_bounds_of_not_dvd {k m : ℕ} (hm : 2 ≤ m) (hndvd : ¬ m ∣ k) :
    1 ≤ k % m ∧ k % m ≤ m - 1 := by
  have hlt : k % m < m := Nat.mod_lt k (by omega)
  have hne : k % m ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  omega

private theorem sub_mod_bounds_of_not_dvd {k m : ℕ} (hm : 2 ≤ m) (hndvd : ¬ m ∣ k) :
    1 ≤ m - k % m ∧ m - k % m ≤ m - 1 := by
  have hb := mod_bounds_of_not_dvd hm hndvd
  omega

private theorem int_emod_eq (a b : ℤ) : a % b = a - b * (a / b) :=
  Int.emod_def a b

private theorem natCast_sub_mod_eq {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ((m - k % m : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) + (m : ℤ) * ((k : ℤ) / (m : ℤ)) := by
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt k hm))]
  push_cast
  rw [int_emod_eq]
  ring

/-! ### Exact evaluations for $n = 2$ -/

/-- Exact value $g_2(2) = 6$, realized by $2 \cdot 3 \cdot 6 = 6^2$. -/
theorem g_two_two : g 2 2 = 6 := by
  apply le_antisymm
  · exact g_le_of_concrete 2 2 1 6 1 6 [(2, 1), (3, 1), (6, 1)]
  · by_contra hlt
    have hn : ¬ ∃ k : ℕ, 2 = k ^ 2 := not_exists_eq_pow (a := 1) (by norm_num) (by norm_num)
    obtain ⟨A, hcorr, hnotpow⟩ := exists_isCorrespondingSeq_not_pow (by decide : 2 ≤ 2) hn
    have hexact : ExactPrimePowDvd 2 1 2 := exactPrimePowDvd_iff.mpr (by norm_num)
    obtain ⟨y, hy_mem, h2y, hge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
      (by decide) Nat.prime_two hcorr.isMProductSeq hcorr.head? le_rfl (by decide) hexact
      (by omega) hcorr.head_mem
    have hy_le : y ≤ g 2 2 := (hcorr.bounds_of_mem hy_mem).2
    have hy4 : y = 4 := by omega
    exact hnotpow 4 (hy4 ▸ hy_mem) ⟨2, rfl⟩

/-- For every exponent $m > 2$, $g_m(2) = 4$. -/
theorem g_two_of_gt_two {m : ℕ} (hm : 2 < m) : g m 2 = 4 := by
  apply le_antisymm
  · let r₁ := 2 - m % 2
    let r₂ := (m - r₁) / 2
    have hr₁ : 1 ≤ r₁ ∧ r₁ ≤ m - 1 := by omega
    have hr₂ : 1 ≤ r₂ ∧ r₂ ≤ m - 1 := by omega
    have hsum : r₁ + 2 * r₂ = m := by omega
    have hprod : ((2 : ℕ) ^ r₁ * (4 ^ r₂ * 1)) = 2 ^ m := by
      calc
        2 ^ r₁ * (4 ^ r₂ * 1) = 2 ^ r₁ * (2 ^ 2) ^ r₂ := by norm_num
        _ = 2 ^ (r₁ + 2 * r₂) := by rw [← pow_mul, ← pow_add]
        _ = 2 ^ m := by rw [hsum]
    obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
      (terms := [(2, r₁), (4, r₂)]) (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)
      rfl hr₁.1 rfl hr₂.1 ⟨2, hprod⟩
    exact g_le_of_isMProductSeq hA hh hl
  · simpa using two_mul_le_g_of_prime (by omega : 2 ≤ m) Nat.prime_two

/-- Complete evaluation of $g_m(2)$ for all $m \ge 2$. -/
theorem g_two_eq {m : ℕ} (hm : 2 ≤ m) : g m 2 = if m = 2 then 6 else 4 := by
  split_ifs with h2
  · exact h2 ▸ g_two_two
  · exact g_two_of_gt_two (by omega)

/-! ### Exact evaluations for $n = 3$ -/

/-- Exact value $g_2(3) = 8$, realized by $3 \cdot 6 \cdot 8 = 12^2$. -/
theorem g_two_three : g 2 3 = 8 := by
  apply le_antisymm
  · exact g_le_of_concrete 2 3 1 8 1 12 [(3, 1), (6, 1), (8, 1)]
  · by_contra hlt
    have hn : ¬ ∃ k : ℕ, 3 = k ^ 2 := not_exists_eq_pow (a := 1) (by norm_num) (by norm_num)
    obtain ⟨A, hcorr, hnotpow⟩ := exists_isCorrespondingSeq_not_pow (by decide : 2 ≤ 2) hn
    have hexact3 : ExactPrimePowDvd 3 1 3 := exactPrimePowDvd_iff.mpr (by norm_num)
    obtain ⟨y, hy_mem, h3y, hy_ge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
      (by decide) Nat.prime_three hcorr.isMProductSeq hcorr.head? le_rfl (by decide) hexact3
      (by omega) hcorr.head_mem
    have hy_le : y ≤ g 2 3 := (hcorr.bounds_of_mem hy_mem).2
    have hy6 : y = 6 := by omega
    have h6_mem : 3 * 2 ^ 1 ∈ A := by simpa [hy6] using hy_mem
    have hmin2 : ∀ z ∈ A, 2 ∣ z → 3 * 2 ^ 1 ≤ z := by
      intro z hz h2z
      have hbz := hcorr.bounds_of_mem hz
      have hz_ne4 : z ≠ 4 := fun h4 ↦ hnotpow 4 (h4 ▸ hz) ⟨2, rfl⟩
      omega
    obtain ⟨w, hw_mem, -, hw_ge⟩ := exists_gt_dvd_of_min_dvd (by decide : 2 ≤ 2) Nat.prime_two
      hcorr.isMProductSeq (by decide) le_rfl (by decide) h6_mem hmin2
    have hw_le : w ≤ g 2 3 := (hcorr.bounds_of_mem hw_mem).2
    omega

/-- For every exponent $m > 2$, $g_m(3) = 6$, realized by $3^2 \cdot 4 \cdot 6^{m-2} = 6^m$. -/
theorem g_three_of_gt_two {m : ℕ} (hm : 2 < m) : g m 3 = 6 := by
  apply le_antisymm
  · have hprod : (3 : ℕ) ^ 2 * (4 ^ 1 * (6 ^ (m - 2) * 1)) = 6 ^ m := by
      calc
        (3 : ℕ) ^ 2 * (4 ^ 1 * (6 ^ (m - 2) * 1)) = 6 ^ 2 * 6 ^ (m - 2) := by ring
        _ = 6 ^ (2 + (m - 2)) := (pow_add 6 2 (m - 2)).symm
        _ = 6 ^ m := by congr 1; omega
    obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
      (terms := [(3, 2), (4, 1), (6, m - 2)]) (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> omega)
      rfl (by decide) rfl (by omega) ⟨6, hprod⟩
    exact g_le_of_isMProductSeq hA hh hl
  · simpa using two_mul_le_g_of_prime (by omega : 2 ≤ m) Nat.prime_three

/-- Complete evaluation of $g_m(3)$ for all $m \ge 2$. -/
theorem g_three_eq {m : ℕ} (hm : 2 ≤ m) : g m 3 = if m = 2 then 8 else 6 := by
  split_ifs with h2
  · exact h2 ▸ g_two_three
  · exact g_three_of_gt_two (by omega)

/-! ### Exact evaluations for $n = 4$ -/

/-- For every even exponent $m \ge 2$, $g_m(4) = 4$. -/
theorem g_four_of_even {m : ℕ} (hm : 2 ≤ m) (h2 : 2 ∣ m) : g m 4 = 4 :=
  (g_eq_self_iff hm 4).mpr ⟨2, 2, rfl, by rw [Nat.gcd_eq_left h2]; decide⟩

private theorem eight_le_g_four_of_odd {m : ℕ} (hm : 2 ≤ m) (hodd : ¬ 2 ∣ m) : 8 ≤ g m 4 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm 4
  have hcop : Nat.Coprime 2 m := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hodd
  have hexact4 : ExactPrimePowDvd 2 2 4 := exactPrimePowDvd_iff.mpr (by norm_num)
  obtain ⟨y, hy_mem, h2y, hy_ge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
    hm Nat.prime_two hcorr.isMProductSeq hcorr.head? (by decide) hcop hexact4 (by omega)
    hcorr.head_mem
  have hy_le : y ≤ g m 4 := (hcorr.bounds_of_mem hy_mem).2
  have hy6 : y = 6 := by omega
  have h6_not_mem : 6 ∉ A := not_mem_of_prime_one_bounds hm Nat.prime_three hcorr.isMProductSeq
    hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  exact h6_not_mem (hy6 ▸ hy_mem)

/-- Exact value $g_3(4) = 9$, realized by $4 \cdot 6 \cdot 9 = 6^3$. -/
theorem g_three_four : g 3 4 = 9 := by
  apply le_antisymm
  · exact g_le_of_concrete 3 4 1 9 1 6 [(4, 1), (6, 1), (9, 1)]
  · have hge8 : 8 ≤ g 3 4 := eight_le_g_four_of_odd (by decide) (by decide)
    by_contra hlt
    have hg8 : g 3 4 = 8 := by omega
    have hn : ¬ ∃ k : ℕ, 4 = k ^ 3 := not_exists_eq_pow (a := 1) (by norm_num) (by norm_num)
    obtain ⟨A, hcorr, hnotpow⟩ := exists_isCorrespondingSeq_not_pow (by decide : 2 ≤ 3) hn
    exact hnotpow 8 (hg8 ▸ hcorr.getLast_mem) ⟨2, rfl⟩

/-- For every odd exponent $m > 3$, $g_m(4) = 8$, realized by $4^{(m-3)/2} \cdot 8 = 2^m$. -/
theorem g_four_of_odd_gt_three {m : ℕ} (hm : 3 < m) (hodd : ¬ 2 ∣ m) : g m 4 = 8 := by
  apply le_antisymm
  · let r := (m - 3) / 2
    have hr : 1 ≤ r ∧ r ≤ m - 1 := by omega
    have hsum : 2 * r + 3 = m := by omega
    have hprod : (4 : ℕ) ^ r * (8 ^ 1 * 1) = 2 ^ m := by
      calc
        (4 : ℕ) ^ r * (8 ^ 1 * 1) = (2 ^ 2) ^ r * 2 ^ 3 := by norm_num
        _ = 2 ^ (2 * r + 3) := by rw [← pow_mul, ← pow_add]
        _ = 2 ^ m := by rw [hsum]
    obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
      (terms := [(4, r), (8, 1)]) (by simp)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)
      rfl hr.1 rfl (by decide) ⟨2, hprod⟩
    exact g_le_of_isMProductSeq hA hh hl
  · exact eight_le_g_four_of_odd (by omega) hodd

/-- Complete evaluation of $g_m(4)$ for all $m \ge 2$. -/
theorem g_four_eq {m : ℕ} (hm : 2 ≤ m) :
    g m 4 = if 2 ∣ m then 4 else if m = 3 then 9 else 8 := by
  split_ifs with h2 h3
  · exact g_four_of_even hm h2
  · exact h3 ▸ g_three_four
  · exact g_four_of_odd_gt_three (by omega) h2

/-! ### Exact evaluations for $n = 5$ -/

/-- For every exponent $m \ge 2$, $g_m(5) = 10$. -/
theorem g_five {m : ℕ} (hm : 2 ≤ m) : g m 5 = 10 := by
  apply le_antisymm
  · by_cases h2 : 2 ∣ m
    · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 2) h2 5)
        (g_le_of_concrete 2 5 1 10 1 20 [(5, 1), (8, 1), (10, 1)])
    · let r := (m - 1) / 2
      have hr : 1 ≤ r ∧ r ≤ m - 1 := by omega
      have hsum : 2 * r = m - 1 := by omega
      have hprod : (5 : ℕ) ^ 1 * (6 ^ 1 * (9 ^ r * (10 ^ (m - 1) * 1))) = 30 ^ m := by
        calc
          (5 : ℕ) ^ 1 * (6 ^ 1 * (9 ^ r * (10 ^ (m - 1) * 1))) =
              30 * ((3 ^ 2) ^ r * 10 ^ (m - 1)) := by ring
          _ = 30 * (3 ^ (m - 1) * 10 ^ (m - 1)) := by rw [← pow_mul, hsum]
          _ = 30 ^ 1 * 30 ^ (m - 1) := by rw [← mul_pow]; norm_num
          _ = 30 ^ m := by rw [← pow_add]; congr 1; omega
      obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
        (terms := [(5, 1), (6, 1), (9, r), (10, m - 1)]) (by simp)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> omega)
        rfl (by decide) rfl (by omega) ⟨30, hprod⟩
      exact g_le_of_isMProductSeq hA hh hl
  · simpa using two_mul_le_g_of_prime hm (by norm_num : (5 : ℕ).Prime)

/-! ### Exact evaluations for $n = 6$ -/

private theorem nine_le_g_six {m : ℕ} (hm : 2 ≤ m) : 9 ≤ g m 6 := by
  have hexact : ExactPrimePowDvd 3 1 6 := exactPrimePowDvd_iff.mpr (by norm_num)
  simpa using add_prime_le_g hm Nat.prime_three le_rfl (Nat.coprime_one_left m) hexact

/-- Exact value $g_2(6) = 12$, realized by $6 \cdot 8 \cdot 12 = 24^2$. -/
theorem g_two_six : g 2 6 = 12 := by
  apply le_antisymm
  · exact g_le_of_concrete 2 6 1 12 1 24 [(6, 1), (8, 1), (12, 1)]
  · by_contra hlt
    have hn : ¬ ∃ k : ℕ, 6 = k ^ 2 := not_exists_eq_pow (a := 2) (by norm_num) (by norm_num)
    obtain ⟨A, hcorr, hnotpow⟩ := exists_isCorrespondingSeq_not_pow (by decide : 2 ≤ 2) hn
    have hexact3 : ExactPrimePowDvd 3 1 6 := exactPrimePowDvd_iff.mpr (by norm_num)
    obtain ⟨y, hy_mem, h3y, hy_ge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
      (by decide) Nat.prime_three hcorr.isMProductSeq hcorr.head? le_rfl (by decide) hexact3
      (by omega) hcorr.head_mem
    have hy_le : y ≤ g 2 6 := (hcorr.bounds_of_mem hy_mem).2
    have hy9 : y = 9 := by omega
    exact hnotpow 9 (hy9 ▸ hy_mem) ⟨3, rfl⟩

/-- Exact value $g_3(6) = 12$, realized by $6^2 \cdot 9 \cdot 12^2 = 36^3$. -/
theorem g_three_six : g 3 6 = 12 := by
  apply le_antisymm
  · exact g_le_of_concrete 3 6 2 12 2 36 [(6, 2), (9, 1), (12, 2)]
  · by_contra hlt
    have hn : ¬ ∃ k : ℕ, 6 = k ^ 3 := not_exists_eq_pow (a := 1) (by norm_num) (by norm_num)
    obtain ⟨A, hcorr, hnotpow⟩ := exists_isCorrespondingSeq_not_pow (by decide : 2 ≤ 3) hn
    have h10 : 10 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (5 : ℕ).Prime)
      hcorr.isMProductSeq hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have h8 : 8 ∉ A := fun hmem ↦ hnotpow 8 hmem ⟨2, rfl⟩
    have hexact2 : ExactPrimePowDvd 2 1 6 := exactPrimePowDvd_iff.mpr (by norm_num)
    obtain ⟨y, hy_mem, h2y, hy_ge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
      (by decide) Nat.prime_two hcorr.isMProductSeq hcorr.head? le_rfl (by decide) hexact2
      (by omega) hcorr.head_mem
    have hy_le : y ≤ g 3 6 := (hcorr.bounds_of_mem hy_mem).2
    rcases (by omega : y = 8 ∨ y = 10) with rfl | rfl
    · exact h8 hy_mem
    · exact h10 hy_mem

/-- Exact value $g_6(6) = 12$, realized by $6^2 \cdot 9 \cdot 12^2 = 6^6$. -/
theorem g_six_six : g 6 6 = 12 := by
  apply le_antisymm
  · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ 6) 6) g_three_six.le
  · by_contra hlt
    obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by decide : 2 ≤ 6) 6
    have hA := hcorr.isMProductSeq
    have h7 : 7 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (7 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have h10 : 10 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (5 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have h11 : 11 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (11 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have hsub : ∀ x ∈ A, x ∈ ([6, 8, 9] : List ℕ) := by
      intro x hx
      have hbx := hcorr.bounds_of_mem hx
      have hx7 : x ≠ 7 := fun h ↦ h7 (h ▸ hx)
      have hx10 : x ≠ 10 := fun h ↦ h10 (h ▸ hx)
      have hx11 : x ≠ 11 := fun h ↦ h11 (h ▸ hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨hd2, hd3⟩ := dvd_two_three_of_subset hcorr (by decide) (by decide) hsub
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 6 ∧ ¬ 2 ^ 2 ∣ 6),
      factorization_eq_of_exact (k := 3) Nat.prime_two (by norm_num : 2 ^ 3 ∣ 8 ∧ ¬ 2 ^ 4 ∣ 8),
      factorization_eq_of_exact (k := 0) Nat.prime_two (by norm_num : 2 ^ 0 ∣ 9 ∧ ¬ 2 ^ 1 ∣ 9),
      factorization_eq_of_exact (k := 1) Nat.prime_three (by norm_num : 3 ^ 1 ∣ 6 ∧ ¬ 3 ^ 2 ∣ 6),
      factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 8 ∧ ¬ 3 ^ 1 ∣ 8),
      factorization_eq_of_exact (k := 2) Nat.prime_three (by norm_num : 3 ^ 2 ∣ 9 ∧ ¬ 3 ^ 3 ∣ 9)]
      at hd2 hd3
    have hc6 := hA.count_bounds_of_head? hcorr.head?
    omega

/-- For every exponent $m \ge 2$ with $m \notin \{2, 3, 6\}$, $g_m(6) = 9$. -/
theorem g_six_of_ne {m : ℕ} (hm : 2 ≤ m) (hm2 : m ≠ 2) (hm3 : m ≠ 3) (hm6 : m ≠ 6) :
    g m 6 = 9 := by
  apply le_antisymm
  · have hm4 : 4 ≤ m := by omega
    have hr6 : 1 ≤ 6 % m ∧ 6 % m ≤ m - 1 := mod_bounds_of_not_dvd hm
      (not_dvd_of_forall_divisors_ne (by decide)
        (by intro d hd; fin_cases hd <;> omega))
    let terms : List (ℕ × ℕ) := [(6, 6 % m), (8, m - 2), (9, m - 3)]
    have hdvd : ∀ q : ℕ, q.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum := by
      apply forall_prime_dvd_sum_of_dvd_mem (P := [2, 3])
      · intro p hp q hq hqdvd
        have hpdvd : p.1 ∣ ([2, 3].map (· ^ 3)).prod := by
          simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> norm_num
        exact mem_primes_of_dvd_prod_pow hq (by decide) (dvd_trans hqdvd hpdvd)
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            factorization_eq_of_exact (k := 1) Nat.prime_two
              (by norm_num : 2 ^ 1 ∣ 6 ∧ ¬ 2 ^ 2 ∣ 6),
            factorization_eq_of_exact (k := 3) Nat.prime_two
              (by norm_num : 2 ^ 3 ∣ 8 ∧ ¬ 2 ^ 4 ∣ 8),
            factorization_eq_of_exact (k := 0) Nat.prime_two
              (by norm_num : 2 ^ 0 ∣ 9 ∧ ¬ 2 ^ 1 ∣ 9)]
          apply Int.ofNat_dvd.mp
          push_cast [Nat.cast_sub (by omega : 2 ≤ m), int_emod_eq]
          exact ⟨3 - (6 : ℤ) / (m : ℤ), by ring⟩
        · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            factorization_eq_of_exact (k := 1) Nat.prime_three
              (by norm_num : 3 ^ 1 ∣ 6 ∧ ¬ 3 ^ 2 ∣ 6),
            factorization_eq_of_exact (k := 0) Nat.prime_three
              (by norm_num : 3 ^ 0 ∣ 8 ∧ ¬ 3 ^ 1 ∣ 8),
            factorization_eq_of_exact (k := 2) Nat.prime_three
              (by norm_num : 3 ^ 2 ∣ 9 ∧ ¬ 3 ^ 3 ∣ 9)]
          apply Int.ofNat_dvd.mp
          push_cast [Nat.cast_sub (by omega : 3 ≤ m), int_emod_eq]
          exact ⟨2 - (6 : ℤ) / (m : ℤ), by ring⟩
    obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_dvd hm (by simp [terms])
      (by intro p hp; simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl <;> omega)
      rfl hr6.1 rfl (by omega) hdvd
    exact g_le_of_isMProductSeq hA hh hl
  · exact nine_le_g_six hm

/-- Complete evaluation of $g_m(6)$ for all $m \ge 2$. -/
theorem g_six_eq {m : ℕ} (hm : 2 ≤ m) :
    g m 6 = if m = 2 ∨ m = 3 ∨ m = 6 then 12 else 9 := by
  split_ifs with h
  · rcases h with rfl | rfl | rfl
    · exact g_two_six
    · exact g_three_six
    · exact g_six_six
  · push Not at h
    exact g_six_of_ne hm h.1 h.2.1 h.2.2

/-! ### Exact evaluations for $n = 7$ -/

/-- For every exponent $m \ge 2$, $g_m(7) = 14$. -/
theorem g_seven {m : ℕ} (hm : 2 ≤ m) : g m 7 = 14 := by
  apply le_antisymm
  · rcases (by omega : m = 2 ∨ m = 3 ∨ 4 ≤ m) with rfl | rfl | hm4
    · exact g_le_of_concrete 2 7 1 14 1 28 [(7, 1), (8, 1), (14, 1)]
    · exact g_le_of_concrete 3 7 2 14 1 42 [(7, 2), (9, 1), (12, 1), (14, 1)]
    · have hprod : (7 : ℕ) ^ 3 * (8 ^ 1 * (14 ^ (m - 3) * 1)) = 14 ^ m := by
        calc
          (7 : ℕ) ^ 3 * (8 ^ 1 * (14 ^ (m - 3) * 1)) = 14 ^ 3 * 14 ^ (m - 3) := by ring
          _ = 14 ^ (3 + (m - 3)) := (pow_add 14 3 (m - 3)).symm
          _ = 14 ^ m := by congr 1; omega
      obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
        (terms := [(7, 3), (8, 1), (14, m - 3)]) (by simp)
        (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> omega)
        rfl (by omega) rfl (by omega) ⟨14, hprod⟩
      exact g_le_of_isMProductSeq hA hh hl
  · simpa using two_mul_le_g_of_prime hm (by norm_num : (7 : ℕ).Prime)

/-! ### Exact evaluations for $n = 12$ -/

private theorem eighteen_le_g_twelve {m : ℕ} (hm : 2 ≤ m) : 18 ≤ g m 12 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm 12
  have h15 : 15 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (5 : ℕ).Prime)
    hcorr.isMProductSeq hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have hexact3 : ExactPrimePowDvd 3 1 12 := exactPrimePowDvd_iff.mpr (by norm_num)
  obtain ⟨y, hy_mem, h3y, hy_ge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
    hm Nat.prime_three hcorr.isMProductSeq hcorr.head? le_rfl (Nat.coprime_one_left m) hexact3
    (by omega) hcorr.head_mem
  have hy_le : y ≤ g m 12 := (hcorr.bounds_of_mem hy_mem).2
  have hy15 : y = 15 := by omega
  exact h15 (hy15 ▸ hy_mem)

/-- Exact value $g_8(12) = 20$, realized by $12 \cdot 15^7 \cdot 16 \cdot 20 = 30^8$. -/
theorem g_eight_twelve : g 8 12 = 20 := by
  apply le_antisymm
  · exact g_le_of_concrete 8 12 1 20 1 30 [(12, 1), (15, 7), (16, 1), (20, 1)]
  · by_contra hlt
    obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by decide : 2 ≤ 8) 12
    have hA := hcorr.isMProductSeq
    have h13 : 13 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (13 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have h14 : 14 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (7 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have h15 : 15 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (5 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have h17 : 17 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (17 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have h19 : 19 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (19 : ℕ).Prime)
      hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
    have hsub : ∀ x ∈ A, x ∈ ([12, 16, 18] : List ℕ) := by
      intro x hx
      have hbx := hcorr.bounds_of_mem hx
      have hx13 : x ≠ 13 := fun h ↦ h13 (h ▸ hx)
      have hx14 : x ≠ 14 := fun h ↦ h14 (h ▸ hx)
      have hx15 : x ≠ 15 := fun h ↦ h15 (h ▸ hx)
      have hx17 : x ≠ 17 := fun h ↦ h17 (h ▸ hx)
      have hx19 : x ≠ 19 := fun h ↦ h19 (h ▸ hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    obtain ⟨hd2, hd3⟩ := dvd_two_three_of_subset hcorr (by decide) (by decide) hsub
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      factorization_eq_of_exact (k := 2) Nat.prime_two (by norm_num : 2 ^ 2 ∣ 12 ∧ ¬ 2 ^ 3 ∣ 12),
      factorization_eq_of_exact (k := 4) Nat.prime_two (by norm_num : 2 ^ 4 ∣ 16 ∧ ¬ 2 ^ 5 ∣ 16),
      factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 18 ∧ ¬ 2 ^ 2 ∣ 18),
      factorization_eq_of_exact (k := 1) Nat.prime_three (by norm_num : 3 ^ 1 ∣ 12 ∧ ¬ 3 ^ 2 ∣ 12),
      factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 16 ∧ ¬ 3 ^ 1 ∣ 16),
      factorization_eq_of_exact (k := 2) Nat.prime_three (by norm_num : 3 ^ 2 ∣ 18 ∧ ¬ 3 ^ 3 ∣ 18)]
      at hd2 hd3
    have hc12 := hA.count_bounds_of_head? hcorr.head?
    omega

/-- Exact value $g_2(12) = 20$, realized by $12 \cdot 15 \cdot 20 = 60^2$. -/
theorem g_two_twelve : g 2 12 = 20 := by
  apply le_antisymm
  · exact g_le_of_concrete 2 12 1 20 1 60 [(12, 1), (15, 1), (20, 1)]
  · exact g_eight_twelve ▸ g_le_g_of_dvd (by decide : 2 ≤ 2) (by decide : 2 ∣ 8) 12

/-- Exact value $g_4(12) = 20$. -/
theorem g_four_twelve : g 4 12 = 20 := by
  apply le_antisymm
  · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 2) (by decide : 2 ∣ 4) 12) g_two_twelve.le
  · exact g_eight_twelve ▸ g_le_g_of_dvd (by decide : 2 ≤ 4) (by decide : 4 ∣ 8) 12

/-- For every exponent $m \ge 2$ with $m \notin \{2, 4, 8\}$, $g_m(12) = 18$. -/
theorem g_twelve_of_ne {m : ℕ} (hm : 2 ≤ m) (hm2 : m ≠ 2) (hm4 : m ≠ 4) (hm8 : m ≠ 8) :
    g m 12 = 18 := by
  apply le_antisymm
  · rcases eq_or_ne m 3 with rfl | hm3
    · exact g_le_of_concrete 3 12 1 18 1 6 [(12, 1), (18, 1)]
    · have hm5 : 5 ≤ m := by omega
      have hr8 : 1 ≤ 8 % m ∧ 8 % m ≤ m - 1 := mod_bounds_of_not_dvd hm
        (not_dvd_of_forall_divisors_ne (by decide)
          (by intro d hd; fin_cases hd <;> omega))
      let terms : List (ℕ × ℕ) := [(12, 8 % m), (16, m - 3), (18, m - 4)]
      have hdvd : ∀ q : ℕ, q.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum := by
        apply forall_prime_dvd_sum_of_dvd_mem (P := [2, 3])
        · intro p hp q hq hqdvd
          have hpdvd : p.1 ∣ ([2, 3].map (· ^ 4)).prod := by
            simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> norm_num
          exact mem_primes_of_dvd_prod_pow hq (by decide) (dvd_trans hqdvd hpdvd)
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              factorization_eq_of_exact (k := 2) Nat.prime_two
                (by norm_num : 2 ^ 2 ∣ 12 ∧ ¬ 2 ^ 3 ∣ 12),
              factorization_eq_of_exact (k := 4) Nat.prime_two
                (by norm_num : 2 ^ 4 ∣ 16 ∧ ¬ 2 ^ 5 ∣ 16),
              factorization_eq_of_exact (k := 1) Nat.prime_two
                (by norm_num : 2 ^ 1 ∣ 18 ∧ ¬ 2 ^ 2 ∣ 18)]
            apply Int.ofNat_dvd.mp
            push_cast [Nat.cast_sub (by omega : 3 ≤ m), Nat.cast_sub (by omega : 4 ≤ m),
              int_emod_eq]
            exact ⟨5 - 2 * ((8 : ℤ) / (m : ℤ)), by ring⟩
          · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              factorization_eq_of_exact (k := 1) Nat.prime_three
                (by norm_num : 3 ^ 1 ∣ 12 ∧ ¬ 3 ^ 2 ∣ 12),
              factorization_eq_of_exact (k := 0) Nat.prime_three
                (by norm_num : 3 ^ 0 ∣ 16 ∧ ¬ 3 ^ 1 ∣ 16),
              factorization_eq_of_exact (k := 2) Nat.prime_three
                (by norm_num : 3 ^ 2 ∣ 18 ∧ ¬ 3 ^ 3 ∣ 18)]
            apply Int.ofNat_dvd.mp
            push_cast [Nat.cast_sub (by omega : 4 ≤ m), int_emod_eq]
            exact ⟨2 - (8 : ℤ) / (m : ℤ), by ring⟩
      obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_dvd hm (by simp [terms])
        (by intro p hp; simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> omega)
        rfl hr8.1 rfl (by omega) hdvd
      exact g_le_of_isMProductSeq hA hh hl
  · exact eighteen_le_g_twelve hm

/-- Complete evaluation of $g_m(12)$ for all $m \ge 2$. -/
theorem g_twelve_eq {m : ℕ} (hm : 2 ≤ m) :
    g m 12 = if m = 2 ∨ m = 4 ∨ m = 8 then 20 else 18 := by
  split_ifs with h
  · rcases h with rfl | rfl | rfl
    · exact g_two_twelve
    · exact g_four_twelve
    · exact g_eight_twelve
  · push Not at h
    exact g_twelve_of_ne hm h.1 h.2.1 h.2.2

/-! ### Exact evaluations for $n = 18$ -/

private theorem twentyFour_le_g_eighteen {m : ℕ} (hm : 2 ≤ m) : 24 ≤ g m 18 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm 18
  have h20 : 20 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (5 : ℕ).Prime)
    hcorr.isMProductSeq hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h22 : 22 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (11 : ℕ).Prime)
    hcorr.isMProductSeq hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have hexact2 : ExactPrimePowDvd 2 1 18 := exactPrimePowDvd_iff.mpr (by norm_num)
  obtain ⟨y, hy_mem, h2y, hy_ge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
    hm Nat.prime_two hcorr.isMProductSeq hcorr.head? le_rfl (Nat.coprime_one_left m) hexact2
    (by omega) hcorr.head_mem
  have hy_le : y ≤ g m 18 := (hcorr.bounds_of_mem hy_mem).2
  rcases (by omega : y = 20 ∨ y = 22) with rfl | rfl
  · exact h20 hy_mem
  · exact h22 hy_mem

/-- For every exponent $m \ge 2$ divisible by $5$, $g_m(18) = 24$. -/
theorem g_eighteen_of_five_dvd {m : ℕ} (hm : 2 ≤ m) (h5 : 5 ∣ m) : g m 18 = 24 := by
  apply le_antisymm
  · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 5) h5 18)
      (g_le_of_concrete 5 18 2 24 1 6 [(18, 2), (24, 1)])
  · exact twentyFour_le_g_eighteen hm

private theorem twentyFive_le_g_eighteen_of_not_five_dvd {m : ℕ} (hm : 2 ≤ m) (h5 : ¬ 5 ∣ m) :
    25 ≤ g m 18 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm 18
  have hA := hcorr.isMProductSeq
  have h19 : 19 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (19 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h20 : 20 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (5 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h21 : 21 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (7 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h22 : 22 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (11 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h23 : 23 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (23 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have hsub : ∀ x ∈ A, x ∈ ([18, 24] : List ℕ) := by
    intro x hx
    have hbx := hcorr.bounds_of_mem hx
    have hx19 : x ≠ 19 := fun h ↦ h19 (h ▸ hx)
    have hx20 : x ≠ 20 := fun h ↦ h20 (h ▸ hx)
    have hx21 : x ≠ 21 := fun h ↦ h21 (h ▸ hx)
    have hx22 : x ≠ 22 := fun h ↦ h22 (h ▸ hx)
    have hx23 : x ≠ 23 := fun h ↦ h23 (h ▸ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨hd2, hd3⟩ := dvd_two_three_of_subset hcorr (by decide) (by decide) hsub
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 18 ∧ ¬ 2 ^ 2 ∣ 18),
    factorization_eq_of_exact (k := 3) Nat.prime_two (by norm_num : 2 ^ 3 ∣ 24 ∧ ¬ 2 ^ 4 ∣ 24),
    factorization_eq_of_exact (k := 2) Nat.prime_three (by norm_num : 3 ^ 2 ∣ 18 ∧ ¬ 3 ^ 3 ∣ 18),
    factorization_eq_of_exact (k := 1) Nat.prime_three (by norm_num : 3 ^ 1 ∣ 24 ∧ ¬ 3 ^ 2 ∣ 24)]
    at hd2 hd3
  have hd_two_v2 : m ∣ (A.count 18 * 2 + A.count 24 * 1 + 0) + 5 * A.count 24 := by
    have hmul : m ∣ 2 * (A.count 18 * 1 + (A.count 24 * 3 + 0)) := dvd_mul_of_dvd_right hd2 2
    convert hmul using 1; ring
  have hd_5r2 : m ∣ 5 * A.count 24 := (Nat.dvd_add_iff_right (by simpa [add_assoc] using hd3)).mpr
    hd_two_v2
  have hcop5 : Nat.Coprime 5 m :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : (5 : ℕ).Prime)).mpr h5
  have hd_r2 : m ∣ A.count 24 := hcop5.symm.dvd_of_dvd_mul_left hd_5r2
  have hr2_lt : A.count 24 < m := hA.count_lt 24
  have hr2_zero : A.count 24 = 0 := Nat.eq_zero_of_dvd_of_lt hd_r2 hr2_lt
  rw [hr2_zero] at hd2
  have hd_r1 : m ∣ A.count 18 := by simpa using hd2
  have hc18 := hA.count_bounds_of_head? hcorr.head?
  have := Nat.le_of_dvd (by omega) hd_r1
  omega

private theorem twentySeven_le_g_four_eighteen : 27 ≤ g 4 18 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by decide : 2 ≤ 4) 18
  have hA := hcorr.isMProductSeq
  have h19 : 19 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (19 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h21 : 21 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (7 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h22 : 22 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (11 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h23 : 23 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (23 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h26 : 26 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (13 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have hsub : ∀ x ∈ A, x ∈ ([18, 20, 24, 25] : List ℕ) := by
    intro x hx
    have hbx := hcorr.bounds_of_mem hx
    have hx19 : x ≠ 19 := fun h ↦ h19 (h ▸ hx)
    have hx21 : x ≠ 21 := fun h ↦ h21 (h ▸ hx)
    have hx22 : x ≠ 22 := fun h ↦ h22 (h ▸ hx)
    have hx23 : x ≠ 23 := fun h ↦ h23 (h ▸ hx)
    have hx26 : x ≠ 26 := fun h ↦ h26 (h ▸ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨hd2, hd3, hd5⟩ := dvd_two_three_five_of_subset hcorr (by decide) (by decide) hsub
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 18 ∧ ¬ 2 ^ 2 ∣ 18),
    factorization_eq_of_exact (k := 2) Nat.prime_two (by norm_num : 2 ^ 2 ∣ 20 ∧ ¬ 2 ^ 3 ∣ 20),
    factorization_eq_of_exact (k := 3) Nat.prime_two (by norm_num : 2 ^ 3 ∣ 24 ∧ ¬ 2 ^ 4 ∣ 24),
    factorization_eq_of_exact (k := 0) Nat.prime_two (by norm_num : 2 ^ 0 ∣ 25 ∧ ¬ 2 ^ 1 ∣ 25),
    factorization_eq_of_exact (k := 2) Nat.prime_three (by norm_num : 3 ^ 2 ∣ 18 ∧ ¬ 3 ^ 3 ∣ 18),
    factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 20 ∧ ¬ 3 ^ 1 ∣ 20),
    factorization_eq_of_exact (k := 1) Nat.prime_three (by norm_num : 3 ^ 1 ∣ 24 ∧ ¬ 3 ^ 2 ∣ 24),
    factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 25 ∧ ¬ 3 ^ 1 ∣ 25),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 18 ∧ ¬ 5 ^ 1 ∣ 18),
    factorization_eq_of_exact (k := 1) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 1 ∣ 20 ∧ ¬ 5 ^ 2 ∣ 20),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 24 ∧ ¬ 5 ^ 1 ∣ 24),
    factorization_eq_of_exact (k := 2) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 2 ∣ 25 ∧ ¬ 5 ^ 3 ∣ 25)] at hd2 hd3 hd5
  have hc18 := hA.count_bounds_of_head? hcorr.head?
  omega

/-- Exact value $g_2(18) = 27$, realized by $18 \cdot 24 \cdot 27 = 108^2$. -/
theorem g_two_eighteen : g 2 18 = 27 := by
  apply le_antisymm
  · exact g_le_of_concrete 2 18 1 27 1 108 [(18, 1), (24, 1), (27, 1)]
  · exact le_trans twentySeven_le_g_four_eighteen
      (g_le_g_of_dvd (by decide : 2 ≤ 2) (by decide : 2 ∣ 4) 18)

/-- Exact value $g_4(18) = 27$, realized by $18^2 \cdot 24^2 \cdot 27^2 = 108^4$. -/
theorem g_four_eighteen : g 4 18 = 27 := by
  apply le_antisymm
  · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 2) (by decide : 2 ∣ 4) 18) g_two_eighteen.le
  · exact twentySeven_le_g_four_eighteen

/-- For every exponent $m \ge 2$ with $5 \nmid m$ and $m \notin \{2, 4\}$, $g_m(18) = 25$. -/
theorem g_eighteen_of_not_five_dvd_of_ne {m : ℕ} (hm : 2 ≤ m) (h5 : ¬ 5 ∣ m)
    (hm2 : m ≠ 2) (hm4 : m ≠ 4) : g m 18 = 25 := by
  apply le_antisymm
  · rcases eq_or_ne m 8 with rfl | hm8
    · exact g_le_of_concrete 8 18 4 25 3 30 [(18, 4), (20, 2), (25, 3)]
    · have hr4 : 1 ≤ 4 % m ∧ 4 % m ≤ m - 1 := mod_bounds_of_not_dvd hm
        (not_dvd_of_forall_divisors_ne (by decide)
          (by intro d hd; fin_cases hd <;> omega))
      have hr10 : 1 ≤ 10 % m ∧ 10 % m ≤ m - 1 := mod_bounds_of_not_dvd hm
        (not_dvd_of_forall_divisors_ne (by decide)
          (by intro d hd; fin_cases hd <;> omega))
      have hr8 : 1 ≤ m - 8 % m ∧ m - 8 % m ≤ m - 1 := sub_mod_bounds_of_not_dvd hm
        (not_dvd_of_forall_divisors_ne (by decide)
          (by intro d hd; fin_cases hd <;> omega))
      have hr5 : 1 ≤ m - 5 % m ∧ m - 5 % m ≤ m - 1 := sub_mod_bounds_of_not_dvd hm
        (not_dvd_of_forall_divisors_ne (by decide)
          (by intro d hd; fin_cases hd <;> omega))
      let terms : List (ℕ × ℕ) := [(18, 4 % m), (20, 10 % m), (24, m - 8 % m), (25, m - 5 % m)]
      have hdvd : ∀ q : ℕ, q.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum := by
        apply forall_prime_dvd_sum_of_dvd_mem (P := [2, 3, 5])
        · intro p hp q hq hqdvd
          have hpdvd : p.1 ∣ ([2, 3, 5].map (· ^ 3)).prod := by
            simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> norm_num
          exact mem_primes_of_dvd_prod_pow hq (by decide) (dvd_trans hqdvd hpdvd)
        · intro q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              factorization_eq_of_exact (k := 1) Nat.prime_two
                (by norm_num : 2 ^ 1 ∣ 18 ∧ ¬ 2 ^ 2 ∣ 18),
              factorization_eq_of_exact (k := 2) Nat.prime_two
                (by norm_num : 2 ^ 2 ∣ 20 ∧ ¬ 2 ^ 3 ∣ 20),
              factorization_eq_of_exact (k := 3) Nat.prime_two
                (by norm_num : 2 ^ 3 ∣ 24 ∧ ¬ 2 ^ 4 ∣ 24),
              factorization_eq_of_exact (k := 0) Nat.prime_two
                (by norm_num : 2 ^ 0 ∣ 25 ∧ ¬ 2 ^ 1 ∣ 25)]
            apply Int.ofNat_dvd.mp
            push_cast [natCast_sub_mod_eq (by omega : 0 < m), int_emod_eq]
            exact ⟨3 - (4 : ℤ) / (m : ℤ) - 2 * ((10 : ℤ) / (m : ℤ)) +
              3 * ((8 : ℤ) / (m : ℤ)), by ring⟩
          · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              factorization_eq_of_exact (k := 2) Nat.prime_three
                (by norm_num : 3 ^ 2 ∣ 18 ∧ ¬ 3 ^ 3 ∣ 18),
              factorization_eq_of_exact (k := 0) Nat.prime_three
                (by norm_num : 3 ^ 0 ∣ 20 ∧ ¬ 3 ^ 1 ∣ 20),
              factorization_eq_of_exact (k := 1) Nat.prime_three
                (by norm_num : 3 ^ 1 ∣ 24 ∧ ¬ 3 ^ 2 ∣ 24),
              factorization_eq_of_exact (k := 0) Nat.prime_three
                (by norm_num : 3 ^ 0 ∣ 25 ∧ ¬ 3 ^ 1 ∣ 25)]
            apply Int.ofNat_dvd.mp
            push_cast [natCast_sub_mod_eq (by omega : 0 < m), int_emod_eq]
            exact ⟨1 - 2 * ((4 : ℤ) / (m : ℤ)) + (8 : ℤ) / (m : ℤ), by ring⟩
          · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
                (by norm_num : 5 ^ 0 ∣ 18 ∧ ¬ 5 ^ 1 ∣ 18),
              factorization_eq_of_exact (k := 1) (by norm_num : (5 : ℕ).Prime)
                (by norm_num : 5 ^ 1 ∣ 20 ∧ ¬ 5 ^ 2 ∣ 20),
              factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
                (by norm_num : 5 ^ 0 ∣ 24 ∧ ¬ 5 ^ 1 ∣ 24),
              factorization_eq_of_exact (k := 2) (by norm_num : (5 : ℕ).Prime)
                (by norm_num : 5 ^ 2 ∣ 25 ∧ ¬ 5 ^ 3 ∣ 25)]
            apply Int.ofNat_dvd.mp
            push_cast [natCast_sub_mod_eq (by omega : 0 < m), int_emod_eq]
            exact ⟨2 - (10 : ℤ) / (m : ℤ) + 2 * ((5 : ℤ) / (m : ℤ)), by ring⟩
      obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_dvd hm (by simp [terms])
        (by intro p hp; simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl <;> omega)
        rfl hr4.1 rfl hr5.1 hdvd
      exact g_le_of_isMProductSeq hA hh hl
  · exact twentyFive_le_g_eighteen_of_not_five_dvd hm h5

/-- Complete evaluation of $g_m(18)$ for all $m \ge 2$. -/
theorem g_eighteen_eq {m : ℕ} (hm : 2 ≤ m) :
    g m 18 = if 5 ∣ m then 24 else if m = 2 ∨ m = 4 then 27 else 25 := by
  split_ifs with h5 h24
  · exact g_eighteen_of_five_dvd hm h5
  · rcases h24 with rfl | rfl
    · exact g_two_eighteen
    · exact g_four_eighteen
  · push Not at h24
    exact g_eighteen_of_not_five_dvd_of_ne hm h5 h24.1 h24.2

/-! ### Exact evaluations for $n = 48$ -/

private theorem fiftyFour_le_g_fortyEight {m : ℕ} (hm : 2 ≤ m) : 54 ≤ g m 48 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm 48
  have h51 : 51 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (17 : ℕ).Prime)
    hcorr.isMProductSeq hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have hexact3 : ExactPrimePowDvd 3 1 48 := exactPrimePowDvd_iff.mpr (by norm_num)
  obtain ⟨y, hy_mem, h3y, hy_ge⟩ := exists_gt_dvd_of_exactPrimePowDvd_of_lt_add_prime
    hm Nat.prime_three hcorr.isMProductSeq hcorr.head? le_rfl (Nat.coprime_one_left m) hexact3
    (by omega) hcorr.head_mem
  have hy_le : y ≤ g m 48 := (hcorr.bounds_of_mem hy_mem).2
  have hy51 : y = 51 := by omega
  exact h51 (hy51 ▸ hy_mem)

/-- For every exponent $m \ge 2$ divisible by $11$, $g_m(48) = 54$. -/
theorem g_fortyEight_of_eleven_dvd {m : ℕ} (hm : 2 ≤ m) (h11 : 11 ∣ m) : g m 48 = 54 := by
  apply le_antisymm
  · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 11) h11 48)
      (g_le_of_concrete 11 48 2 54 3 6 [(48, 2), (54, 3)])
  · exact fiftyFour_le_g_fortyEight hm

/-- For every even exponent $m \ge 2$, $g_m(48) = 54$. -/
theorem g_fortyEight_of_even {m : ℕ} (hm : 2 ≤ m) (h2 : 2 ∣ m) : g m 48 = 54 := by
  apply le_antisymm
  · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 2) h2 48)
      (g_le_of_concrete 2 48 1 54 1 360 [(48, 1), (50, 1), (54, 1)])
  · exact fiftyFour_le_g_fortyEight hm

private theorem fiftySix_le_g_fortyEight_of_odd_of_not_eleven_dvd {m : ℕ}
    (hm : 2 ≤ m) (h2 : ¬ 2 ∣ m) (h11 : ¬ 11 ∣ m) : 56 ≤ g m 48 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm 48
  have hA := hcorr.isMProductSeq
  have h51 : 51 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (17 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h52 : 52 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (13 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h53 : 53 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (53 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h55 : 55 ∉ A := not_mem_of_prime_one_bounds hm (by norm_num : (11 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have hsub : ∀ x ∈ A, x ∈ ([48, 49, 50, 54] : List ℕ) := by
    intro x hx
    have hbx := hcorr.bounds_of_mem hx
    have hx51 : x ≠ 51 := fun h ↦ h51 (h ▸ hx)
    have hx52 : x ≠ 52 := fun h ↦ h52 (h ▸ hx)
    have hx53 : x ≠ 53 := fun h ↦ h53 (h ▸ hx)
    have hx55 : x ≠ 55 := fun h ↦ h55 (h ▸ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨hd2, hd3, hd5⟩ := dvd_two_three_five_of_subset hcorr (by decide) (by decide) hsub
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    factorization_eq_of_exact (k := 4) Nat.prime_two (by norm_num : 2 ^ 4 ∣ 48 ∧ ¬ 2 ^ 5 ∣ 48),
    factorization_eq_of_exact (k := 0) Nat.prime_two (by norm_num : 2 ^ 0 ∣ 49 ∧ ¬ 2 ^ 1 ∣ 49),
    factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 50 ∧ ¬ 2 ^ 2 ∣ 50),
    factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 54 ∧ ¬ 2 ^ 2 ∣ 54),
    factorization_eq_of_exact (k := 1) Nat.prime_three (by norm_num : 3 ^ 1 ∣ 48 ∧ ¬ 3 ^ 2 ∣ 48),
    factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 49 ∧ ¬ 3 ^ 1 ∣ 49),
    factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 50 ∧ ¬ 3 ^ 1 ∣ 50),
    factorization_eq_of_exact (k := 3) Nat.prime_three (by norm_num : 3 ^ 3 ∣ 54 ∧ ¬ 3 ^ 4 ∣ 54),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 48 ∧ ¬ 5 ^ 1 ∣ 48),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 49 ∧ ¬ 5 ^ 1 ∣ 49),
    factorization_eq_of_exact (k := 2) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 2 ∣ 50 ∧ ¬ 5 ^ 3 ∣ 50),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 54 ∧ ¬ 5 ^ 1 ∣ 54)] at hd2 hd3 hd5
  have hcop2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2
  have hd_2r3 : m ∣ 2 * A.count 50 := by simpa [mul_comm] using hd5
  have hr3_zero : A.count 50 = 0 :=
    Nat.eq_zero_of_dvd_of_lt (hcop2.symm.dvd_of_dvd_mul_left hd_2r3) (hA.count_lt 50)
  rw [hr3_zero] at hd2
  have hd_3v2 : m ∣ (A.count 48 * 1 + (0 + (0 + (A.count 54 * 3 + 0)))) + 11 * A.count 48 := by
    have hmul : m ∣ 3 * (A.count 48 * 4 + (0 + (0 * 1 + (A.count 54 * 1 + 0)))) :=
      dvd_mul_of_dvd_right hd2 3
    convert hmul using 1; ring
  have hd_11r1 : m ∣ 11 * A.count 48 := (Nat.dvd_add_iff_right (by simpa using hd3)).mpr hd_3v2
  have hcop11 : Nat.Coprime 11 m :=
    (Nat.Prime.coprime_iff_not_dvd (by norm_num : (11 : ℕ).Prime)).mpr h11
  have hd_r1 : m ∣ A.count 48 := hcop11.symm.dvd_of_dvd_mul_left hd_11r1
  have hc48 := hA.count_bounds_of_head? hcorr.head?
  have := Nat.le_of_dvd (by omega) hd_r1
  omega

private theorem sixty_le_g_nine_fortyEight : 60 ≤ g 9 48 := by
  by_contra hlt
  obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by decide : 2 ≤ 9) 48
  have hA := hcorr.isMProductSeq
  have h51 : 51 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (17 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h52 : 52 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (13 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h53 : 53 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (53 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h55 : 55 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (11 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h57 : 57 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (19 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h58 : 58 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (29 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have h59 : 59 ∉ A := not_mem_of_prime_one_bounds (by decide) (by norm_num : (59 : ℕ).Prime)
    hA hcorr.head? hcorr.getLast? (by norm_num) (by omega)
  have hsub : ∀ x ∈ A, x ∈ ([48, 49, 50, 54, 56] : List ℕ) := by
    intro x hx
    have hbx := hcorr.bounds_of_mem hx
    have hx51 : x ≠ 51 := fun h ↦ h51 (h ▸ hx)
    have hx52 : x ≠ 52 := fun h ↦ h52 (h ▸ hx)
    have hx53 : x ≠ 53 := fun h ↦ h53 (h ▸ hx)
    have hx55 : x ≠ 55 := fun h ↦ h55 (h ▸ hx)
    have hx57 : x ≠ 57 := fun h ↦ h57 (h ▸ hx)
    have hx58 : x ≠ 58 := fun h ↦ h58 (h ▸ hx)
    have hx59 : x ≠ 59 := fun h ↦ h59 (h ▸ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  obtain ⟨hd2, hd3, hd5⟩ := dvd_two_three_five_of_subset hcorr (by decide) (by decide) hsub
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    factorization_eq_of_exact (k := 4) Nat.prime_two (by norm_num : 2 ^ 4 ∣ 48 ∧ ¬ 2 ^ 5 ∣ 48),
    factorization_eq_of_exact (k := 0) Nat.prime_two (by norm_num : 2 ^ 0 ∣ 49 ∧ ¬ 2 ^ 1 ∣ 49),
    factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 50 ∧ ¬ 2 ^ 2 ∣ 50),
    factorization_eq_of_exact (k := 1) Nat.prime_two (by norm_num : 2 ^ 1 ∣ 54 ∧ ¬ 2 ^ 2 ∣ 54),
    factorization_eq_of_exact (k := 3) Nat.prime_two (by norm_num : 2 ^ 3 ∣ 56 ∧ ¬ 2 ^ 4 ∣ 56),
    factorization_eq_of_exact (k := 1) Nat.prime_three (by norm_num : 3 ^ 1 ∣ 48 ∧ ¬ 3 ^ 2 ∣ 48),
    factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 49 ∧ ¬ 3 ^ 1 ∣ 49),
    factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 50 ∧ ¬ 3 ^ 1 ∣ 50),
    factorization_eq_of_exact (k := 3) Nat.prime_three (by norm_num : 3 ^ 3 ∣ 54 ∧ ¬ 3 ^ 4 ∣ 54),
    factorization_eq_of_exact (k := 0) Nat.prime_three (by norm_num : 3 ^ 0 ∣ 56 ∧ ¬ 3 ^ 1 ∣ 56),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 48 ∧ ¬ 5 ^ 1 ∣ 48),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 49 ∧ ¬ 5 ^ 1 ∣ 49),
    factorization_eq_of_exact (k := 2) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 2 ∣ 50 ∧ ¬ 5 ^ 3 ∣ 50),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 54 ∧ ¬ 5 ^ 1 ∣ 54),
    factorization_eq_of_exact (k := 0) (by norm_num : (5 : ℕ).Prime)
      (by norm_num : 5 ^ 0 ∣ 56 ∧ ¬ 5 ^ 1 ∣ 56)] at hd2 hd3 hd5
  have hc48 := hA.count_bounds_of_head? hcorr.head?
  have hc50 := hA.count_le 50
  omega

private theorem g_three_fortyEight_le : g 3 48 ≤ 60 :=
  g_le_of_concrete 3 48 1 60 2 151200 [(48, 1), (49, 1), (50, 2), (54, 2), (56, 1), (60, 2)]

/-- Exact value $g_3(48) = 60$, realized by
$48 \cdot 49 \cdot 50^2 \cdot 54^2 \cdot 56 \cdot 60^2 = 151200^3$. -/
theorem g_three_fortyEight : g 3 48 = 60 := by
  apply le_antisymm g_three_fortyEight_le
  exact le_trans sixty_le_g_nine_fortyEight
    (g_le_g_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ 9) 48)

/-- Exact value $g_9(48) = 60$. -/
theorem g_nine_fortyEight : g 9 48 = 60 := by
  apply le_antisymm
  · exact le_trans (g_le_g_of_dvd (by decide : 2 ≤ 3) (by decide : 3 ∣ 9) 48) g_three_fortyEight_le
  · exact sixty_le_g_nine_fortyEight

/-- For every odd exponent $m \ge 2$ with $11 \nmid m$ and $m \notin \{3, 9\}$, $g_m(48) = 56$. -/
theorem g_fortyEight_of_odd_of_not_eleven_dvd_of_ne {m : ℕ} (hm : 2 ≤ m)
    (h2 : ¬ 2 ∣ m) (h11 : ¬ 11 ∣ m) (hm3 : m ≠ 3) (hm9 : m ≠ 9) : g m 48 = 56 := by
  apply le_antisymm
  · have hr18 : 1 ≤ 18 % m ∧ 18 % m ≤ m - 1 := mod_bounds_of_not_dvd hm
      (not_dvd_of_forall_divisors_ne (by decide)
        (by intro d hd; fin_cases hd <;> omega))
    have hr11 : 1 ≤ 11 % m ∧ 11 % m ≤ m - 1 := mod_bounds_of_not_dvd hm
      (not_dvd_of_forall_divisors_ne (by decide)
        (by intro d hd; fin_cases hd <;> omega))
    have hr6 : 1 ≤ m - 6 % m ∧ m - 6 % m ≤ m - 1 := sub_mod_bounds_of_not_dvd hm
      (not_dvd_of_forall_divisors_ne (by decide)
        (by intro d hd; fin_cases hd <;> omega))
    have hr22 : 1 ≤ m - 22 % m ∧ m - 22 % m ≤ m - 1 := sub_mod_bounds_of_not_dvd hm
      (not_dvd_of_forall_divisors_ne (by decide)
        (by intro d hd; fin_cases hd <;> omega))
    let terms : List (ℕ × ℕ) := [(48, 18 % m), (49, 11 % m), (54, m - 6 % m), (56, m - 22 % m)]
    have hdvd : ∀ q : ℕ, q.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization q).sum := by
      apply forall_prime_dvd_sum_of_dvd_mem (P := [2, 3, 7])
      · intro p hp q hq hqdvd
        have hpdvd : p.1 ∣ ([2, 3, 7].map (· ^ 4)).prod := by
          simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> norm_num
        exact mem_primes_of_dvd_prod_pow hq (by decide) (dvd_trans hqdvd hpdvd)
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            factorization_eq_of_exact (k := 4) Nat.prime_two
              (by norm_num : 2 ^ 4 ∣ 48 ∧ ¬ 2 ^ 5 ∣ 48),
            factorization_eq_of_exact (k := 0) Nat.prime_two
              (by norm_num : 2 ^ 0 ∣ 49 ∧ ¬ 2 ^ 1 ∣ 49),
            factorization_eq_of_exact (k := 1) Nat.prime_two
              (by norm_num : 2 ^ 1 ∣ 54 ∧ ¬ 2 ^ 2 ∣ 54),
            factorization_eq_of_exact (k := 3) Nat.prime_two
              (by norm_num : 2 ^ 3 ∣ 56 ∧ ¬ 2 ^ 4 ∣ 56)]
          apply Int.ofNat_dvd.mp
          push_cast [natCast_sub_mod_eq (by omega : 0 < m), int_emod_eq]
          exact ⟨4 - 4 * ((18 : ℤ) / (m : ℤ)) + (6 : ℤ) / (m : ℤ) +
            3 * ((22 : ℤ) / (m : ℤ)), by ring⟩
        · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            factorization_eq_of_exact (k := 1) Nat.prime_three
              (by norm_num : 3 ^ 1 ∣ 48 ∧ ¬ 3 ^ 2 ∣ 48),
            factorization_eq_of_exact (k := 0) Nat.prime_three
              (by norm_num : 3 ^ 0 ∣ 49 ∧ ¬ 3 ^ 1 ∣ 49),
            factorization_eq_of_exact (k := 3) Nat.prime_three
              (by norm_num : 3 ^ 3 ∣ 54 ∧ ¬ 3 ^ 4 ∣ 54),
            factorization_eq_of_exact (k := 0) Nat.prime_three
              (by norm_num : 3 ^ 0 ∣ 56 ∧ ¬ 3 ^ 1 ∣ 56)]
          apply Int.ofNat_dvd.mp
          push_cast [natCast_sub_mod_eq (by omega : 0 < m), int_emod_eq]
          exact ⟨3 - (18 : ℤ) / (m : ℤ) + 3 * ((6 : ℤ) / (m : ℤ)), by ring⟩
        · simp only [terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            factorization_eq_of_exact (k := 0) (by norm_num : (7 : ℕ).Prime)
              (by norm_num : 7 ^ 0 ∣ 48 ∧ ¬ 7 ^ 1 ∣ 48),
            factorization_eq_of_exact (k := 2) (by norm_num : (7 : ℕ).Prime)
              (by norm_num : 7 ^ 2 ∣ 49 ∧ ¬ 7 ^ 3 ∣ 49),
            factorization_eq_of_exact (k := 0) (by norm_num : (7 : ℕ).Prime)
              (by norm_num : 7 ^ 0 ∣ 54 ∧ ¬ 7 ^ 1 ∣ 54),
            factorization_eq_of_exact (k := 1) (by norm_num : (7 : ℕ).Prime)
              (by norm_num : 7 ^ 1 ∣ 56 ∧ ¬ 7 ^ 2 ∣ 56)]
          apply Int.ofNat_dvd.mp
          push_cast [natCast_sub_mod_eq (by omega : 0 < m), int_emod_eq]
          exact ⟨1 - 2 * ((11 : ℤ) / (m : ℤ)) + (22 : ℤ) / (m : ℤ), by ring⟩
    obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_dvd hm (by simp [terms])
      (by intro p hp; simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> omega)
      rfl hr18.1 rfl hr22.1 hdvd
    exact g_le_of_isMProductSeq hA hh hl
  · exact fiftySix_le_g_fortyEight_of_odd_of_not_eleven_dvd hm h2 h11

/-- Complete evaluation of $g_m(48)$ for all $m \ge 2$. -/
theorem g_fortyEight_eq {m : ℕ} (hm : 2 ≤ m) :
    g m 48 = if 11 ∣ m ∨ 2 ∣ m then 54 else if m = 3 ∨ m = 9 then 60 else 56 := by
  split_ifs with h54 h60
  · rcases h54 with h11 | h2
    · exact g_fortyEight_of_eleven_dvd hm h11
    · exact g_fortyEight_of_even hm h2
  · rcases h60 with rfl | rfl
    · exact g_three_fortyEight
    · exact g_nine_fortyEight
  · push Not at h54 h60
    exact g_fortyEight_of_odd_of_not_eleven_dvd_of_ne hm h54.2 h54.1 h60.1 h60.2

/-! ### Explicit corresponding-sequence witnesses -/

/-- The sequence $18^{\{2\}}, 24$ (`[18, 18, 24]`) is a corresponding sequence for $g_5(18) = 24$,
since $18^2 \cdot 24 = 6^5$. -/
theorem isCorrespondingSeq_five_eighteen : IsCorrespondingSeq 5 18 [18, 18, 24] :=
  isCorrespondingSeq_of_concrete 5 18 2 24 1 6 [(18, 2), (24, 1)] [18, 18, 24]
    (g_eighteen_of_five_dvd (by decide) (by decide))

/-- The sequence $48^{\{2\}}, 54^{\{3\}}$ (`[48, 48, 54, 54, 54]`) is a corresponding sequence for
$g_{11}(48) = 54$, since $48^2 \cdot 54^3 = 6^{11}$. -/
theorem isCorrespondingSeq_eleven_fortyEight :
    IsCorrespondingSeq 11 48 [48, 48, 54, 54, 54] :=
  isCorrespondingSeq_of_concrete 11 48 2 54 3 6 [(48, 2), (54, 3)] [48, 48, 54, 54, 54]
    (g_fortyEight_of_eleven_dvd (by decide) (by decide))

/-- The sequence $2, 4$ (`[2, 4]`) is a corresponding sequence for $g_3(2) = 4$, since
$2 \cdot 4 = 2^3$. -/
theorem isCorrespondingSeq_three_two : IsCorrespondingSeq 3 2 [2, 4] :=
  isCorrespondingSeq_of_concrete 3 2 1 4 1 2 [(2, 1), (4, 1)] [2, 4]
    (g_two_of_gt_two (by decide))

/-- The sequence $4, 8$ (`[4, 8]`) is a corresponding sequence for $g_5(4) = 8$, since
$4 \cdot 8 = 2^5$. -/
theorem isCorrespondingSeq_five_four : IsCorrespondingSeq 5 4 [4, 8] :=
  isCorrespondingSeq_of_concrete 5 4 1 8 1 2 [(4, 1), (8, 1)] [4, 8]
    (g_four_of_odd_gt_three (by decide) (by decide))

/-- The sequence $12, 18$ (`[12, 18]`) is a corresponding sequence for $g_3(12) = 18$, since
$12 \cdot 18 = 6^3$. -/
theorem isCorrespondingSeq_three_twelve : IsCorrespondingSeq 3 12 [12, 18] :=
  isCorrespondingSeq_of_concrete 3 12 1 18 1 6 [(12, 1), (18, 1)] [12, 18]
    (g_twelve_of_ne (by decide) (by decide) (by decide) (by decide))

end Papers.arxiv_2504_19196
