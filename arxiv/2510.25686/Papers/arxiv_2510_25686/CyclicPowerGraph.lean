module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarsha Banerjee, "The Szeged Index of
   Power Graph of Finite Groups", arXiv:2510.25686 (v1), https://arxiv.org/abs/2510.25686.
   Original paper copyright (c) 2025 Subarsha Banerjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Szeged
public import PaperLib.GroupTheory.PowerGraph.CyclicDihedral

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith

/-!
# Szeged Index of the Power Graph of Finite Cyclic Groups (`arXiv:2510.25686v1`, Section 3.1)

Formalizes Section 3.1 of Subarsha Banerjee, *"The Szeged Index of Power Graph of
Finite Groups"* (`arXiv:2510.25686v1`, `Submission.tex`), together
with Section 4 cyclic-group benchmark evaluations:

1. **Divisor counts and generalized-join structure**: ordered prime-factorization formulas for the
   total divisor count $D'$ and nontrivial proper divisor count $D$ (Eq. (11)), totient sum
   over nontrivial proper divisors, and the complete-clique substitution specification for
   `Group.powerGraph (Multiplicative (ZMod n))` (Theorem 3.1).
2. **General cyclic Szeged index formula and proper power graph companion**: exact closed-form
   Szeged index of `(Nat.divisorJoinBase n).subst (fun k ↦ ⊤)` for arbitrary positive clique sizes,
   yielding `szegedIndex_powerGraph_zmod`, `szegedIndex_powerGraph_isCyclic`,
   `szegedIndex_properPowerGraph_zmod`, and `szegedIndex_properPowerGraph_isCyclic` for
   all `2 ≤ n` (Theorem 3.2).
3. **Line-351 statement discrepancy analysis**: defines `cyclicPowerPaperStmtFormula n` for
   the displayed formula on line 351, proves it is an upper bound for all `2 ≤ n`, characterizes
   exact equality via pairwise non-divisibility among nontrivial proper divisors, and establishes
   the concrete separation `28 ≠ 48` at `n = 8`.
4. **Closed-form specializations and concrete benchmarks**: prime powers $n = p^m$, semiprimes
   $n = p q$ for distinct primes $p \neq q$ (over both `ℕ` and `ℚ`), prime-times-prime-square
   $n = p q^2$ over `ℤ`, and exact evaluations at $n \in \{6, 8, 12, 18, 21\}$.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_25686`:

- `powerGraph_adj_iff_exists_pos_pow`, `card_divisors_eq_prod_orderEmbOfFin`,
  `card_nontrivialDivisors_eq_prod_orderEmbOfFin`, `sum_totient_nontrivialDivisors`.
- `nontrivialDivisors_mul_primes`, `nontrivialDivisors_prime_mul_prime_sq`,
  `card_nontrivialDivisors_prime_mul_prime_sq`, `szegedIndex_divisorJoinBase_subst_top`.
- `cyclicPowerGraphIsoSubst_spec`, `szegedIndex_powerGraph_zmod`,
  `szegedIndex_powerGraph_isCyclic`, `szegedIndex_properPowerGraph_zmod`,
  `szegedIndex_properPowerGraph_isCyclic`.
- `cyclicPowerPaperStmtFormula`, `szegedIndex_powerGraph_zmod_le_paperStmtFormula`,
  `szegedIndex_powerGraph_zmod_eq_paperStmtFormula_iff`,
  `szegedIndex_powerGraph_zmod_eight`, `cyclicPowerPaperStmtFormula_eight`,
  `szegedIndex_powerGraph_zmod_eight_ne_paperStmtFormula`,
  `not_forall_szegedIndex_powerGraph_zmod_eq_paperStmtFormula`.
- `szegedIndex_powerGraph_zmod_prime_pow`,
  `szegedIndex_powerGraph_zmod_mul_primes`,
  `szegedIndex_powerGraph_zmod_mul_primes_cast_rat`,
  `szegedIndex_powerGraph_zmod_prime_mul_prime_sq`.
- `szegedIndex_powerGraph_zmod_six`, `szegedIndex_powerGraph_zmod_twelve`,
  `szegedIndex_powerGraph_zmod_eighteen`, `szegedIndex_powerGraph_zmod_twentyOne`,
  `cyclicPowerGraph_standing_hypotheses_nonvacuous`.

## Source correspondence

- `Submission.tex`, Section 3.1:
  - Unnumbered $D'$ display and Equation (11) (lines 315–321): `Nat.card_divisors`,
    `Nat.card_nontrivialDivisors`, `card_divisors_eq_prod_orderEmbOfFin`,
    `card_nontrivialDivisors_eq_prod_orderEmbOfFin`.
  - Theorem 3.1 (lines 336–340): `Group.cyclicPowerGraphIsoSubst`,
    `cyclicPowerGraphIsoSubst_spec`.
  - Theorem 3.2 (lines 346–416): `szegedIndex_powerGraph_zmod`,
    `szegedIndex_powerGraph_isCyclic`, `szegedIndex_properPowerGraph_zmod`,
    `szegedIndex_properPowerGraph_isCyclic`, `cyclicPowerPaperStmtFormula`,
    `szegedIndex_powerGraph_zmod_le_paperStmtFormula`,
    `szegedIndex_powerGraph_zmod_eq_paperStmtFormula_iff`,
    `szegedIndex_powerGraph_zmod_eight`, `cyclicPowerPaperStmtFormula_eight`,
    `szegedIndex_powerGraph_zmod_eight_ne_paperStmtFormula`.
  - Proposition 3.1 (lines 419–426): `szegedIndex_powerGraph_zmod_prime_pow`.
  - Proposition 3.2 (lines 427–470): `szegedIndex_powerGraph_zmod_mul_primes`,
    `szegedIndex_powerGraph_zmod_mul_primes_cast_rat`.
  - Proposition 3.3 (lines 472–567): `szegedIndex_powerGraph_zmod_prime_mul_prime_sq`.
  - Section 4 SAGE benchmark (Listing 2, lines 817–831, $n = 21$) and concrete checks:
    `szegedIndex_powerGraph_zmod_six`, `szegedIndex_powerGraph_zmod_twelve`,
    `szegedIndex_powerGraph_zmod_eighteen`, `szegedIndex_powerGraph_zmod_twentyOne`.

## Formalization notes

- **Statement discrepancy in Theorem 3.2 (line 351 vs. proof lines 388–409)**: the
  proof derives $\sum_{i=1}^D (\sum_{k : d_k \nsim d_i} \varphi(d_k) + 1) \ell \varphi(d_i)$ on
  lines 392, 401, and 409 (with a minor upper-limit typo $n$ for $D$ on lines 410–413), whereas the
  displayed theorem statement on line 351 writes $(n - \ell - \varphi(d_i) + 1) \varphi(d_i) \ell$,
  counting all $k \neq i$ rather than only $k$ with $d_k \nsim d_i$. The proof formula holds for
  all $n \ge 2$ (`szegedIndex_powerGraph_zmod`), while the line-351 expression
  (`cyclicPowerPaperStmtFormula`) agrees with $Sz(\mathcal{P}(\mathbb{Z}_n))$ if and only if
  `n.nontrivialDivisors` forms a divisibility antichain
  (`szegedIndex_powerGraph_zmod_eq_paperStmtFormula_iff`), failing at $n = 8$ where
  $28 \neq 48$ (`szegedIndex_powerGraph_zmod_eight_ne_paperStmtFormula`).
- **Implicit domain hypotheses in Proposition 3.3 (lines 472–486)**: the statement writes
  "If $n = pq^2$" without repeating that $p$ and $q$ are distinct primes, while the proof
  explicitly uses the four proper divisors $\{p, q, q^2, pq\}$ and $\varphi(pq^2) = q(p-1)(q-1)$
  (failing at $p = q = 2$, $n = 8$, where $28 \neq 99$).
  `szegedIndex_powerGraph_zmod_prime_mul_prime_sq` states
  `(hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)` explicitly over `ℤ`. See
  `README.md#formalization-notes`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2510_25686

open Group

/-! ### 1. Divisor Counts, Totient Sums, and Base-Substitution Szeged Formula -/

section DivisorAndSubstitution

/-- In any finite group `G`, two vertices `u, v : G` are adjacent in `Group.powerGraph G` if and
only if they are distinct and one is a positive natural-number power of the other (`u = v ^ m` or
`v = u ^ n` with `m > 0`, `n > 0`). -/
theorem powerGraph_adj_iff_exists_pos_pow {G : Type*} [Group G] [Finite G] {u v : G} :
    (powerGraph G).Adj u v ↔
      u ≠ v ∧ ((∃ m : ℕ, 0 < m ∧ u = v ^ m) ∨ (∃ n : ℕ, 0 < n ∧ v = u ^ n)) := by
  rw [powerGraph_adj_iff_exists_pow]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_
  · refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, _, hm⟩ ↦ ⟨m, hm.symm⟩⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · exact ⟨orderOf v, orderOf_pos v, by rw [pow_zero] at hm; rw [← hm, pow_orderOf_eq_one]⟩
    · exact ⟨m, hpos, hm.symm⟩
  · refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun ⟨n, _, hn⟩ ↦ ⟨n, hn.symm⟩⟩
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨orderOf u, orderOf_pos u, by rw [pow_zero] at hn; rw [← hn, pow_orderOf_eq_one]⟩
    · exact ⟨n, hpos, hn.symm⟩

@[to_additive]
private lemma prod_orderEmbOfFin {M : Type*} [CommMonoid M] (s : Finset ℕ) (f : ℕ → M) :
    (∏ i : Fin s.card, f (s.orderEmbOfFin rfl i)) = ∏ x ∈ s, f x :=
  Finset.prod_bij (fun i _ ↦ s.orderEmbOfFin rfl i)
    (fun i _ ↦ Finset.orderEmbOfFin_mem s rfl i)
    (fun _ _ _ _ h ↦ (s.orderEmbOfFin rfl).injective h)
    (fun _ hx ↦
      let ⟨i, hi⟩ := (Finset.range_orderEmbOfFin s rfl).symm ▸ (Finset.mem_coe.mpr hx)
      ⟨i, Finset.mem_univ i, hi⟩)
    (fun _ _ ↦ rfl)

/-- Total positive divisor count of a nonzero natural number `n` expressed as a product over the
prime factors of `n` arranged in strictly increasing order (`n.primeFactors.orderEmbOfFin rfl`). -/
theorem card_divisors_eq_prod_orderEmbOfFin {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card =
      ∏ i : Fin n.primeFactors.card,
        (n.factorization (n.primeFactors.orderEmbOfFin rfl i) + 1) := by
  rw [prod_orderEmbOfFin n.primeFactors (fun p ↦ n.factorization p + 1), Nat.card_divisors hn]

/-- Count of positive nontrivial proper divisors of `n > 1` (`d ∣ n` with `1 < d < n`) expressed via
the strictly increasing prime factors of `n`. -/
theorem card_nontrivialDivisors_eq_prod_orderEmbOfFin {n : ℕ} (hn : 1 < n) :
    n.nontrivialDivisors.card =
      (∏ i : Fin n.primeFactors.card,
        (n.factorization (n.primeFactors.orderEmbOfFin rfl i) + 1)) - 2 := by
  rw [prod_orderEmbOfFin n.primeFactors (fun p ↦ n.factorization p + 1),
    Nat.card_nontrivialDivisors hn]

/-- For `2 ≤ n`, the sum of `d.totient` over all nontrivial proper divisors `d ∈
n.nontrivialDivisors` equals `n - (n.totient + 1)`. -/
theorem sum_totient_nontrivialDivisors {n : ℕ} (hn : 2 ≤ n) :
    (∑ d ∈ n.nontrivialDivisors, d.totient) = n - (n.totient + 1) := by
  have hpart : n.divisors = insert n (insert 1 n.nontrivialDivisors) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_nontrivialDivisors]
    constructor
    · rintro ⟨hdvd, _⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      rcases eq_or_lt_of_le hdle with rfl | hdlt
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le (show 1 ≤ d by omega) with h1 | h1lt
        · exact Or.inr (Or.inl h1.symm)
        · exact Or.inr (Or.inr ⟨hdvd, h1lt, hdlt⟩)
    · rintro (rfl | rfl | ⟨hdvd, -, -⟩)
      · exact ⟨dvd_rfl, by omega⟩
      · exact ⟨one_dvd n, by omega⟩
      · exact ⟨hdvd, by omega⟩
  have hn_not : n ∉ insert 1 n.nontrivialDivisors := by
    simp only [Finset.mem_insert, Nat.mem_nontrivialDivisors, not_or]
    exact ⟨by omega, fun h ↦ lt_irrefl n h.2.2⟩
  have h1_not : 1 ∉ n.nontrivialDivisors := by simp [Nat.mem_nontrivialDivisors]
  have htot := Nat.sum_totient n
  rw [hpart, Finset.sum_insert hn_not, Finset.sum_insert h1_not, Nat.totient_one] at htot
  omega

/-- For any primes `p` and `q`, the nontrivial proper divisors of `p * q` are `{p, q}`. -/
theorem nontrivialDivisors_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q).nontrivialDivisors = {p, q} := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  ext d
  simp only [Nat.mem_nontrivialDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hdvd, hd1, hdlt⟩
    rcases hp.eq_one_or_self_of_dvd (d.gcd p) (Nat.gcd_dvd_right d p) with hcop | hpdvd
    · have hdq : d ∣ q := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
      rcases hq.eq_one_or_self_of_dvd d hdq with hd | hd
      · omega
      · exact Or.inr hd
    · have hpd : p ∣ d := hpdvd ▸ Nat.gcd_dvd_left d p
      obtain ⟨k, rfl⟩ := hpd
      have hkq : k ∣ q := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
      rcases hq.eq_one_or_self_of_dvd k hkq with hk | hk
      · subst hk; exact Or.inl (mul_one p)
      · rw [hk] at hdlt; exact absurd hdlt (lt_irrefl (p * q))
  · rintro (hd | hd)
    · rw [hd]; exact ⟨dvd_mul_right p q, hp1, lt_mul_of_one_lt_right hp.pos hq1⟩
    · rw [hd]; exact ⟨dvd_mul_left q p, hq1, lt_mul_of_one_lt_left hq.pos hp1⟩

/-- For any primes `p` and `q`, the nontrivial proper divisors of `p * q ^ 2` are
`{p, q, q ^ 2, p * q}`. -/
theorem nontrivialDivisors_prime_mul_prime_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p * q ^ 2).nontrivialDivisors = {p, q, q ^ 2, p * q} := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq1 (by decide)
  ext d
  simp only [Nat.mem_nontrivialDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hdvd, hd1, hdlt⟩
    rcases hp.eq_one_or_self_of_dvd (d.gcd p) (Nat.gcd_dvd_right d p) with hcop | hpdvd
    · have hdq2 : d ∣ q ^ 2 := Nat.Coprime.dvd_of_dvd_mul_left hcop hdvd
      obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hq).mp hdq2
      have hacases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases hacases with rfl | rfl | rfl
      · simp at hd1
      · exact Or.inr (Or.inl (pow_one q))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · have hpd : p ∣ d := hpdvd ▸ Nat.gcd_dvd_left d p
      obtain ⟨k, rfl⟩ := hpd
      have hkq2 : k ∣ q ^ 2 := (mul_dvd_mul_iff_left hp.ne_zero).mp hdvd
      obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow hq).mp hkq2
      have hacases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases hacases with rfl | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr (Or.inr (by rw [pow_one])))
      · exact absurd hdlt (lt_irrefl _)
  · rintro (hd | hd | hd | hd) <;> rw [hd]
    · exact ⟨dvd_mul_right p (q ^ 2), hp1, lt_mul_of_one_lt_right hp.pos hq2⟩
    · exact ⟨⟨p * q, by ring⟩, hq1, by nlinarith⟩
    · exact ⟨dvd_mul_left (q ^ 2) p, hq2, lt_mul_of_one_lt_left (by positivity) hp1⟩
    · exact ⟨⟨q, by ring⟩, by nlinarith,
        Nat.mul_lt_mul_of_pos_left (lt_self_pow₀ hq1 (by decide)) hp.pos⟩

/-- For distinct primes `p ≠ q`, `p * q ^ 2` has exactly `4` nontrivial proper divisors. -/
theorem card_nontrivialDivisors_prime_mul_prime_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (p * q ^ 2).nontrivialDivisors.card = 4 := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hp_ne_q2 : p ≠ q ^ 2 := fun h ↦
    hpq ((hp.dvd_iff_eq hq.ne_one).mp ⟨q, by rw [h]; ring⟩)
  have hp_ne_pq : p ≠ p * q := by nlinarith
  have hq_ne_q2 : q ≠ q ^ 2 := by nlinarith
  have hq_ne_pq : q ≠ p * q := by nlinarith
  have hq2_ne_pq : q ^ 2 ≠ p * q := fun h ↦
    hpq (mul_right_cancel₀ hq.ne_zero (by simpa [sq] using h.symm))
  rw [nontrivialDivisors_prime_mul_prime_sq hp hq,
    Finset.card_insert_of_notMem (by simp [hpq, hp_ne_q2, hp_ne_pq]),
    Finset.card_insert_of_notMem (by simp [hq_ne_q2, hq_ne_pq]),
    Finset.card_insert_of_notMem (by simp [hq2_ne_pq]),
    Finset.card_singleton]

/-- Exact Szeged index of substituting complete cliques `Fin (s k)` of positive sizes `s k` into the
divisor-join base graph `Nat.divisorJoinBase n`, splitting off the universal `0`-fiber from the
nontrivial-divisor fibers `i.succ`. -/
theorem szegedIndex_divisorJoinBase_subst_top (n : ℕ)
    (s : Fin (n.nontrivialDivisors.card + 1) → ℕ) (hs : ∀ k, 0 < s k) :
    (let D := n.nontrivialDivisors.card
    let Q := Nat.divisorJoinBase n
    (Q.subst (fun k ↦ (⊤ : SimpleGraph (Fin (s k))))).szegedIndex =
      (s 0).choose 2 + (∑ i : Fin D, (s i.succ).choose 2) +
        (∑ i : Fin D,
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦ Qᶜ.Adj k.succ i.succ),
            s k.succ) + 1) * (s 0) * (s i.succ)) +
        ∑ i : Fin D, ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ i < j ∧ Q.Adj i.succ j.succ),
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              Q.Adj k.succ i.succ ∧ Qᶜ.Adj k.succ j.succ), s k.succ) + 1) *
            ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              Qᶜ.Adj k.succ i.succ ∧ Q.Adj k.succ j.succ), s k.succ) + 1) *
            (s i.succ) * (s j.succ)) := by
  dsimp only
  let D := n.nontrivialDivisors.card
  let Q := Nat.divisorJoinBase n
  have : ∀ k : Fin (D + 1), Nonempty (Fin (s k)) := fun k ↦ Fin.pos_iff_nonempty.mp (hs k)
  rw [SimpleGraph.szegedIndex_subst_top_linearOrder_of_edist_le_two
    (Nat.edist_divisorJoinBase_le_two n)]
  have htop : (∑ k : Fin (D + 1), (⊤ : SimpleGraph (Fin (s k))).szegedIndex) =
      (s 0).choose 2 + ∑ i : Fin D, (s i.succ).choose 2 := by
    have heach : ∀ k : Fin (D + 1),
        (⊤ : SimpleGraph (Fin (s k))).szegedIndex = (s k).choose 2 := fun k ↦ by
      rw [SimpleGraph.szegedIndex_top, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [Finset.sum_congr rfl fun k _ ↦ heach k, Fin.sum_univ_succ]
  rw [htop, Fin.sum_univ_succ]
  simp only [Fintype.card_fin]
  have hzero :
      (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) ↦ 0 < j ∧ Q.Adj 0 j),
        ((∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦ Q.Adj k 0 ∧ Qᶜ.Adj k j), s k) + 1) *
          ((∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦ Qᶜ.Adj k 0 ∧ Q.Adj k j), s k) + 1) *
          s 0 * s j) =
      ∑ i : Fin D,
        ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦ Qᶜ.Adj k.succ i.succ), s k.succ) + 1) *
          s 0 * s i.succ := by
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_add, Fin.succ_pos,
      Nat.divisorJoinBase_adj_zero_succ, and_self, Q]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hk1 : (∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦
        (Nat.divisorJoinBase n).Adj k 0 ∧ (Nat.divisorJoinBase n)ᶜ.Adj k i.succ), s k) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin D ↦ (Nat.divisorJoinBase n)ᶜ.Adj k.succ i.succ),
          s k.succ := by
      conv_lhs => rw [Finset.sum_filter, Fin.sum_univ_succ]
      conv_rhs => rw [Finset.sum_filter]
      simp [Nat.divisorJoinBase_adj_succ_zero]
    have hk2 : (∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦
        (Nat.divisorJoinBase n)ᶜ.Adj k 0 ∧ (Nat.divisorJoinBase n).Adj k i.succ), s k) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkc : (Nat.divisorJoinBase n)ᶜ.Adj k 0 := (Finset.mem_filter.mp hk).2.1
      induction k using Fin.cases with
      | zero => exact ((Nat.divisorJoinBase n)ᶜ.loopless.irrefl 0 hkc).elim
      | succ m =>
        rw [SimpleGraph.compl_adj] at hkc
        exact (hkc.2 (Nat.divisorJoinBase_adj_succ_zero n m)).elim
    rw [hk1, hk2]; ring
  have hsucc : ∀ i : Fin D,
      (∑ j ∈ Finset.univ.filter (fun j : Fin (D + 1) ↦ i.succ < j ∧ Q.Adj i.succ j),
        ((∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦
            Q.Adj k i.succ ∧ Qᶜ.Adj k j), s k) + 1) *
          ((∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦
            Qᶜ.Adj k i.succ ∧ Q.Adj k j), s k) + 1) *
          s i.succ * s j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ i < j ∧ Q.Adj i.succ j.succ),
        ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
            Q.Adj k.succ i.succ ∧ Qᶜ.Adj k.succ j.succ), s k.succ) + 1) *
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
            Qᶜ.Adj k.succ i.succ ∧ Q.Adj k.succ j.succ), s k.succ) + 1) *
          s i.succ * s j.succ := fun i ↦ by
    conv_lhs => rw [Finset.sum_filter, Fin.sum_univ_succ]
    conv_rhs => rw [Finset.sum_filter]
    simp only [not_lt_zero, false_and, ↓reduceIte, zero_add, Fin.succ_lt_succ_iff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : i < j ∧ Q.Adj i.succ j.succ
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hadj).elim,
        ite_eq_left_iff.mpr fun hn ↦ (hn hadj).elim]
      have hk1 : (∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦
          Q.Adj k i.succ ∧ Qᶜ.Adj k j.succ), s k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
            Q.Adj k.succ i.succ ∧ Qᶜ.Adj k.succ j.succ), s k.succ := by
        conv_lhs => rw [Finset.sum_filter, Fin.sum_univ_succ]
        conv_rhs => rw [Finset.sum_filter]
        have hnot0 : ¬ (Q.Adj 0 i.succ ∧ Qᶜ.Adj 0 j.succ) := by
          rw [SimpleGraph.compl_adj]; exact fun h ↦ h.2.2 (Nat.divisorJoinBase_adj_zero_succ n j)
        rw [ite_eq_right_iff.mpr fun hp ↦ (hnot0 hp).elim, zero_add]
      have hk2 : (∑ k ∈ Finset.univ.filter (fun k : Fin (D + 1) ↦
          Qᶜ.Adj k i.succ ∧ Q.Adj k j.succ), s k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
            Qᶜ.Adj k.succ i.succ ∧ Q.Adj k.succ j.succ), s k.succ := by
        conv_lhs => rw [Finset.sum_filter, Fin.sum_univ_succ]
        conv_rhs => rw [Finset.sum_filter]
        have hnot0 : ¬ (Qᶜ.Adj 0 i.succ ∧ Q.Adj 0 j.succ) := by
          rw [SimpleGraph.compl_adj]; exact fun h ↦ h.1.2 (Nat.divisorJoinBase_adj_zero_succ n i)
        rw [ite_eq_right_iff.mpr fun hp ↦ (hnot0 hp).elim, zero_add]
      rw [hk1, hk2]
    · rw [ite_eq_right_iff.mpr fun hp ↦ (hadj hp).elim,
        ite_eq_right_iff.mpr fun hp ↦ (hadj hp).elim]
  rw [hzero, Finset.sum_congr rfl fun i _ ↦ hsucc i, ← add_assoc]

end DivisorAndSubstitution

/-! ### 2. Generalized-Join Structure and Exact Szeged Index of Cyclic Power Graphs -/

/-- Complete structural specification of the generalized-join decomposition of
`Group.powerGraph (Multiplicative (ZMod n))` for `2 ≤ n`: isomorphism to complete-clique
substitution over `Nat.divisorJoinBase n`, fiber sizes `n.totient + 1` and `(d i).totient`, strict
monotonicity of `d`, and the divisibility adjacency law for `i < j`. -/
theorem cyclicPowerGraphIsoSubst_spec {n : ℕ} (hn : 2 ≤ n) :
    (let D := n.nontrivialDivisors.card
    let d := n.nontrivialDivisors.orderEmbOfFin rfl
    Nonempty (powerGraph (Multiplicative (ZMod n)) ≃g
      (Nat.divisorJoinBase n).subst
        (fun k ↦ (⊤ : SimpleGraph (Fin (Nat.cyclicPowerFiberSize n k))))) ∧
      Nat.cyclicPowerFiberSize n 0 = n.totient + 1 ∧
      (∀ i : Fin D, Nat.cyclicPowerFiberSize n i.succ = (d i : ℕ).totient) ∧
      StrictMono d ∧
      (∀ i : Fin D, (Nat.divisorJoinBase n).Adj 0 i.succ) ∧
      (∀ i j : Fin D, i < j →
        ((Nat.divisorJoinBase n).Adj i.succ j.succ ↔ (d i : ℕ) ∣ d j))) :=
  ⟨⟨cyclicPowerGraphIsoSubst hn⟩, Nat.cyclicPowerFiberSize_zero n,
    Nat.cyclicPowerFiberSize_succ n, (n.nontrivialDivisors.orderEmbOfFin rfl).strictMono,
    Nat.divisorJoinBase_adj_zero_succ n, fun _ _ hij ↦ Nat.divisorJoinBase_adj_succ_succ_of_lt hij⟩

/-- **Szeged Index of the Power Graph of `Multiplicative (ZMod n)`**: for every `2 ≤ n`, exact
closed-form evaluation of `(Group.powerGraph (Multiplicative (ZMod n))).szegedIndex` in terms of
`ℓ = n.totient + 1` and the strictly increasing nontrivial proper divisors of `n`. -/
theorem szegedIndex_powerGraph_zmod {n : ℕ} (hn : 2 ≤ n) :
    (let D := n.nontrivialDivisors.card
    let d := n.nontrivialDivisors.orderEmbOfFin rfl
    let ℓ := n.totient + 1
    (powerGraph (Multiplicative (ZMod n))).szegedIndex =
      ℓ.choose 2 + (∑ i : Fin D, (d i : ℕ).totient.choose 2) +
        (∑ i : Fin D,
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ),
            (d k : ℕ).totient) + 1) * ℓ * (d i : ℕ).totient) +
        ∑ i : Fin D, ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦
            i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ),
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
                ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
                (Nat.divisorJoinBase n).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            (d i : ℕ).totient * (d j : ℕ).totient) := by
  dsimp only
  rw [(cyclicPowerGraphIsoSubst hn).symm.szegedIndex_eq,
    szegedIndex_divisorJoinBase_subst_top n (Nat.cyclicPowerFiberSize n)
      (Nat.cyclicPowerFiberSize_pos n)]
  simp only [Nat.cyclicPowerFiberSize_zero, Nat.cyclicPowerFiberSize_succ]

/-- **Szeged Index of the Power Graph of any Finite Cyclic Group**: for any finite cyclic group `G`
of order `n ≥ 2`, `(Group.powerGraph G).szegedIndex` equals the divisor-join totient formula. -/
theorem szegedIndex_powerGraph_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G] {n : ℕ}
    (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    (let D := n.nontrivialDivisors.card
    let d := n.nontrivialDivisors.orderEmbOfFin rfl
    let ℓ := n.totient + 1
    (powerGraph G).szegedIndex =
      ℓ.choose 2 + (∑ i : Fin D, (d i : ℕ).totient.choose 2) +
        (∑ i : Fin D,
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ),
            (d k : ℕ).totient) + 1) * ℓ * (d i : ℕ).totient) +
        ∑ i : Fin D, ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦
            i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ),
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
                ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
                (Nat.divisorJoinBase n).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            (d i : ℕ).totient * (d j : ℕ).totient) := by
  dsimp only
  rw [(powerGraphIsoSubstOfCardEq hcard hn).symm.szegedIndex_eq,
    ← (cyclicPowerGraphIsoSubst hn).symm.szegedIndex_eq]
  exact szegedIndex_powerGraph_zmod hn

/-- **Szeged Index of the Proper Power Graph of `Multiplicative (ZMod n)`**: for every `2 ≤ n`,
exact closed-form evaluation of `(Group.properPowerGraph (Multiplicative (ZMod n))).szegedIndex`
with generator clique size `n.totient`. -/
theorem szegedIndex_properPowerGraph_zmod {n : ℕ} (hn : 2 ≤ n) :
    (let D := n.nontrivialDivisors.card
    let d := n.nontrivialDivisors.orderEmbOfFin rfl
    (properPowerGraph (Multiplicative (ZMod n))).szegedIndex =
      n.totient.choose 2 + (∑ i : Fin D, (d i : ℕ).totient.choose 2) +
        (∑ i : Fin D,
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ),
            (d k : ℕ).totient) + 1) * n.totient * (d i : ℕ).totient) +
        ∑ i : Fin D, ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦
            i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ),
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
                ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
                (Nat.divisorJoinBase n).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            (d i : ℕ).totient * (d j : ℕ).totient) := by
  dsimp only
  rw [(properCyclicPowerGraphIsoSubst hn).symm.szegedIndex_eq,
    szegedIndex_divisorJoinBase_subst_top n (Nat.properCyclicPowerFiberSize n)
      (Nat.properCyclicPowerFiberSize_pos (by omega))]
  simp only [Nat.properCyclicPowerFiberSize_zero, Nat.properCyclicPowerFiberSize_succ]

/-- **Szeged Index of the Proper Power Graph of any Finite Cyclic Group** of order `n ≥ 2`. -/
theorem szegedIndex_properPowerGraph_isCyclic {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {n : ℕ} (hcard : Nat.card G = n) (hn : 2 ≤ n) :
    (let D := n.nontrivialDivisors.card
    let d := n.nontrivialDivisors.orderEmbOfFin rfl
    (properPowerGraph G).szegedIndex =
      n.totient.choose 2 + (∑ i : Fin D, (d i : ℕ).totient.choose 2) +
        (∑ i : Fin D,
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ),
            (d k : ℕ).totient) + 1) * n.totient * (d i : ℕ).totient) +
        ∑ i : Fin D, ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦
            i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ),
          ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
                ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
                (Nat.divisorJoinBase n).Adj k.succ j.succ), (d k : ℕ).totient) + 1) *
            (d i : ℕ).totient * (d j : ℕ).totient) := by
  dsimp only
  rw [(properPowerGraphIsoSubstOfCardEq hcard hn).symm.szegedIndex_eq,
    ← (properCyclicPowerGraphIsoSubst hn).symm.szegedIndex_eq]
  exact szegedIndex_properPowerGraph_zmod hn

/-! ### 3. Line-351 Formula Comparison, Antichain Characterization, and `n = 8` Separation -/

/-- Comparison formula in which the third summation uses `(n - ℓ - (d i).totient + 1) *
(d i).totient * ℓ` (summing `(d k).totient` over all `k ≠ i`) in place of summing only over
nontrivial proper divisors non-adjacent to `d i`. -/
@[expose] def cyclicPowerPaperStmtFormula (n : ℕ) : ℕ :=
  (n.totient + 1).choose 2 +
    (∑ i : Fin n.nontrivialDivisors.card,
      (n.nontrivialDivisors.orderEmbOfFin rfl i).totient.choose 2) +
    (∑ i : Fin n.nontrivialDivisors.card,
      (n - (n.totient + 1) - (n.nontrivialDivisors.orderEmbOfFin rfl i).totient + 1) *
        (n.nontrivialDivisors.orderEmbOfFin rfl i).totient * (n.totient + 1)) +
    ∑ i : Fin n.nontrivialDivisors.card,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n.nontrivialDivisors.card ↦
          i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ),
        ((∑ k ∈ Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
            (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ),
          (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) + 1) *
          ((∑ k ∈ Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
            ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
              (Nat.divisorJoinBase n).Adj k.succ j.succ),
          (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) + 1) *
          (n.nontrivialDivisors.orderEmbOfFin rfl i).totient *
          (n.nontrivialDivisors.orderEmbOfFin rfl j).totient

/-- Definitional unfolding of `cyclicPowerPaperStmtFormula`. -/
theorem cyclicPowerPaperStmtFormula_def (n : ℕ) :
    cyclicPowerPaperStmtFormula n =
      (n.totient + 1).choose 2 +
        (∑ i : Fin n.nontrivialDivisors.card,
          (n.nontrivialDivisors.orderEmbOfFin rfl i).totient.choose 2) +
        (∑ i : Fin n.nontrivialDivisors.card,
          (n - (n.totient + 1) - (n.nontrivialDivisors.orderEmbOfFin rfl i).totient + 1) *
            (n.nontrivialDivisors.orderEmbOfFin rfl i).totient * (n.totient + 1)) +
        ∑ i : Fin n.nontrivialDivisors.card,
          ∑ j ∈ Finset.univ.filter (fun j : Fin n.nontrivialDivisors.card ↦
              i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ),
            ((∑ k ∈ Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
                (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
                  ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ),
              (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) + 1) *
              ((∑ k ∈ Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
                ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
                  (Nat.divisorJoinBase n).Adj k.succ j.succ),
              (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) + 1) *
              (n.nontrivialDivisors.orderEmbOfFin rfl i).totient *
              (n.nontrivialDivisors.orderEmbOfFin rfl j).totient := rfl

private lemma sum_erase_totient_eq_sub {n : ℕ} (hn : 2 ≤ n)
    (i : Fin n.nontrivialDivisors.card) :
    (∑ k ∈ Finset.univ.erase i, (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) =
      n - (n.totient + 1) - (n.nontrivialDivisors.orderEmbOfFin rfl i).totient := by
  have htot : (∑ k : Fin n.nontrivialDivisors.card,
      (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) = n - (n.totient + 1) := by
    rw [sum_orderEmbOfFin n.nontrivialDivisors Nat.totient,
      sum_totient_nontrivialDivisors hn]
  have hadd := Finset.add_sum_erase Finset.univ
    (fun k ↦ (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) (Finset.mem_univ i)
  omega

private lemma filter_compl_adj_subset_erase (n : ℕ) (i : Fin n.nontrivialDivisors.card) :
    Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
      ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ) ⊆ Finset.univ.erase i := by
  intro k hk
  have hkc := (Finset.mem_filter.mp hk).2
  rw [SimpleGraph.compl_adj, Fin.succ_inj.ne] at hkc
  exact Finset.mem_erase.mpr ⟨hkc.1, Finset.mem_univ k⟩

private lemma totient_orderEmb_pos (n : ℕ) (i : Fin n.nontrivialDivisors.card) :
    0 < (n.nontrivialDivisors.orderEmbOfFin rfl i).totient :=
  Nat.totient_pos.mpr (lt_trans zero_lt_one
    (Nat.mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl i)).2.1)

/-- For every `2 ≤ n`, `(Group.powerGraph (Multiplicative (ZMod n))).szegedIndex` is bounded above
by `cyclicPowerPaperStmtFormula n`. -/
theorem szegedIndex_powerGraph_zmod_le_paperStmtFormula {n : ℕ} (hn : 2 ≤ n) :
    (powerGraph (Multiplicative (ZMod n))).szegedIndex ≤ cyclicPowerPaperStmtFormula n := by
  rw [szegedIndex_powerGraph_zmod hn, cyclicPowerPaperStmtFormula_def]
  refine Nat.add_le_add_right (Nat.add_le_add_left ?_ _) _
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← sum_erase_totient_eq_sub hn i]
  have hle : (∑ k ∈ Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
      ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ),
        (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) ≤
      ∑ k ∈ Finset.univ.erase i,
        (n.nontrivialDivisors.orderEmbOfFin rfl k).totient :=
    Finset.sum_le_sum_of_subset (filter_compl_adj_subset_erase n i)
  have hcomm : ∀ a b c : ℕ, (a + 1) * b * c = (a + 1) * c * b := fun a b c ↦ by ring
  rw [hcomm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hle 1))

/-- For `2 ≤ n`, `(Group.powerGraph (Multiplicative (ZMod n))).szegedIndex` equals
`cyclicPowerPaperStmtFormula n` if and only if no two distinct nontrivial proper divisors of
`n` divide one another. -/
theorem szegedIndex_powerGraph_zmod_eq_paperStmtFormula_iff {n : ℕ} (hn : 2 ≤ n) :
    (powerGraph (Multiplicative (ZMod n))).szegedIndex = cyclicPowerPaperStmtFormula n ↔
      ∀ d₁ ∈ n.nontrivialDivisors, ∀ d₂ ∈ n.nontrivialDivisors, d₁ ≠ d₂ → ¬ (d₁ ∣ d₂) := by
  rw [szegedIndex_powerGraph_zmod hn, cyclicPowerPaperStmtFormula_def]
  set D := n.nontrivialDivisors.card
  set d := n.nontrivialDivisors.orderEmbOfFin rfl
  set ℓ := n.totient + 1
  have hcancel : ∀ a b₁ b₂ c : ℕ, a + b₁ + c = a + b₂ + c ↔ b₁ = b₂ := by intro; omega
  rw [hcancel]
  have hterm_le : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      ((∑ k ∈ Finset.univ.filter (fun k : Fin D ↦
          ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ), (d k).totient) + 1) *
        ℓ * (d i).totient ≤
      (n - ℓ - (d i).totient + 1) * (d i).totient * ℓ := fun i _ ↦ by
    rw [show n - ℓ - (d i).totient = ∑ k ∈ Finset.univ.erase i, (d k).totient from
      (sum_erase_totient_eq_sub hn i).symm]
    have hle := Finset.sum_le_sum_of_subset (f := fun k : Fin D ↦ (d k).totient)
      (filter_compl_adj_subset_erase n i)
    have hcomm : ∀ a b c : ℕ, (a + 1) * b * c = (a + 1) * c * b := fun a b c ↦ by ring
    rw [hcomm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_right hle 1))
  rw [Finset.sum_eq_sum_iff_of_le hterm_le]
  constructor
  · intro hall d₁ hd₁ d₂ hd₂ hne hdvd
    have hm₁ : d₁ ∈ Set.range d := by rw [Finset.range_orderEmbOfFin _ rfl]; exact hd₁
    have hm₂ : d₂ ∈ Set.range d := by rw [Finset.range_orderEmbOfFin _ rfl]; exact hd₂
    obtain ⟨k, rfl⟩ := hm₁
    obtain ⟨i, rfl⟩ := hm₂
    have hki : k ≠ i := fun h ↦ hne (congrArg d h)
    have heq_i := hall i (Finset.mem_univ i)
    rw [show n - ℓ - (d i).totient = ∑ m ∈ Finset.univ.erase i, (d m).totient from
      (sum_erase_totient_eq_sub hn i).symm] at heq_i
    have hpos_prod : 0 < ℓ * (d i).totient :=
      Nat.mul_pos (Nat.succ_pos _) (totient_orderEmb_pos n i)
    have hsum_eq : (∑ m ∈ Finset.univ.filter (fun m : Fin D ↦
        ((Nat.divisorJoinBase n)ᶜ).Adj m.succ i.succ), (d m).totient) =
        ∑ m ∈ Finset.univ.erase i, (d m).totient := by
      have hmul : (((∑ m ∈ Finset.univ.filter (fun m : Fin D ↦
          ((Nat.divisorJoinBase n)ᶜ).Adj m.succ i.succ), (d m).totient) + 1) *
          (ℓ * (d i).totient)) =
          ((∑ m ∈ Finset.univ.erase i, (d m).totient) + 1) * (ℓ * (d i).totient) := by
        linarith
      have hadd_eq := Nat.mul_right_cancel hpos_prod hmul
      omega
    have hsdiff := Finset.sum_sdiff (f := fun m : Fin D ↦ (d m).totient)
      (filter_compl_adj_subset_erase n i)
    have hsdiff_zero : (∑ m ∈ Finset.univ.erase i \ Finset.univ.filter (fun m : Fin D ↦
        ((Nat.divisorJoinBase n)ᶜ).Adj m.succ i.succ), (d m).totient) = 0 := by
      change (∑ m ∈ Finset.univ.erase i \ Finset.univ.filter (fun m : Fin D ↦
          ((Nat.divisorJoinBase n)ᶜ).Adj m.succ i.succ), (d m).totient) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin D ↦
            ((Nat.divisorJoinBase n)ᶜ).Adj m.succ i.succ), (d m).totient =
          ∑ m ∈ Finset.univ.erase i, (d m).totient at hsdiff
      omega
    have hk_not : ¬ ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ := by
      rw [SimpleGraph.compl_adj, Nat.divisorJoinBase_adj_succ_succ]
      exact fun h ↦ h.2 ⟨hki, Or.inl hdvd⟩
    have hk_mem : k ∈ Finset.univ.erase i \ Finset.univ.filter (fun m : Fin D ↦
        ((Nat.divisorJoinBase n)ᶜ).Adj m.succ i.succ) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩,
        fun h ↦ hk_not (Finset.mem_filter.mp h).2⟩
    have hk_zero : (d k).totient = 0 :=
      (Finset.sum_eq_zero_iff.mp hsdiff_zero) k hk_mem
    exact (totient_orderEmb_pos n k).ne' hk_zero
  · intro hanti i _
    rw [show n - ℓ - (d i).totient = ∑ m ∈ Finset.univ.erase i, (d m).totient from
      (sum_erase_totient_eq_sub hn i).symm]
    have hfilt_eq : Finset.univ.filter (fun k : Fin D ↦
        ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ) = Finset.univ.erase i := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.compl_adj,
        Fin.succ_inj.ne, Nat.divisorJoinBase_adj_succ_succ, Finset.mem_erase, and_true]
      refine ⟨fun h ↦ h.1, fun hki ↦ ⟨hki, fun ⟨_, hdvd⟩ ↦ ?_⟩⟩
      have hk_mem := Finset.orderEmbOfFin_mem n.nontrivialDivisors rfl k
      have hi_mem := Finset.orderEmbOfFin_mem n.nontrivialDivisors rfl i
      have hne_val : d k ≠ d i := d.injective.ne hki
      exact hdvd.elim (hanti _ hk_mem _ hi_mem hne_val)
        (hanti _ hi_mem _ hk_mem hne_val.symm)
    rw [hfilt_eq]
    ring

/-! ### 4. Specializations: Prime Powers, Semiprimes, and `p * q ^ 2` -/

/-- For any prime `p` and exponent `m : ℕ`, `(Group.powerGraph (Multiplicative (ZMod (p ^ m))))` is
complete and has Szeged index `(p ^ m).choose 2`. -/
theorem szegedIndex_powerGraph_zmod_prime_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (powerGraph (Multiplicative (ZMod (p ^ m)))).szegedIndex = (p ^ m).choose 2 := by
  have hpos : 0 < p ^ m := pow_pos hp.pos m
  have : NeZero (p ^ m) := ⟨hpos.ne'⟩
  have : Finite (Multiplicative (ZMod (p ^ m))) :=
    Finite.of_equiv (ZMod (p ^ m)) Multiplicative.ofAdd
  have hcyc : IsCyclic (Multiplicative (ZMod (p ^ m))) :=
    isAddCyclic_additive_iff.mp (ZMod.instIsAddCyclic (p ^ m))
  have hcard : Nat.card (Multiplicative (ZMod (p ^ m))) = p ^ m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have htop : powerGraph (Multiplicative (ZMod (p ^ m))) = ⊤ := by
    rw [powerGraph_eq_top_iff]
    refine ⟨hcyc, ?_⟩
    rcases eq_or_ne m 0 with rfl | hm
    · left
      rw [pow_zero]
      exact Equiv.subsingleton Multiplicative.toAdd
    · right
      rw [hcard]
      exact hp.isPrimePow.pow hm
  rw [htop, SimpleGraph.szegedIndex_top, hcard]

private lemma add_le_two_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    p + q ≤ 2 * p * q := by have := hp.two_le; have := hq.two_le; nlinarith

private def divAdj (a b : ℕ) : Prop := a ≠ b ∧ (a ∣ b ∨ b ∣ a)

private instance instDecidableRelDivAdj : DecidableRel divAdj :=
  fun _ _ ↦ instDecidableAnd

private def divCompl (a b : ℕ) : Prop := a ≠ b ∧ ¬ (a ∣ b ∨ b ∣ a)

private instance instDecidableRelDivCompl : DecidableRel divCompl :=
  fun _ _ ↦ instDecidableAnd

private lemma fourth_sum_eq_sum_nontrivialDivisors (n : ℕ) :
    (∑ i : Fin n.nontrivialDivisors.card,
      ∑ j ∈ Finset.univ.filter (fun j : Fin n.nontrivialDivisors.card ↦
          i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ),
        ((∑ k ∈ Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
            (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
              ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ),
          (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) + 1) *
          ((∑ k ∈ Finset.univ.filter (fun k : Fin n.nontrivialDivisors.card ↦
            ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
              (Nat.divisorJoinBase n).Adj k.succ j.succ),
          (n.nontrivialDivisors.orderEmbOfFin rfl k).totient) + 1) *
          (n.nontrivialDivisors.orderEmbOfFin rfl i).totient *
          (n.nontrivialDivisors.orderEmbOfFin rfl j).totient) =
    ∑ x ∈ n.nontrivialDivisors, ∑ y ∈ n.nontrivialDivisors.filter (fun y ↦ x ≠ y ∧ x ∣ y),
      ((∑ z ∈ n.nontrivialDivisors.filter (fun z ↦ divAdj z x ∧ divCompl z y), z.totient) + 1) *
        ((∑ z ∈ n.nontrivialDivisors.filter (fun z ↦ divCompl z x ∧ divAdj z y), z.totient) + 1) *
        x.totient * y.totient := by
  set S := n.nontrivialDivisors
  set d := S.orderEmbOfFin rfl
  have hadj_iff : ∀ a b : Fin S.card,
      (Nat.divisorJoinBase n).Adj a.succ b.succ ↔ divAdj (d a) (d b) := fun a b ↦ by
    rw [Nat.divisorJoinBase_adj_succ_succ, divAdj, ne_eq, ← d.injective.eq_iff]
  have hcompl_iff : ∀ a b : Fin S.card,
      ((Nat.divisorJoinBase n)ᶜ).Adj a.succ b.succ ↔ divCompl (d a) (d b) := fun a b ↦ by
    rw [SimpleGraph.compl_adj, Fin.succ_inj.ne, hadj_iff, divCompl, divAdj,
      ne_eq, ← d.injective.eq_iff]
    tauto
  have hlt_adj_iff : ∀ a b : Fin S.card,
      (a < b ∧ (Nat.divisorJoinBase n).Adj a.succ b.succ) ↔
        d a ≠ d b ∧ d a ∣ d b := fun a b ↦ by
    constructor
    · rintro ⟨hab, hadj⟩
      exact ⟨d.injective.ne hab.ne, (Nat.divisorJoinBase_adj_succ_succ_of_lt hab).mp hadj⟩
    · rintro ⟨hne, hdvd⟩
      have hb_pos : 0 < d b :=
        lt_trans zero_lt_one (Nat.mem_nontrivialDivisors.mp (Finset.orderEmbOfFin_mem _ rfl b)).2.1
      have hlt_val : d a < d b := lt_of_le_of_ne (Nat.le_of_dvd hb_pos hdvd) hne
      have hab : a < b := d.lt_iff_lt.mp hlt_val
      exact ⟨hab, (Nat.divisorJoinBase_adj_succ_succ_of_lt hab).mpr hdvd⟩
  have hfilt_sum : ∀ P : ℕ → Prop, [DecidablePred P] →
      (∑ k ∈ Finset.univ.filter (fun k : Fin S.card ↦ P (d k)), (d k).totient) =
        ∑ z ∈ S.filter P, z.totient := fun P _ ↦ by
    rw [Finset.sum_filter, Finset.sum_filter,
      ← sum_orderEmbOfFin S (fun z ↦ if P z then z.totient else 0)]
  trans ∑ i : Fin S.card, ∑ y ∈ S.filter (fun y ↦ d i ≠ y ∧ d i ∣ y),
      ((∑ z ∈ S.filter (fun z ↦ divAdj z (d i) ∧ divCompl z y), z.totient) + 1) *
        ((∑ z ∈ S.filter (fun z ↦ divCompl z (d i) ∧ divAdj z y), z.totient) + 1) *
        (d i).totient * y.totient
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [Finset.sum_filter]
    conv_rhs => rw [Finset.sum_filter, ← sum_orderEmbOfFin S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : d i ≠ d j ∧ d i ∣ d j
    · have hl : i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ := (hlt_adj_iff i j).mpr h
      have hr : d i ≠ S.orderEmbOfFin rfl j ∧ d i ∣ S.orderEmbOfFin rfl j := h
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hl).elim, ite_eq_left_iff.mpr fun hn ↦ (hn hr).elim]
      have h1 : (∑ k ∈ Finset.univ.filter (fun k : Fin S.card ↦
          (Nat.divisorJoinBase n).Adj k.succ i.succ ∧
            ((Nat.divisorJoinBase n)ᶜ).Adj k.succ j.succ), (d k).totient) =
          ∑ z ∈ S.filter (fun z ↦ divAdj z (d i) ∧ divCompl z (d j)), z.totient := by
        simp_rw [hadj_iff, hcompl_iff]
        exact hfilt_sum (fun z ↦ divAdj z (d i) ∧ divCompl z (d j))
      have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin S.card ↦
          ((Nat.divisorJoinBase n)ᶜ).Adj k.succ i.succ ∧
            (Nat.divisorJoinBase n).Adj k.succ j.succ), (d k).totient) =
          ∑ z ∈ S.filter (fun z ↦ divCompl z (d i) ∧ divAdj z (d j)), z.totient := by
        simp_rw [hadj_iff, hcompl_iff]
        exact hfilt_sum (fun z ↦ divCompl z (d i) ∧ divAdj z (d j))
      rw [h1, h2]
    · have hl : ¬ (i < j ∧ (Nat.divisorJoinBase n).Adj i.succ j.succ) :=
        fun hp ↦ h ((hlt_adj_iff i j).mp hp)
      have hr : ¬ (d i ≠ S.orderEmbOfFin rfl j ∧ d i ∣ S.orderEmbOfFin rfl j) := h
      rw [ite_eq_right_iff.mpr fun hp ↦ (hl hp).elim, ite_eq_right_iff.mpr fun hp ↦ (hr hp).elim]
  · exact sum_orderEmbOfFin S (fun x ↦ ∑ y ∈ S.filter (fun y ↦ x ≠ y ∧ x ∣ y),
      ((∑ z ∈ S.filter (fun z ↦ divAdj z x ∧ divCompl z y), z.totient) + 1) *
        ((∑ z ∈ S.filter (fun z ↦ divCompl z x ∧ divAdj z y), z.totient) + 1) *
        x.totient * y.totient)

private lemma szegedIndex_powerGraph_zmod_eq_sum_nontrivialDivisors {n : ℕ} (hn : 2 ≤ n) :
    (let S := n.nontrivialDivisors
    let ℓ := n.totient + 1
    (powerGraph (Multiplicative (ZMod n))).szegedIndex =
      ℓ.choose 2 + (∑ x ∈ S, x.totient.choose 2) +
        (∑ x ∈ S, ((∑ z ∈ S.filter (fun z ↦ divCompl z x), z.totient) + 1) * ℓ * x.totient) +
        ∑ x ∈ S, ∑ y ∈ S.filter (fun y ↦ x ≠ y ∧ x ∣ y),
          ((∑ z ∈ S.filter (fun z ↦ divAdj z x ∧ divCompl z y), z.totient) + 1) *
            ((∑ z ∈ S.filter (fun z ↦ divCompl z x ∧ divAdj z y), z.totient) + 1) *
            x.totient * y.totient) := by
  rw [szegedIndex_powerGraph_zmod hn]
  dsimp only
  rw [fourth_sum_eq_sum_nontrivialDivisors n]
  congr 1; congr 1
  · congr 1
    exact sum_orderEmbOfFin n.nontrivialDivisors (fun x ↦ x.totient.choose 2)
  · set S := n.nontrivialDivisors
    set d := S.orderEmbOfFin rfl
    have hcompl_iff : ∀ a b : Fin S.card,
        ((Nat.divisorJoinBase n)ᶜ).Adj a.succ b.succ ↔ divCompl (d a) (d b) := fun a b ↦ by
      rw [SimpleGraph.compl_adj, Fin.succ_inj.ne, Nat.divisorJoinBase_adj_succ_succ,
        divCompl, ne_eq, ← d.injective.eq_iff]; tauto
    trans ∑ i : Fin S.card,
        ((∑ z ∈ S.filter (fun z ↦ divCompl z (d i)), z.totient) + 1) *
          (n.totient + 1) * (d i).totient
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [hcompl_iff]
      rw [Finset.sum_filter, Finset.sum_filter,
        ← sum_orderEmbOfFin S (fun z ↦ if divCompl z (d i) then z.totient else 0)]
    · exact sum_orderEmbOfFin S (fun x ↦
        ((∑ z ∈ S.filter (fun z ↦ divCompl z x), z.totient) + 1) * (n.totient + 1) * x.totient)

/-- Evaluation at `n = 8`: `(Group.powerGraph (Multiplicative (ZMod 8))).szegedIndex = 28`. -/
theorem szegedIndex_powerGraph_zmod_eight :
    (powerGraph (Multiplicative (ZMod 8))).szegedIndex = 28 := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl, szegedIndex_powerGraph_zmod_prime_pow Nat.prime_two 3]; decide

/-- Concrete evaluation at `n = 8`: `cyclicPowerPaperStmtFormula 8 = 48`. -/
theorem cyclicPowerPaperStmtFormula_eight : cyclicPowerPaperStmtFormula 8 = 48 := by
  have h8 : (8 : ℕ).nontrivialDivisors = {2, 4} := by decide
  rw [cyclicPowerPaperStmtFormula_def, fourth_sum_eq_sum_nontrivialDivisors 8,
    sum_orderEmbOfFin (8 : ℕ).nontrivialDivisors (fun x ↦ x.totient.choose 2),
    sum_orderEmbOfFin (8 : ℕ).nontrivialDivisors
      (fun x ↦ (8 - ((8 : ℕ).totient + 1) - x.totient + 1) * x.totient * ((8 : ℕ).totient + 1)),
    h8]; decide

/-- Counterexample at `n = 8` (`2 < 8`): the Szeged index of the power graph of `ZMod 8` (`28`)
strictly differs from `cyclicPowerPaperStmtFormula 8` (`48`). -/
theorem szegedIndex_powerGraph_zmod_eight_ne_paperStmtFormula :
    (powerGraph (Multiplicative (ZMod 8))).szegedIndex ≠ cyclicPowerPaperStmtFormula 8 := by
  rw [szegedIndex_powerGraph_zmod_eight, cyclicPowerPaperStmtFormula_eight]; decide

/-- Formal disproof of the unguarded universal line-351 formula across `n > 2`: not every `n > 2`
satisfies
`(Group.powerGraph (Multiplicative (ZMod n))).szegedIndex = cyclicPowerPaperStmtFormula n`. -/
theorem not_forall_szegedIndex_powerGraph_zmod_eq_paperStmtFormula :
    ¬ ∀ n : ℕ, 2 < n →
      (powerGraph (Multiplicative (ZMod n))).szegedIndex = cyclicPowerPaperStmtFormula n :=
  fun hall ↦ szegedIndex_powerGraph_zmod_eight_ne_paperStmtFormula (hall 8 (by decide))

/-- **Szeged Index of the Power Graph of `Multiplicative (ZMod (p * q))`** for distinct primes
`p ≠ q` (symmetric in `p` and `q`, strictly generalizing `p < q`). -/
theorem szegedIndex_powerGraph_zmod_mul_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (let ℓ := (p * q).totient + 1
    (powerGraph (Multiplicative (ZMod (p * q)))).szegedIndex =
      ℓ * (ℓ - 1) / 2 + (p - 1) * (p - 2) / 2 + (q - 1) * (q - 2) / 2 +
        ℓ * (2 * p * q - (p + q))) := by
  dsimp only
  let ℓ := (p * q).totient + 1
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hn2 : 2 ≤ p * q := by nlinarith
  have hnpq : ¬ (p ∣ q) := fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  have hnqp : ¬ (q ∣ p) := fun h ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp h)
  rw [szegedIndex_powerGraph_zmod_eq_sum_nontrivialDivisors hn2,
    nontrivialDivisors_mul_primes hp hq]
  simp_rw [Finset.sum_filter, Finset.sum_pair hpq]
  simp only [divCompl, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
    hpq, hpq.symm, hnpq, hnqp, or_self, not_false_eq_true, and_self, zero_add, add_zero,
    Nat.totient_prime hp, Nat.totient_prime hq, Nat.choose_two_right, Nat.sub_sub]
  have hmid : (q - 1 + 1) * ℓ * (p - 1) + (p - 1 + 1) * ℓ * (q - 1) =
      ℓ * (2 * p * q - (p + q)) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hsub : q * (p - 1) + p * (q - 1) = 2 * p * q - (p + q) := by
      zify [show 1 ≤ p by omega, show 1 ≤ q by omega, add_le_two_mul_primes hp hq]; ring
    calc q * ℓ * (p - 1) + p * ℓ * (q - 1)
        = ℓ * (q * (p - 1) + p * (q - 1)) := by ring
      _ = ℓ * (2 * p * q - (p + q)) := by rw [hsub]
  change ℓ * (ℓ - 1) / 2 + ((p - 1) * (p - 2) / 2 + (q - 1) * (q - 2) / 2) +
      ((q - 1 + 1) * ℓ * (p - 1) + (p - 1 + 1) * ℓ * (q - 1)) = _
  rw [hmid, ← add_assoc]

/-- Rational-cast form of `szegedIndex_powerGraph_zmod_mul_primes` for distinct primes
`p ≠ q`, expressing the Szeged index over `ℚ` with exact rational division and subtraction. -/
theorem szegedIndex_powerGraph_zmod_mul_primes_cast_rat {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (let ℓ := (p * q).totient + 1
    ((powerGraph (Multiplicative (ZMod (p * q)))).szegedIndex : ℚ) =
      (ℓ : ℚ) * ((ℓ : ℚ) - 1) / 2 + ((p : ℚ) - 1) * ((p : ℚ) - 2) / 2 +
        ((q : ℚ) - 1) * ((q : ℚ) - 2) / 2 +
        (ℓ : ℚ) * (2 * (p : ℚ) * (q : ℚ) - ((p : ℚ) + (q : ℚ)))) := by
  dsimp only
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hbase := szegedIndex_powerGraph_zmod_mul_primes hp hq hpq
  dsimp only at hbase
  set ℓ := (p * q).totient + 1
  have h2 : 2 * (powerGraph (Multiplicative (ZMod (p * q)))).szegedIndex =
      ℓ * (ℓ - 1) + (p - 1) * (p - 2) + (q - 1) * (q - 2) + 2 * (ℓ * (2 * p * q - (p + q))) := by
    rw [hbase]
    have hd1 : 2 * (ℓ * (ℓ - 1) / 2) = ℓ * (ℓ - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
    have hd2 : 2 * ((p - 1) * (p - 2) / 2) = (p - 1) * (p - 2) :=
      Nat.mul_div_cancel' (by simpa [Nat.sub_sub] using (Nat.even_mul_pred_self (p - 1)).two_dvd)
    have hd3 : 2 * ((q - 1) * (q - 2) / 2) = (q - 1) * (q - 2) :=
      Nat.mul_div_cancel' (by simpa [Nat.sub_sub] using (Nat.even_mul_pred_self (q - 1)).two_dvd)
    omega
  have h2q : ((2 * (powerGraph (Multiplicative (ZMod (p * q)))).szegedIndex : ℕ) : ℚ) =
      ((ℓ * (ℓ - 1) + (p - 1) * (p - 2) + (q - 1) * (q - 2) +
        2 * (ℓ * (2 * p * q - (p + q))) : ℕ) : ℚ) := congrArg Nat.cast h2
  push_cast at h2q
  rw [Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_sub hp2, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub hq2,
    Nat.cast_sub (add_le_two_mul_primes hp hq)] at h2q
  push_cast at h2q
  linarith

/-- **Szeged Index of the Power Graph of `Multiplicative (ZMod (p * q ^ 2))`** for distinct primes
`p ≠ q`, stated over `ℤ` so the alternating degree-`6` polynomial requires no sign hypotheses. -/
theorem szegedIndex_powerGraph_zmod_prime_mul_prime_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    (let ℓ := (p * q ^ 2).totient + 1
    ((powerGraph (Multiplicative (ZMod (p * q ^ 2)))).szegedIndex : ℤ) =
      (ℓ.choose 2 : ℤ) + (p.totient.choose 2 : ℤ) + (q.totient.choose 2 : ℤ) +
        ((q ^ 2).totient.choose 2 : ℤ) + ((p * q).totient.choose 2 : ℤ) +
        (ℓ : ℤ) * (2 * (p : ℤ) * q ^ 3 - 2 * p * q ^ 2 + 3 * p * q - 2 * p -
          2 * q ^ 3 + 3 * q ^ 2 - 3 * q + 1) +
        ((p : ℤ) ^ 2 * q ^ 4 - 3 * p ^ 2 * q ^ 3 + 5 * p ^ 2 * q ^ 2 - 4 * p ^ 2 * q +
          p ^ 2 - 3 * p * q ^ 2 + 4 * p * q - p - q ^ 4 + 4 * q ^ 3 - 4 * q ^ 2 + q)) := by
  dsimp only
  let ℓ := (p * q ^ 2).totient + 1
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hn2 : 2 ≤ p * q ^ 2 := by nlinarith
  have hp_ne_q2 : p ≠ q ^ 2 := fun h ↦
    hpq ((hp.dvd_iff_eq hq.ne_one).mp ⟨q, by rw [h]; ring⟩)
  have hp_ne_pq : p ≠ p * q := by nlinarith
  have hq_ne_q2 : q ≠ q ^ 2 := by nlinarith
  have hq_ne_pq : q ≠ p * q := by nlinarith
  have hq2_ne_pq : q ^ 2 ≠ p * q := fun h ↦
    hpq (mul_right_cancel₀ hq.ne_zero (by simpa [sq] using h.symm))
  have hnd_pq : ¬ (p ∣ q) := fun h ↦ hpq ((hq.dvd_iff_eq hp.ne_one).mp h).symm
  have hnd_qp : ¬ (q ∣ p) := fun h ↦ hpq ((hp.dvd_iff_eq hq.ne_one).mp h)
  have hnd_pq2 : ¬ (p ∣ q ^ 2) := fun h ↦ hnd_pq (hp.dvd_of_dvd_pow h)
  have hnd_q2p : ¬ (q ^ 2 ∣ p) := fun ⟨k, hk⟩ ↦ hnd_qp ⟨q * k, by rw [hk]; ring⟩
  have hnd_q2q : ¬ (q ^ 2 ∣ q) := fun h ↦ by have := Nat.le_of_dvd hq.pos h; nlinarith
  have hnd_pqp : ¬ (p * q ∣ p) := fun h ↦ by have := Nat.le_of_dvd hp.pos h; nlinarith
  have hnd_pqq : ¬ (p * q ∣ q) := fun h ↦ by have := Nat.le_of_dvd hq.pos h; nlinarith
  have hnd_q2_pq : ¬ (q ^ 2 ∣ p * q) := fun ⟨k, hk⟩ ↦
    hnd_qp ⟨k, (mul_right_cancel₀ hq.ne_zero (by rw [hk]; ring)).symm⟩
  have hnd_pq_q2 : ¬ (p * q ∣ q ^ 2) := fun ⟨k, hk⟩ ↦
    hnd_pq ⟨k, mul_right_cancel₀ hq.ne_zero (by calc
      q * q = q ^ 2 := (sq q).symm
      _ = p * q * k := hk
      _ = p * k * q := by ring)⟩
  have hd_p_pq : p ∣ p * q := dvd_mul_right p q
  have hd_q_q2 : q ∣ q ^ 2 := ⟨q, by ring⟩
  have hd_q_pq : q ∣ p * q := dvd_mul_left q p
  have hsum4 : ∀ f : ℕ → ℕ,
      (∑ x ∈ ({p, q, q ^ 2, p * q} : Finset ℕ), f x) =
        f p + f q + f (q ^ 2) + f (p * q) := fun f ↦ by
    rw [Finset.sum_insert (by simp [hpq, hp_ne_q2, hp_ne_pq]),
      Finset.sum_insert (by simp [hq_ne_q2, hq_ne_pq]),
      Finset.sum_insert (by simp [hq2_ne_pq]),
      Finset.sum_singleton]
    ac_rfl
  rw [szegedIndex_powerGraph_zmod_eq_sum_nontrivialDivisors hn2,
    nontrivialDivisors_prime_mul_prime_sq hp hq]
  simp_rw [Finset.sum_filter, hsum4]
  simp only [divAdj, divCompl, ne_eq, not_true_eq_false, ↓reduceIte,
    hpq, hpq.symm, hp_ne_q2, hp_ne_q2.symm, hp_ne_pq, hp_ne_pq.symm,
    hq_ne_q2, hq_ne_q2.symm, hq_ne_pq, hq_ne_pq.symm, hq2_ne_pq, hq2_ne_pq.symm,
    hnd_pq, hnd_qp, hnd_pq2, hnd_q2p, hnd_q2q, hnd_pqp, hnd_pqq, hnd_q2_pq, hnd_pq_q2,
    hd_p_pq, hd_q_q2, hd_q_pq, dvd_rfl, or_true, or_false,
    not_false_eq_true, and_true, and_false, add_zero, zero_add]
  have htot_p : (p.totient : ℤ) = (p : ℤ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub (by omega), Nat.cast_one]
  have htot_q : (q.totient : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.totient_prime hq, Nat.cast_sub (by omega), Nat.cast_one]
  have htot_q2 : ((q ^ 2).totient : ℤ) = (q : ℤ) * ((q : ℤ) - 1) := by
    have hq2t : (q ^ 2).totient = q * (q - 1) := by
      simpa using Nat.totient_prime_pow hq (by decide : 0 < 2)
    rw [hq2t, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have htot_pq : ((p * q).totient : ℤ) = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    rw [Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq), Nat.cast_mul, htot_p, htot_q]
  push_cast
  rw [htot_p, htot_q, htot_q2, htot_pq]
  ring

/-! ### 5. Concrete Benchmarks (`n = 6, 12, 18, 21`) -/

/-- Concrete benchmark: `(Group.powerGraph (Multiplicative (ZMod 6))).szegedIndex = 25`. -/
theorem szegedIndex_powerGraph_zmod_six :
    (powerGraph (Multiplicative (ZMod 6))).szegedIndex = 25 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl,
    szegedIndex_powerGraph_zmod_mul_primes Nat.prime_two Nat.prime_three (by decide)]; decide

/-- Concrete benchmark: `(Group.powerGraph (Multiplicative (ZMod 12))).szegedIndex = 180`. -/
theorem szegedIndex_powerGraph_zmod_twelve :
    (powerGraph (Multiplicative (ZMod 12))).szegedIndex = 180 := by
  have h := szegedIndex_powerGraph_zmod_prime_mul_prime_sq Nat.prime_three Nat.prime_two (by decide)
  rw [show 3 * 2 ^ 2 = 12 by decide] at h
  exact Int.ofNat.inj (h.trans (by decide))

/-- Concrete benchmark: `(Group.powerGraph (Multiplicative (ZMod 18))).szegedIndex = 493`. -/
theorem szegedIndex_powerGraph_zmod_eighteen :
    (powerGraph (Multiplicative (ZMod 18))).szegedIndex = 493 := by
  have h := szegedIndex_powerGraph_zmod_prime_mul_prime_sq Nat.prime_two Nat.prime_three (by decide)
  rw [show 2 * 3 ^ 2 = 18 by decide] at h
  exact Int.ofNat.inj (h.trans (by decide))

/-- Concrete benchmark (`n = 21`):
`(Group.powerGraph (Multiplicative (ZMod 21))).szegedIndex = 510`. -/
theorem szegedIndex_powerGraph_zmod_twentyOne :
    (powerGraph (Multiplicative (ZMod 21))).szegedIndex = 510 := by
  rw [show (21 : ℕ) = 3 * 7 by rfl,
    szegedIndex_powerGraph_zmod_mul_primes Nat.prime_three (by decide) (by decide)]; decide

/-- Standing-hypothesis non-vacuity witness (`n = 12`): `2 < 12`, `Group.powerGraph
(Multiplicative (ZMod 12))` is connected, `12` has `4` nontrivial proper divisors activating all
summands of `szegedIndex_powerGraph_zmod`, and its Szeged index equals `180`. -/
theorem cyclicPowerGraph_standing_hypotheses_nonvacuous :
    (2 : ℕ) < 12 ∧
      (powerGraph (Multiplicative (ZMod 12))).Connected ∧
      (12 : ℕ).nontrivialDivisors.card = 4 ∧
      (powerGraph (Multiplicative (ZMod 12))).szegedIndex = 180 :=
  ⟨by decide, connected_powerGraph _, by decide, szegedIndex_powerGraph_zmod_twelve⟩

end Papers.arxiv_2510_25686
