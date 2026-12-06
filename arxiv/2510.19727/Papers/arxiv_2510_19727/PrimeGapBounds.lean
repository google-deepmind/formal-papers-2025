module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie and Wouter van Doorn,
"Resolution of two conjectures by Erdős and Hall concerning separable numbers",
arXiv:2510.19727 (v1), https://arxiv.org/abs/2510.19727.
Original paper copyright (c) 2025-2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_19727.DivisorGrowth

import PaperLib.NumberTheory.Prime.ShortIntervalGaps
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.List.Prime
import Mathlib.Tactic.NormNum.Prime

/-!
# Short-Interval Prime Gaps and Prime-Factor Tower Bounds

This module formalizes Lemma 3, Claim 7, and Claim 8 of Section 2 of Cambie and van Doorn
(`arXiv:2510.19727v1`, lines 123–125 and 176–200), together with the prime-factor tower
sequences $(e_i, n_i, p_i)$ attached to $k = 2^t k'$ for $k' \in S$.

## Main declarations

* `Papers.arxiv_2510_19727.exists_prime_Ioc_dusart_and_dudek`: combined short-interval prime-gap
  bounds on $(N, N(1 + \frac{1}{25 (\log N)^2})]$ for $N \ge 2^{2^5}$ and $(N, N + 3 N^{2/3}]$ for
  $N \ge 2^{2^{50}}$.
* `Papers.arxiv_2510_19727.nextPrimeAbove`, `Papers.arxiv_2510_19727.primeFactorPred`,
  `Papers.arxiv_2510_19727.prefixPrimeProdPowTwo`, `Papers.arxiv_2510_19727.prefixPrimeNext`:
  next-prime operator and prime-factor tower sequences $(e_i, n_i, p_i)$ attached to $k$.
* `Papers.arxiv_2510_19727.primeFactorsList_two_pow_mul`,
  `Papers.arxiv_2510_19727.two_pow_le_prod_take_primeFactorsList`: sorted prime-factor list
  decomposition for $2^t k'$ and prefix-product lower bounds.
* `Papers.arxiv_2510_19727.primeFactorPred_le_rpow_quarter`,
  `Papers.arxiv_2510_19727.primeFactorPred_le_rpow_quarter_of_mem_separableBaseSet`: upper bound
  $e_i \le n_i^{1/4}$ for indices $i \ge t$ (proved under standard Lean axioms).
* `Papers.arxiv_2510_19727.nextPrime_div_pow_lt_exp`,
  `Papers.arxiv_2510_19727.nextPrime_div_pow_lt_exp_of_mem_separableBaseSet`: ratio bound
  $(p_i / n_i)^{e_i} < \exp(1 / 4^{i + 1})$ for all indices $3 \le i < r$.

## Source correspondence

* Section 2, Lemma 3 (`\label{lem:bhp}`, lines 123–125):
  `exists_prime_Ioc_dusart_and_dudek` (via
  `PaperLib.Nat.dusart_exists_prime_Ioc_of_two_pow_thirty_two_le` and
  `PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_of_two_pow_two_pow_fifty_le`).
* Section 2, Claim 7 (`\label{claim:est_ej}`, lines 176–182):
  `primeFactorPred_le_rpow_quarter`, `primeFactorPred_le_rpow_quarter_of_mem_separableBaseSet`.
* Section 2, Claim 8 (`\label{claim:pi_lower_bound}`, lines 186–200):
  `nextPrime_div_pow_lt_exp`, `nextPrime_div_pow_lt_exp_of_mem_separableBaseSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_19727

/-! ### Explicit short-interval prime gaps (Lemma 3) -/

/-- Explicit short-interval prime-gap bounds at dyadic thresholds: for every integer
$N \ge 2^{2^5}$, there exists a prime $p \in \bigl(N, N(1 + \frac{1}{25 (\log N)^2})\bigr]$, and
for every integer $N \ge 2^{2^{50}}$, there exists a prime $p \in (N, N + 3 N^{2/3}]$. -/
theorem exists_prime_Ioc_dusart_and_dudek :
    (∀ {N : ℕ}, 2 ^ (2 ^ 5) ≤ N → ∃ p : ℕ, p.Prime ∧ (N : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ (N : ℝ) * (1 + 1 / (25 * (Real.log (N : ℝ)) ^ 2))) ∧
    (∀ {N : ℕ}, 2 ^ (2 ^ 50) ≤ N → ∃ p : ℕ, p.Prime ∧ (N : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ (N : ℝ) + 3 * (N : ℝ) ^ ((2 : ℝ) / 3)) :=
  ⟨fun hN ↦ PaperLib.Nat.dusart_exists_prime_Ioc_of_two_pow_thirty_two_le hN,
    fun hN ↦ PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_of_two_pow_two_pow_fifty_le hN⟩

/-! ### Prime-factor tower sequences and exponent and prime-ratio bounds -/

/-- The smallest prime strictly larger than $N$. -/
@[expose] noncomputable def nextPrimeAbove (N : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (N + 1))

/-- Definitional unfolding of `nextPrimeAbove`. -/
theorem nextPrimeAbove_def (N : ℕ) :
    nextPrimeAbove N = Nat.find (Nat.exists_infinite_primes (N + 1)) := rfl

/-- `nextPrimeAbove N` is prime for every $N \in \mathbb{N}$. -/
theorem nextPrimeAbove_prime (N : ℕ) : (nextPrimeAbove N).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (N + 1))).2

/-- Strict lower bound $N < \mathrm{nextPrimeAbove}\ N$ for every $N \in \mathbb{N}$. -/
theorem lt_nextPrimeAbove (N : ℕ) : N < nextPrimeAbove N :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (N + 1))).1

/-- Minimality of `nextPrimeAbove`: every prime $p > N$ satisfies
$\mathrm{nextPrimeAbove}\ N \le p$. -/
theorem nextPrimeAbove_le_of_prime {N p : ℕ} (hp : p.Prime) (hNp : N < p) :
    nextPrimeAbove N ≤ p :=
  Nat.find_min' (Nat.exists_infinite_primes (N + 1)) ⟨hNp, hp⟩

/-- Predecessor $e_{\mathrm{idx}} = q_{\mathrm{idx}} - 1$ of the $\mathrm{idx}$-th prime factor
(with multiplicity, in nondecreasing order) of $k$. -/
@[expose] def primeFactorPred (k idx : ℕ) : ℕ :=
  (k.primeFactorsList[idx]?.getD 0) - 1

/-- Definitional unfolding of `primeFactorPred`. -/
theorem primeFactorPred_def (k idx : ℕ) :
    primeFactorPred k idx = (k.primeFactorsList[idx]?.getD 0) - 1 := rfl

/-- Dyadic prefix-product tower $n_{\mathrm{idx}} := 2 ^ {\prod_{j < \mathrm{idx}} q_j}$ built from
the sorted prime factors $q_j$ of $k$. -/
@[expose] def prefixPrimeProdPowTwo (k idx : ℕ) : ℕ :=
  2 ^ (k.primeFactorsList.take idx).prod

/-- Definitional unfolding of `prefixPrimeProdPowTwo`. -/
theorem prefixPrimeProdPowTwo_def (k idx : ℕ) :
    prefixPrimeProdPowTwo k idx = 2 ^ (k.primeFactorsList.take idx).prod := rfl

/-- Smallest prime $p_{\mathrm{idx}} > n_{\mathrm{idx}}$ above `prefixPrimeProdPowTwo k idx`. -/
@[expose] noncomputable def prefixPrimeNext (k idx : ℕ) : ℕ :=
  nextPrimeAbove (prefixPrimeProdPowTwo k idx)

/-- Definitional unfolding of `prefixPrimeNext`. -/
theorem prefixPrimeNext_def (k idx : ℕ) :
    prefixPrimeNext k idx = nextPrimeAbove (prefixPrimeProdPowTwo k idx) := rfl

/-- Exact sorted prime-factor list decomposition
`(2 ^ t * k').primeFactorsList = List.replicate t 2 ++ k'.primeFactorsList` for $k' > 0$. -/
theorem primeFactorsList_two_pow_mul (t : ℕ) {k' : ℕ} (hk' : 0 < k') :
    (2 ^ t * k').primeFactorsList = List.replicate t 2 ++ k'.primeFactorsList := by
  induction t with
  | zero => simp
  | succ t ih =>
    set m : ℕ := 2 ^ t * k'
    have hm_pos : 0 < m := Nat.mul_pos (by positivity) hk'
    have h2m : 2 ^ (t + 1) * k' = (2 * m - 2) + 2 := by rw [pow_succ', mul_assoc]; omega
    have hmin : (2 * m).minFac = 2 := le_antisymm
      (Nat.minFac_le_of_dvd (by decide) (dvd_mul_right 2 m))
      (Nat.minFac_prime (by omega)).two_le
    rw [h2m, Nat.primeFactorsList_add_two, show (2 * m - 2) + 2 = 2 * m by omega, hmin,
      Nat.mul_div_right m two_pos, ih, List.replicate_succ, List.cons_append]

/-- Every prefix product of `n.primeFactorsList` at index `idx ≤ length` is at least `2 ^ idx`. -/
theorem two_pow_le_prod_take_primeFactorsList (n idx : ℕ)
    (hidx : idx ≤ n.primeFactorsList.length) :
    2 ^ idx ≤ (n.primeFactorsList.take idx).prod := by
  have hall : ∀ q ∈ n.primeFactorsList.take idx, 2 ≤ q := fun q hq ↦
    (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hq)).two_le
  have haux : ∀ L : List ℕ, (∀ q ∈ L, 2 ≤ q) → 2 ^ L.length ≤ L.prod := fun L hL ↦ by
    induction L with
    | nil => simp
    | cons a tl ihtl =>
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (hL a List.mem_cons_self)
        (ihtl fun q hq ↦ hL q (List.mem_cons_of_mem a hq))
  simpa [List.length_take_of_le hidx] using haux (n.primeFactorsList.take idx) hall

/-- For every $t \ge 4$, every $k' \in \mathrm{divisorExpBoundedSet}(\log 2 \cdot 2^{t - 2})$,
and every index $t \le \mathrm{idx} < (2^t k').\mathrm{primeFactorsList}.\mathrm{length}$, one has
$\mathrm{primeFactorPred}(2^t k', \mathrm{idx}) \le
\mathrm{prefixPrimeProdPowTwo}(2^t k', \mathrm{idx})^{1/4}$. -/
theorem primeFactorPred_le_rpow_quarter {t k' idx : ℕ} (ht : 4 ≤ t)
    (hk' : k' ∈ divisorExpBoundedSet (Real.log 2 * (2 : ℝ) ^ (t - 2)))
    (hlo : t ≤ idx) (hhi : idx < (2 ^ t * k').primeFactorsList.length) :
    (primeFactorPred (2 ^ t * k') idx : ℝ) ≤
      (prefixPrimeProdPowTwo (2 ^ t * k') idx : ℝ) ^ ((1 : ℝ) / 4) := by
  set C : ℝ := Real.log 2 * (2 : ℝ) ^ (t - 2)
  set k : ℕ := 2 ^ t * k'
  obtain ⟨hk'_pos, hk'_consec⟩ := mem_divisorExpBoundedSet_iff_consecutive.mp hk'
  have hL : k.primeFactorsList = List.replicate t 2 ++ k'.primeFactorsList :=
    primeFactorsList_two_pow_mul t hk'_pos
  let j : ℕ := idx - t
  have hj_lt : j < k'.primeFactorsList.length := by
    rw [hL, List.length_append, List.length_replicate] at hhi; dsimp [j]; omega
  have hget : k.primeFactorsList[idx]?.getD 0 = k'.primeFactorsList[j] := by
    have hrep_le : (List.replicate t 2).length ≤ idx := by simp [hlo]
    rw [List.getElem?_eq_getElem hhi, Option.getD_some]
    simp only [hL, List.getElem_append_right hrep_le, List.length_replicate]
    rfl
  set D : ℕ := (k'.primeFactorsList.take j).prod
  have hD_pos : 0 < D :=
    List.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_take hq)).pos
  have htake_prod : (k.primeFactorsList.take idx).prod = 2 ^ t * D := by
    rw [hL, List.take_append, List.length_replicate, List.take_of_length_le (by simpa using hlo),
      List.prod_append, List.prod_replicate]
  have hrpow_quarter : (prefixPrimeProdPowTwo k idx : ℝ) ^ ((1 : ℝ) / 4) =
      (2 : ℝ) ^ (2 ^ (t - 2) * D) := by
    rw [prefixPrimeProdPowTwo_def, htake_prod]
    have hexp_eq : 2 ^ t * D = (2 ^ (t - 2) * D) * 4 := by
      have ht_eq : 2 ^ t = 2 ^ (t - 2) * 4 := by
        rw [show 4 = 2 ^ 2 by rfl, ← pow_add, Nat.sub_add_cancel (by omega)]
      rw [ht_eq]; ring
    rw [hexp_eq, pow_mul, Nat.cast_pow, ← Real.rpow_natCast ((2 ^ (2 ^ (t - 2) * D) : ℕ) : ℝ),
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hexpC_le : Real.exp C ≤ (2 : ℝ) ^ (2 ^ (t - 2) * D) := by
    have hexpC_eq : Real.exp C = (2 : ℝ) ^ (2 ^ (t - 2)) := by
      dsimp [C]
      rw [mul_comm, show (2 : ℝ) ^ (t - 2) = ((2 ^ (t - 2) : ℕ) : ℝ) by simp,
        Real.exp_nat_mul, Real.exp_log two_pos]
    rw [hexpC_eq]
    exact pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ hD_pos)
  have hexpD_le : Real.exp (D : ℝ) ≤ (2 : ℝ) ^ (2 ^ (t - 2) * D) := by
    have h1 : Real.exp (D : ℝ) ≤ (4 : ℝ) ^ D := by
      rw [show (D : ℝ) = (D : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_three]) D
    have h2 : (4 : ℝ) ^ D = (2 : ℝ) ^ (2 * D) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
    exact (h1.trans_eq h2).trans (pow_le_pow_right₀ one_le_two
      (Nat.mul_le_mul_right D (le_self_pow₀ (by norm_num) (by omega))))
  have hexp_max_le : Real.exp (max C (D : ℝ)) ≤
      (prefixPrimeProdPowTwo k idx : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [hrpow_quarter]
    rcases max_choice C (D : ℝ) with hmax | hmax <;> rw [hmax]
    · exact hexpC_le
    · exact hexpD_le
  rw [primeFactorPred_def, hget]
  set p_star := k'.primeFactorsList[j]
  by_cases heD : p_star - 1 ≤ D
  · have h1 : ((p_star - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast heD
    have h2 : (D : ℝ) ≤ Real.exp (max C (D : ℝ)) :=
      (by linarith [Real.add_one_le_exp (D : ℝ)] : (D : ℝ) ≤ Real.exp (D : ℝ)).trans
        (Real.exp_le_exp.mpr (le_max_right C (D : ℝ)))
    exact (h1.trans h2).trans hexp_max_le
  · push Not at heD
    let B := k'.primeFactorsList.drop j
    have hk'_eq : D * B.prod = k' := by
      dsimp [D, B]; rw [← List.prod_append, List.take_append_drop,
        Nat.prod_primeFactorsList hk'_pos.ne']
    have hD_div : D ∈ k'.divisors := Nat.mem_divisors.mpr ⟨⟨B.prod, hk'_eq.symm⟩, hk'_pos.ne'⟩
    have hp_div : p_star ∈ k'.divisors := Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mem_primeFactorsList (List.getElem_mem hj_lt), hk'_pos.ne'⟩
    have hB_ge : ∀ q ∈ B, p_star ≤ q ∧ q.Prime := by
      have hB_cons : B = p_star :: k'.primeFactorsList.drop (j + 1) :=
        List.drop_eq_getElem_cons hj_lt
      have hpw : List.Pairwise (· ≤ ·) B := (Nat.primeFactorsList_sorted k').pairwise.drop
      rw [hB_cons] at hpw
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactorsList (List.mem_of_mem_drop hq)
      rw [hB_cons, List.mem_cons] at hq
      rcases hq with rfl | hq_tl
      · exact ⟨le_rfl, hq_pr⟩
      · exact ⟨(List.pairwise_cons.mp hpw).1 q hq_tl, hq_pr⟩
    have hmin_div : ∀ d ∈ k'.divisors, D < d → p_star ≤ d := by
      intro d hd hDd; by_contra! hd_lt
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hcop : d.Coprime B.prod := by
        rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
        obtain ⟨q, hq_pr, hqg⟩ := Nat.exists_prime_and_dvd hne1
        have hqd : q ∣ d := hqg.trans (Nat.gcd_dvd_left d B.prod)
        obtain ⟨r, hrB, hqr⟩ :=
          hq_pr.prime.dvd_prod_iff.mp (hqg.trans (Nat.gcd_dvd_right d B.prod))
        have hqr_eq : q = r := ((Nat.dvd_prime (hB_ge r hrB).2).mp hqr).resolve_left hq_pr.ne_one
        subst hqr_eq
        have := Nat.le_of_dvd hd_pos hqd; have := (hB_ge q hrB).1; omega
      have := Nat.le_of_dvd hD_pos (hcop.dvd_of_dvd_mul_right (hk'_eq ▸ Nat.dvd_of_mem_divisors hd))
      omega
    have hp_le_exp := hk'_consec D hD_div p_star hp_div (by omega) hmin_div
    have he_le_p : ((p_star - 1 : ℕ) : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast Nat.sub_le p_star 1
    exact (he_le_p.trans hp_le_exp).trans hexp_max_le

/-- For every $k' \in \mathrm{separableBaseSet}$ and every index $\mathrm{idx}$ with
$\mathrm{separableExpShift} \le \mathrm{idx} <
(2^{\mathrm{separableExpShift}} k').\mathrm{primeFactorsList}.\mathrm{length}$, the shifted prime
factor $\mathrm{primeFactorPred}(2^{\mathrm{separableExpShift}} k', \mathrm{idx})$ is bounded above
by $\mathrm{prefixPrimeProdPowTwo}(2^{\mathrm{separableExpShift}} k', \mathrm{idx})^{1/4}$. -/
theorem primeFactorPred_le_rpow_quarter_of_mem_separableBaseSet {k' idx : ℕ}
    (hk' : k' ∈ separableBaseSet)
    (hlo : separableExpShift ≤ idx)
    (hhi : idx < (2 ^ separableExpShift * k').primeFactorsList.length) :
    (primeFactorPred (2 ^ separableExpShift * k') idx : ℝ) ≤
      (prefixPrimeProdPowTwo (2 ^ separableExpShift * k') idx : ℝ) ^ ((1 : ℝ) / 4) := by
  have ht4 : 4 ≤ separableExpShift := by rw [separableExpShift_eq_fifty]; omega
  rw [mem_separableBaseSet_iff, separableCutoffC_def] at hk'
  exact primeFactorPred_le_rpow_quarter ht4 hk' hlo hhi

/-- Linear-vs-exponential helper $24 n + 48 \le 2 ^ n$ for all $n \ge 50$. -/
private lemma twenty_four_mul_add_forty_eight_le_two_pow {n : ℕ} (hn : 50 ≤ n) :
    24 * n + 48 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h24 : 24 ≤ 2 ^ m := (by decide : 24 ≤ 2 ^ 5).trans
      (Nat.pow_le_pow_right Nat.two_pos ((by decide : 5 ≤ 50).trans hm))
    calc 24 * (m + 1) + 48 = (24 * m + 48) + 24 := by ring
      _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add ih h24
      _ = 2 ^ (m + 1) := by ring

/-- For every $t \ge 50$, every $k' \in \mathrm{divisorExpBoundedSet}(\log 2 \cdot 2^{t - 2})$,
and every index $3 \le \mathrm{idx} < (2^t k').\mathrm{primeFactorsList}.\mathrm{length}$, the
ratio power $(\mathrm{prefixPrimeNext}(2^t k', \mathrm{idx}) /
\mathrm{prefixPrimeProdPowTwo}(2^t k', \mathrm{idx})) ^
{\mathrm{primeFactorPred}(2^t k', \mathrm{idx})}$ is strictly less than
$\exp(1 / 4^{\mathrm{idx} + 1})$. -/
theorem nextPrime_div_pow_lt_exp {t k' idx : ℕ} (ht : 50 ≤ t)
    (hk' : k' ∈ divisorExpBoundedSet (Real.log 2 * (2 : ℝ) ^ (t - 2)))
    (hlo : 3 ≤ idx) (hhi : idx < (2 ^ t * k').primeFactorsList.length) :
    ((prefixPrimeNext (2 ^ t * k') idx : ℝ) /
      (prefixPrimeProdPowTwo (2 ^ t * k') idx : ℝ)) ^ (primeFactorPred (2 ^ t * k') idx) <
      Real.exp (1 / (4 : ℝ) ^ (idx + 1)) := by
  set k : ℕ := 2 ^ t * k'
  have hk'_pos : 0 < k' := (mem_divisorExpBoundedSet_iff.mp hk').1
  have hL : k.primeFactorsList = List.replicate t 2 ++ k'.primeFactorsList :=
    primeFactorsList_two_pow_mul t hk'_pos
  have h4pos : (0 : ℝ) < 1 / (4 : ℝ) ^ (idx + 1) := by positivity
  by_cases hidx_t : idx < t
  · have he_eq : primeFactorPred k idx = 1 := by
      have hrep_lt : idx < (List.replicate t 2).length := by simp [hidx_t]
      rw [primeFactorPred_def, List.getElem?_eq_getElem hhi, Option.getD_some]
      simp only [hL, List.getElem_append_left hrep_lt, List.getElem_replicate]
    have hn_eq : prefixPrimeProdPowTwo k idx = 2 ^ (2 ^ idx) := by
      rw [prefixPrimeProdPowTwo_def, hL, List.take_append_of_le_length (by simpa using hidx_t.le),
        List.take_replicate, min_eq_left hidx_t.le, List.prod_replicate]
    rw [he_eq, pow_one, prefixPrimeNext_def, hn_eq]
    by_cases h3 : idx = 3
    · subst h3
      have hp257 : nextPrimeAbove 256 ≤ 257 :=
        nextPrimeAbove_le_of_prime (by norm_num) (by norm_num)
      have hcast : (nextPrimeAbove 256 : ℝ) ≤ 257 := by exact_mod_cast hp257
      have hle : (nextPrimeAbove (2 ^ (2 ^ 3)) : ℝ) / ((2 ^ (2 ^ 3) : ℕ) : ℝ) ≤
          1 + 1 / (4 : ℝ) ^ (3 + 1) := by
        rw [show (2 ^ (2 ^ 3) : ℕ) = 256 by norm_num]
        linarith [show (257 : ℝ) / ((256 : ℕ) : ℝ) = 1 + 1 / (4 : ℝ) ^ (3 + 1) by norm_num]
      exact hle.trans_lt (by linarith [Real.add_one_lt_exp h4pos.ne'])
    · by_cases h4 : idx = 4
      · subst h4
        have hp65537 : nextPrimeAbove 65536 ≤ 65537 :=
          nextPrimeAbove_le_of_prime (by norm_num) (by norm_num)
        have hcast : (nextPrimeAbove 65536 : ℝ) ≤ 65537 := by exact_mod_cast hp65537
        have hle : (nextPrimeAbove (2 ^ (2 ^ 4)) : ℝ) / ((2 ^ (2 ^ 4) : ℕ) : ℝ) ≤
            1 + 1 / (4 : ℝ) ^ (4 + 1) := by
          rw [show (2 ^ (2 ^ 4) : ℕ) = 65536 by norm_num]
          linarith [show (65537 : ℝ) / ((65536 : ℕ) : ℝ) ≤ 1 + 1 / (4 : ℝ) ^ (4 + 1) by norm_num]
        exact hle.trans_lt (by linarith [Real.add_one_lt_exp h4pos.ne'])
      · have h5 : 5 ≤ idx := by omega
        set N : ℕ := 2 ^ (2 ^ idx)
        have hN_pos : (0 : ℝ) < N := by positivity
        obtain ⟨q, hq_pr, hNq, hq_le⟩ :=
          PaperLib.Nat.dusart_exists_prime_Ioc_of_two_pow_thirty_two_le
            (Nat.pow_le_pow_right Nat.two_pos (Nat.pow_le_pow_right Nat.two_pos h5))
        have hp_le_q : (nextPrimeAbove N : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast nextPrimeAbove_le_of_prime hq_pr (by exact_mod_cast hNq)
        have hdiv_le : (nextPrimeAbove N : ℝ) / (N : ℝ) ≤
            1 + 1 / (25 * (Real.log (N : ℝ)) ^ 2) := by
          rw [div_le_iff₀ hN_pos, mul_comm]; exact hp_le_q.trans hq_le
        have hlogN : Real.log (N : ℝ) = (2 : ℝ) ^ idx * Real.log 2 := by
          dsimp [N]; rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
        have hlog2_gt : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hden_gt : (4 : ℝ) ^ (idx + 1) < 25 * (Real.log (N : ℝ)) ^ 2 := by
          rw [hlogN]
          have h4idx : ((2 : ℝ) ^ idx) ^ 2 = (4 : ℝ) ^ idx := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hsq : 25 * ((2 : ℝ) ^ idx * Real.log 2) ^ 2 =
              (25 * (Real.log 2) ^ 2 / 4) * (4 : ℝ) ^ (idx + 1) := by
            rw [mul_pow, h4idx, pow_succ]; ring
          have hcoef : (1 : ℝ) < 25 * (Real.log 2) ^ 2 / 4 := by nlinarith
          rw [hsq]
          exact lt_mul_of_one_lt_left (by positivity) hcoef
        have hlt1 : 1 + 1 / (25 * (Real.log (N : ℝ)) ^ 2) < 1 + 1 / (4 : ℝ) ^ (idx + 1) := by
          linarith [one_div_lt_one_div_of_lt (by positivity) hden_gt]
        exact (hdiv_le.trans_lt hlt1).trans (by linarith [Real.add_one_lt_exp h4pos.ne'])
  · push Not at hidx_t
    have hidx50 : 50 ≤ idx := ht.trans hidx_t
    set N : ℕ := prefixPrimeProdPowTwo k idx
    have hN_pos : (0 : ℝ) < N := by dsimp [N, prefixPrimeProdPowTwo]; positivity
    have hN_ge_pow : 2 ^ (2 ^ idx) ≤ N :=
      Nat.pow_le_pow_right Nat.two_pos (two_pow_le_prod_take_primeFactorsList k idx hhi.le)
    have hthresh : Real.exp (3 * Real.exp (32892 / 1000)) ≤ (N : ℝ) := by
      have he_le : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
      have hlog2_ge : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hexp33 : Real.exp (32892 / 1000) ≤ (272 / 100 : ℝ) ^ (33 : ℕ) :=
        (Real.exp_le_exp.mpr (by norm_num : (32892 / 1000 : ℝ) ≤ 33)).trans
          ((by simp [← Real.exp_nat_mul] : Real.exp 33 = (Real.exp 1) ^ (33 : ℕ)).trans_le
            (pow_le_pow_left₀ (Real.exp_pos 1).le he_le 33))
      have hexp_le : 3 * Real.exp (32892 / 1000) ≤ (2 : ℝ) ^ (50 : ℕ) * Real.log 2 := by
        have hnum : 3 * (272 / 100 : ℝ) ^ (33 : ℕ) ≤ (2 : ℝ) ^ (50 : ℕ) * (693 / 1000) := by
          norm_num
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ (50 : ℕ) by positivity]
      have h2_50 : (2 : ℝ) ^ (50 : ℕ) ≤ ((2 ^ idx : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        exact pow_le_pow_right₀ one_le_two hidx50
      have hexp_N : Real.exp (((2 ^ idx : ℕ) : ℝ) * Real.log 2) = ((2 ^ (2 ^ idx) : ℕ) : ℝ) := by
        rw [Real.exp_nat_mul, Real.exp_log two_pos, Nat.cast_pow, Nat.cast_ofNat]
      exact ((Real.exp_le_exp.mpr (hexp_le.trans
        (mul_le_mul_of_nonneg_right h2_50 (Real.log_pos one_lt_two).le))).trans_eq hexp_N).trans
        (Nat.cast_le.mpr hN_ge_pow)
    obtain ⟨q, hq_pr, hNq, hq_le⟩ :=
      PaperLib.Nat.cullyHugill_dudek_exists_prime_Ioc_two_thirds hthresh
    have hp_le_q : (prefixPrimeNext k idx : ℝ) ≤ (q : ℝ) := by
      rw [prefixPrimeNext_def]
      exact_mod_cast nextPrimeAbove_le_of_prime hq_pr (by exact_mod_cast hNq)
    have hdiv_le : (prefixPrimeNext k idx : ℝ) / (N : ℝ) ≤
        1 + 3 / (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [div_le_iff₀ hN_pos]
      have hrpow : (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      have hpos3 : (N : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
      have hmul : (1 + 3 / (N : ℝ) ^ ((1 : ℝ) / 3)) * (N : ℝ) =
          (N : ℝ) + 3 * (N : ℝ) ^ ((2 : ℝ) / 3) := by
        field_simp [hpos3]; linear_combination 3 * hrpow.symm
      exact hmul ▸ hp_le_q.trans hq_le
    set e : ℕ := primeFactorPred k idx
    have he_le : (e : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) :=
      primeFactorPred_le_rpow_quarter ((by decide : 4 ≤ 50).trans ht) hk' hidx_t hhi
    have hpow_exp : ((prefixPrimeNext k idx : ℝ) / (N : ℝ)) ^ e ≤
        Real.exp (3 / (N : ℝ) ^ ((1 : ℝ) / 12)) := by
      have h1 : ((prefixPrimeNext k idx : ℝ) / (N : ℝ)) ^ e ≤
          (Real.exp (3 / (N : ℝ) ^ ((1 : ℝ) / 3))) ^ e :=
        pow_le_pow_left₀ (by positivity)
          (hdiv_le.trans (by linarith [Real.add_one_le_exp (3 / (N : ℝ) ^ ((1 : ℝ) / 3))])) e
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hsplit_rpow : (N : ℝ) ^ ((1 : ℝ) / 3) =
          (N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_add hN_pos]; norm_num
      rw [hsplit_rpow, show (e : ℝ) * (3 / ((N : ℝ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 12))) =
        ((e : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4)) * (3 / (N : ℝ) ^ ((1 : ℝ) / 12)) by ring]
      have hrat_le1 := (div_le_one (Real.rpow_pos_of_pos hN_pos _)).mpr he_le
      nlinarith [show 0 < 3 / (N : ℝ) ^ ((1 : ℝ) / 12) by positivity]
    refine hpow_exp.trans_lt (Real.exp_lt_exp.mpr ?_)
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hN_pos _) (by positivity), one_mul]
    have h24_le : 24 * idx + 48 ≤ 2 ^ idx := twenty_four_mul_add_forty_eight_le_two_pow hidx50
    have hpow12 : (3 * (4 : ℝ) ^ (idx + 1)) ^ (12 : ℕ) < (N : ℝ) := by
      have hlt4 : 3 * (4 : ℝ) ^ (idx + 1) < (4 : ℝ) ^ (idx + 2) := by
        rw [pow_succ _ (idx + 1)]; nlinarith [show (0 : ℝ) < (4 : ℝ) ^ (idx + 1) by positivity]
      have h4_eq : ((4 : ℝ) ^ (idx + 2)) ^ (12 : ℕ) = (2 : ℝ) ^ (24 * idx + 48) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
      calc (3 * (4 : ℝ) ^ (idx + 1)) ^ (12 : ℕ)
          < ((4 : ℝ) ^ (idx + 2)) ^ (12 : ℕ) :=
            pow_lt_pow_left₀ hlt4 (by positivity) (by decide)
        _ = (2 : ℝ) ^ (24 * idx + 48) := h4_eq
        _ ≤ (2 : ℝ) ^ (2 ^ idx) := pow_le_pow_right₀ one_le_two h24_le
        _ ≤ (N : ℝ) := by exact_mod_cast hN_ge_pow
    have hrpow12 : ((N : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
    rw [← hrpow12] at hpow12
    by_contra! hge
    linarith [pow_le_pow_left₀ (Real.rpow_pos_of_pos hN_pos _).le hge 12]

/-- For every $k' \in \mathrm{separableBaseSet}$ and every index $\mathrm{idx}$ with
$3 \le \mathrm{idx} <
(2^{\mathrm{separableExpShift}} k').\mathrm{primeFactorsList}.\mathrm{length}$, one has
$(\mathrm{prefixPrimeNext}(2^{\mathrm{separableExpShift}} k', \mathrm{idx}) /
\mathrm{prefixPrimeProdPowTwo}(2^{\mathrm{separableExpShift}} k', \mathrm{idx})) ^
{\mathrm{primeFactorPred}(2^{\mathrm{separableExpShift}} k', \mathrm{idx})} <
\exp(1 / 4^{\mathrm{idx} + 1})$. -/
theorem nextPrime_div_pow_lt_exp_of_mem_separableBaseSet {k' idx : ℕ}
    (hk' : k' ∈ separableBaseSet)
    (hlo : 3 ≤ idx)
    (hhi : idx < (2 ^ separableExpShift * k').primeFactorsList.length) :
    ((prefixPrimeNext (2 ^ separableExpShift * k') idx : ℝ) /
      (prefixPrimeProdPowTwo (2 ^ separableExpShift * k') idx : ℝ)) ^
        (primeFactorPred (2 ^ separableExpShift * k') idx) <
      Real.exp (1 / (4 : ℝ) ^ (idx + 1)) := by
  rw [mem_separableBaseSet_iff, separableCutoffC_def] at hk'
  exact nextPrime_div_pow_lt_exp (by rw [separableExpShift_eq_fifty]) hk' hlo hhi

end Papers.arxiv_2510_19727
