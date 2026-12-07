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

public import PaperLib.NumberTheory.Prime.Bunyakovsky.Basic
public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Set.Function
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2504_19196.Defs
import Mathlib.Tactic
import Papers.arxiv_2504_19196.Appendix
import Papers.arxiv_2504_19196.UpperBounds

/-!
# Bijectivity of $g_m$ for Prime Exponents, Composite Non-Bijectivity, and Fiber Bounds

This module formalizes Section 5 of Sarosh Adenwalla, *On a Generalisation of a Function of Ron
Graham's* (`arXiv:2504.19196v2`), proved under standard Lean axioms.

For prime exponents $m$, the generalized Graham function $g_m$ restricts to an explicit bijection
between $\mathbb{N}$ and the set $\mathbb{N} \setminus \mathbb{P}$ of non-prime natural numbers,
with right inverse given on $\mathbb{N} \setminus \mathbb{P}$ by the dual sequence-extremal
function $\overline{g_m}(n)$ (`gBar`). For composite exponents $m$, we formalize the conjectured
failure of both injectivity and surjectivity (`CompositeNonBijConjecture`), the descent criterion
reducing injectivity of $g_m$ to agreement with $g_p$ at prime divisors $p \mid m$, the
unconditional failure of injectivity whenever $m$ is not a prime power or fails surjectivity onto
$\mathbb{N} \setminus \mathbb{P}$, the unconditional verification of `CompositeNonBijConjecture`
whenever the smallest prime factor $\mathrm{minFac}(m)$ belongs to $\{2, 3, 5, 7, 11, 17\}$, the
conditional infinite-collision family for $g_{4t}$ assuming infinitely many primes of the form
$a^2 + 1$, and the divisor-count upper bound $k(m) < d(m)$ on the maximum fiber size
`maxFiberSize`.

## Main declarations

- `Papers.arxiv_2504_19196.g_injective` and `Papers.arxiv_2504_19196.g_not_prime`:
  injectivity of $g_m$ for prime $m$ and non-primality of $g_m(n)$ for all $m \ge 2$.
- `Papers.arxiv_2504_19196.gBar`, `Papers.arxiv_2504_19196.gBar_pos`,
  `Papers.arxiv_2504_19196.g_gBar_eq`, `Papers.arxiv_2504_19196.g_surjOn_nonPrimes`, and
  `Papers.arxiv_2504_19196.gEquivNonPrimes`: the dual function $\overline{g_m}$, its positivity
  and right-inverse property on positive non-primes, surjectivity onto $\mathbb{N} \setminus
  \mathbb{P}$, and the bijection $\mathbb{N} \simeq \{n : \mathbb{N} // \neg n.\mathrm{Prime}\}$
  for prime $m$.
- `Papers.arxiv_2504_19196.CompositeNonBijConjecture`: conjecture that for every composite $m$,
  $g_m$ is neither injective nor surjective onto $\mathbb{N} \setminus \mathbb{P}$.
- `Papers.arxiv_2504_19196.not_injective_g_of_ne_prime_dvd`,
  `Papers.arxiv_2504_19196.injective_g_iff_forall_eq_of_prime_dvd`,
  `Papers.arxiv_2504_19196.not_injective_g_of_not_isPrimePow`,
  `Papers.arxiv_2504_19196.not_injective_g_of_not_surjective`, and
  `Papers.arxiv_2504_19196.not_surjective_and_not_injective_of_minFac_mem`: composite
  non-injectivity criteria and unconditional verification of `CompositeNonBijConjecture` whenever
  $\mathrm{minFac}(m) \in \{2, 3, 5, 7, 11, 17\}$.
- `Papers.arxiv_2504_19196.PrimeSqCollisionConjecture` and
  `Papers.arxiv_2504_19196.not_injective_g_pow_of_primeSqCollisionConjecture`: prime-square
  collision conjecture at $2^p$ and its implication that $g_{p^k}$ is not injective for $k > 1$.
- `Papers.arxiv_2504_19196.g_four_mul_sq_mul_prime`,
  `Papers.arxiv_2504_19196.g_four_mul_pred_prime_mul_sq`,
  `Papers.arxiv_2504_19196.infinite_collision_pairs_of_infinite_sq_add_one_prime`, and
  `Papers.arxiv_2504_19196.infinite_collision_pairs_of_bunyakovsky`: conditional infinite
  collision families for $g_{4t}$ ($t \ge 1$).
- `Papers.arxiv_2504_19196.card_preimage_lt_divisors`,
  `Papers.arxiv_2504_19196.maxFiberSize`, `Papers.arxiv_2504_19196.maxFiberSize_lt_divisors`,
  and `Papers.arxiv_2504_19196.PrimePowFiberTightConjecture`: maximum fiber cardinality
  $k(m) < d(m)$, tightness witnesses at prime exponents and $m \in \{4, 8, 27\}$, and the
  prime-power tightness conjecture.

## Source correspondence

- Section 5, Theorem 5.1 (`\label{theorem:injective}`, lines 358–373): `g_injective`.
- Section 5, Lemma 5.2 (`\label{lemma:range}`, lines 377–382): `g_not_prime`.
- Section 5, Definition of $\overline{g_m}$ and Lemma 5.3 (`\label{lemma:overline}`,
  lines 384–391): `gBar`, `gBar_pos`, `exists_isMProductSeq_gBar`, `gBar_lt_iff`.
- Section 5, Lemma 5.4 (`\label{lemma:inverse}`, lines 393–406): `g_gBar_eq`,
  `g_gBar_eq_of_not_prime`, `gBar_g_eq`.
- Section 5, Theorem 5.5 (`\label{theorem:surjective}`, lines 409–414): `exists_g_eq_of_not_prime`,
  `g_surjOn_nonPrimes`, `gEquivNonPrimes`.
- Section 5, Conjecture 5.6 (`\label{conjecture:composite}`, lines 418–420):
  `CompositeNonBijConjecture`, `compositeNonBijConjecture_def`, `compositeNonBijConjecture_iff`.
- Section 5, Theorem 5.7 (`\label{Theorem:composite}`, lines 424–443):
  `not_injective_g_of_ne_prime_dvd`, `injective_g_iff_forall_eq_of_prime_dvd`.
- Section 5, Corollaries 5.8–5.9 and remark (lines 445–465): `not_injective_g_of_not_isPrimePow`,
  `not_injective_g_of_not_surjective`,
  `injective_g_of_surjective_of_compositeNonBijConjecture`.
- Section 5, Lemma 5.10 (`\label{lemma:check}`, lines 469–475):
  `not_surjective_and_not_injective_of_minFac_mem`.
- Section 5, Conjecture 5.11 and implication (lines 479–483): `PrimeSqCollisionConjecture`,
  `not_injective_g_pow_of_primeSqCollisionConjecture`.
- Section 5, Proposition 5.12 (lines 489–494): `g_four_mul_sq_mul_prime`,
  `g_four_mul_pred_prime_mul_sq`,
  `infinite_collision_pairs_of_infinite_sq_add_one_prime`,
  `infinite_collision_pairs_of_bunyakovsky`.
- Section 5, Proposition 5.13 (`\label{lemma:k(m)}`, lines 497–516) and Conjecture 5.14
  (lines 517–519): `card_preimage_lt_divisors`, `maxFiberSize`, `maxFiberSize_lt_divisors`,
  `maxFiberSize_eq_one_of_prime`, `maxFiberSize_four`, `maxFiberSize_eight`,
  `maxFiberSize_twentySeven`, `PrimePowFiberTightConjecture`.
-/

public section

namespace Nat
export PaperLib.Nat (IsComposite)
end Nat

namespace Polynomial
export PaperLib.Polynomial (BunyakovskyConjecture)
end Polynomial

namespace Papers.arxiv_2504_19196

/-! ### Internal modular-cancellation helper -/

private theorem exists_add_mul_mod_eq_zero_of_gcd_dvd {v m s : ℕ} (hm : 0 < m)
    (hdvd : Nat.gcd v m ∣ s) : ∃ q : ℕ, (s + q * v) % m = 0 := by
  obtain ⟨c, rfl⟩ := hdvd
  have hmZ : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm
  let a : ℤ := -((c : ℤ) * Nat.gcdA v m)
  let q : ℕ := (a % (m : ℤ)).toNat
  have ha_nonneg : 0 ≤ a % (m : ℤ) := Int.emod_nonneg a hmZ.ne'
  have hqZ : (q : ℤ) = a % (m : ℤ) := Int.toNat_of_nonneg ha_nonneg
  refine ⟨q, Nat.mod_eq_zero_of_dvd ?_⟩
  apply Int.ofNat_dvd.mp
  push_cast
  rw [hqZ, Int.emod_def]
  have hbez : (Nat.gcd v m : ℤ) = (v : ℤ) * Nat.gcdA v m + (m : ℤ) * Nat.gcdB v m :=
    Nat.gcd_eq_gcd_ab v m
  refine ⟨(c : ℤ) * Nat.gcdB v m - (a / (m : ℤ)) * (v : ℤ), ?_⟩
  dsimp [a]
  linear_combination (c : ℤ) * hbez

/-! ### Injectivity of $g_m$ for prime $m$ and non-primality of $g_m(n)$ -/

private theorem g_ne_of_lt {m n n' : ℕ} (hm : m.Prime) (hlt : n < n') : g m n ≠ g m n' := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [g_zero hm.two_le]
    have hge : n' ≤ g m n' := le_g hm.two_le n'
    omega
  · intro heq
    obtain ⟨A, hA⟩ := exists_isCorrespondingSeq hm.two_le n
    obtain ⟨B, hB⟩ := exists_isCorrespondingSeq hm.two_le n'
    let a_t := g m n
    have hB_last : B.getLast? = some a_t := by dsimp [a_t]; rw [heq]; exact hB.getLast?
    have hv_bounds := hB.isMProductSeq.count_bounds_of_getLast? hB_last
    have hv_ndvd : ¬ m ∣ B.count a_t := by
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hcop : Nat.Coprime (B.count a_t) m := (hm.coprime_iff_not_dvd.mpr hv_ndvd).symm
    obtain ⟨q, hq⟩ := exists_add_mul_mod_eq_zero_of_gcd_dvd (s := A.count a_t) hm.pos
      (by rw [hcop.gcd_eq_one]; exact one_dvd (A.count a_t))
    obtain ⟨hC, hC_head, ⟨d_r, hC_last, hdr_le⟩, -, hC_cnt⟩ :=
      isMProductSeq_iterMulSeq hA.isMProductSeq hB.isMProductSeq hA.head? hB.head? hlt
        hA.getLast? hB_last q
    change (iterMulSeq m A B q).count a_t = (A.count a_t + q * B.count a_t) % m at hC_cnt
    rw [hq] at hC_cnt
    have hdr_mem : d_r ∈ iterMulSeq m A B q := List.mem_of_getLast? hC_last
    have hat_not_mem : a_t ∉ iterMulSeq m A B q := List.count_eq_zero.mp hC_cnt
    have hdr_ne : d_r ≠ a_t := fun h ↦ hat_not_mem (h ▸ hdr_mem)
    have hdr_lt : d_r < g m n := lt_of_le_of_ne hdr_le hdr_ne
    exact not_le_of_gt hdr_lt (g_le_of_isMProductSeq hC hC_head hC_last)

/-- For every prime $m$, the generalized Graham function $g_m$ is injective on $\mathbb{N}$. -/
theorem g_injective {m : ℕ} (hm : m.Prime) : Function.Injective (g m) := by
  intro n n' heq
  rcases lt_trichotomy n n' with hlt | rfl | hgt
  · exact absurd heq (g_ne_of_lt hm hlt)
  · rfl
  · exact absurd heq.symm (g_ne_of_lt hm hgt)

/-- For every exponent $m \ge 2$ and every $n \in \mathbb{N}$, $g_m(n)$ is not prime. -/
theorem g_not_prime {m : ℕ} (hm : 2 ≤ m) (n : ℕ) : ¬ (g m n).Prime := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [g_zero hm]; exact Nat.not_prime_zero
  · intro hp
    obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm n
    let p := g m n
    have hpos : ∀ x ∈ A, 0 < x := hcorr.pos_of_pos (Nat.pos_of_ne_zero hn0)
    have hmem : 1 * p ^ 1 ∈ A := by simpa [p] using hcorr.getLast_mem
    have hmin : ∀ x ∈ A, p ∣ x → 1 * p ^ 1 ≤ x := by
      intro x hx hpx
      simpa using Nat.le_of_dvd (hpos x hx) hpx
    have hge := (exists_distinct_and_add_prime_le_of_min_dvd hm hp hcorr.isMProductSeq
      (Nat.coprime_one_left p) le_rfl (Nat.coprime_one_left m) hmem hmin hcorr.getLast?).2
    simp only [one_mul, pow_one] at hge
    have hp_pos : 0 < p := hp.pos
    omega

/-! ### Dual function $\overline{g_m}$, surjectivity, and bijection onto non-primes -/

/-- Dual sequence-extremal function $\overline{g_m}(n)$: the greatest integer $k$ for which there
exists an $m$-product sequence starting at $k$ and ending at $n$. -/
noncomputable def gBar (m n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some k ∧ A.getLast? = some n}

/-- Definitional unfolding of `gBar`. -/
theorem gBar_def (m n : ℕ) :
    gBar m n =
      sSup {k : ℕ | ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some k ∧ A.getLast? = some n} := by
  rfl

private theorem bddAbove_gBarSet (m n : ℕ) :
    BddAbove {k : ℕ | ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some k ∧ A.getLast? = some n} :=
  ⟨n, fun _ ⟨_, hA, hh, hl⟩ ↦ hA.head_le_getLast hh hl⟩

/-- Any $m$-product sequence starting at $k$ and ending at $n$ yields $k \le \overline{g_m}(n)$. -/
theorem le_gBar_of_isMProductSeq {m k n : ℕ} {A : List ℕ} (hA : IsMProductSeq m A)
    (hhead : A.head? = some k) (hlast : A.getLast? = some n) : k ≤ gBar m n :=
  le_csSup (bddAbove_gBarSet m n) ⟨A, hA, hhead, hlast⟩

/-- For all $m, n \in \mathbb{N}$, $\overline{g_m}(n) \le n$. -/
theorem gBar_le (m n : ℕ) : gBar m n ≤ n := by
  let S := {k : ℕ | ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some k ∧ A.getLast? = some n}
  change sSup S ≤ n
  rcases S.eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · exact csSup_le hne fun _ ⟨_, hA, hh, hl⟩ ↦ hA.head_le_getLast hh hl

/-- No $m$-product sequence ending at $n$ can start at an integer strictly greater than
$\overline{g_m}(n)$. -/
theorem not_exists_isMProductSeq_of_gBar_lt {m n k : ℕ} (hk : gBar m n < k) :
    ¬ ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some k ∧ A.getLast? = some n := by
  rintro ⟨A, hA, hh, hl⟩
  exact not_le_of_gt hk (le_gBar_of_isMProductSeq hA hh hl)

/-- At $n = 0$, $\overline{g_m}(0) = 0$ for every $m \in \mathbb{N}$. -/
@[simp]
theorem gBar_zero (m : ℕ) : gBar m 0 = 0 :=
  Nat.eq_zero_of_le_zero (gBar_le m 0)

/-- For $m \ge 2$, $\overline{g_m}(1) = 1$. -/
@[simp]
theorem gBar_one {m : ℕ} (hm : 2 ≤ m) : gBar m 1 = 1 := by
  have h1 : IsMProductSeq m [1] := by
    refine isMProductSeq_iff.mpr ⟨by simp, by simp, ⟨1, by simp⟩, fun w ↦ ?_⟩
    have hle : ([1] : List ℕ).count w ≤ ([1] : List ℕ).length := List.count_le_length
    simp only [List.length_singleton] at hle; omega
  exact le_antisymm (gBar_le m 1) (le_gBar_of_isMProductSeq h1 rfl rfl)

private theorem pairwise_lt_of_pairwise_le_of_nodup {L : List ℕ}
    (hpw : L.Pairwise (· ≤ ·)) (hnd : L.Nodup) : L.Pairwise (· < ·) := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw ⊢
    rw [List.nodup_cons] at hnd
    exact ⟨fun b hb ↦ lt_of_le_of_ne (hpw.1 b hb) (fun h ↦ hnd.1 (h ▸ hb)), ih hpw.2 hnd.2⟩

private theorem sum_prime_factorization_map {Q : List ℕ} (hnd : Q.Nodup)
    (hprime : ∀ q ∈ Q, q.Prime) (f : ℕ → ℕ) (p₀ : ℕ) :
    (Q.map fun q ↦ f q * q.factorization p₀).sum = if p₀ ∈ Q then f p₀ else 0 := by
  induction Q with
  | nil => simp
  | cons q rest ih =>
    rw [List.nodup_cons] at hnd
    have hq : q.Prime := hprime q (List.mem_cons_self ..)
    have hrest : ∀ r ∈ rest, r.Prime := fun r hr ↦ hprime r (List.mem_cons_of_mem q hr)
    rw [List.map_cons, List.sum_cons, ih hnd.2 hrest]
    by_cases heq : p₀ = q
    · subst heq
      simp [hq.factorization_self, hnd.1]
    · have hfac0 : q.factorization p₀ = 0 := by
        simp [hq.factorization, Ne.symm heq]
      simp [heq, hfac0]

/-- If $m \ge 2$ and $n \in \mathbb{N} \setminus \mathbb{P}$ is nonzero, then
$\overline{g_m}(n) > 0$. -/
theorem gBar_pos {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hnp : ¬ n.Prime) (hn0 : n ≠ 0) :
    0 < gBar m n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · simp [gBar_one hm]
  · classical
    let F := n.primeFactors.filter fun q ↦ ¬ m ∣ n.factorization q
    let Q : List ℕ := F.sort (· ≤ ·)
    have hQ_mem : ∀ q, q ∈ Q ↔ q ∈ F := fun q ↦ Finset.mem_sort (· ≤ ·)
    have hQ_nodup : Q.Nodup := Finset.sort_nodup F (· ≤ ·)
    have hQ_pw_lt : Q.Pairwise (· < ·) :=
      pairwise_lt_of_pairwise_le_of_nodup (Finset.pairwise_sort F (· ≤ ·)) hQ_nodup
    have hQ_prime : ∀ q ∈ Q, q.Prime := fun q hq ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter q ((hQ_mem q).mp hq))
    have hQ_lt_n : ∀ q ∈ Q, q < n := by
      intro q hq
      have hmem_pf := Finset.mem_of_mem_filter q ((hQ_mem q).mp hq)
      have hdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hmem_pf
      have hle : q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd
      exact lt_of_le_of_ne hle fun heq ↦ hnp (heq ▸ hQ_prime q hq)
    let terms : List (ℕ × ℕ) := (Q.map fun q ↦ (q, m - n.factorization q % m)) ++ [(n, 1)]
    have hfst : terms.map Prod.fst = Q ++ [n] := by simp [terms, Function.comp_def]
    have hpw : (terms.map Prod.fst).Pairwise (· < ·) := by
      rw [hfst, List.pairwise_append]
      exact ⟨hQ_pw_lt, by simp, fun a ha b hb ↦ by
        rw [List.mem_singleton] at hb; subst hb; exact hQ_lt_n a ha⟩
    have hterms : ∀ p ∈ terms, 0 < p.1 ∧ p.2 ≤ m - 1 := by
      intro p hp
      simp only [terms, List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨q, hq, rfl⟩ | rfl
      · have hndvd : ¬ m ∣ n.factorization q := (Finset.mem_filter.mp ((hQ_mem q).mp hq)).2
        have hmod_ne : n.factorization q % m ≠ 0 := fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
        have hmod_lt : n.factorization q % m < m := Nat.mod_lt _ (by omega)
        exact ⟨(hQ_prime q hq).pos, by omega⟩
      · exact ⟨Nat.pos_of_ne_zero hn0, by omega⟩
    have hlast : terms.getLast? = some (n, 1) := by simp [terms]
    have hdvd : ∀ p₀ : ℕ, p₀.Prime → m ∣ (terms.map fun p ↦ p.2 * p.1.factorization p₀).sum := by
      intro p₀ hp₀
      simp only [terms, List.map_append, List.map_map, Function.comp_def, List.sum_append,
        List.map_singleton, List.sum_singleton, one_mul]
      rw [sum_prime_factorization_map hQ_nodup hQ_prime _ p₀]
      by_cases hmemQ : p₀ ∈ Q
      · simp only [hmemQ, ↓reduceIte]
        have hmod_lt : n.factorization p₀ % m < m := Nat.mod_lt _ (by omega)
        have hdiv := Nat.div_add_mod (n.factorization p₀) m
        refine ⟨n.factorization p₀ / m + 1, ?_⟩
        rw [mul_add, mul_one]; omega
      · simp only [hmemQ, ↓reduceIte, zero_add]
        by_cases hpf : p₀ ∈ n.primeFactors
        · by_contra hndvd
          exact hmemQ ((hQ_mem p₀).mpr (Finset.mem_filter.mpr ⟨hpf, hndvd⟩))
        · have hfac0 : n.factorization p₀ = 0 := by
            rw [Nat.mem_primeFactors] at hpf
            by_cases hd : p₀ ∣ n
            · exact absurd ⟨hp₀, hd, hn0⟩ hpf
            · exact Nat.factorization_eq_zero_of_not_dvd hd
          rw [hfac0]; exact dvd_zero m
    cases hQ_eq : Q with
    | nil =>
      have hhead : terms.head? = some (n, 1) := by simp [terms, hQ_eq]
      obtain ⟨hA, hh, hl⟩ :=
        isMProductSeq_buildSeq_of_dvd hm hpw hterms hhead le_rfl hlast le_rfl hdvd
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hn0) (le_gBar_of_isMProductSeq hA hh hl)
    | cons q₁ rest =>
      have hq₁_mem : q₁ ∈ Q := by simp [hQ_eq]
      have hndvd₁ : ¬ m ∣ n.factorization q₁ := (Finset.mem_filter.mp ((hQ_mem q₁).mp hq₁_mem)).2
      have hmod_lt₁ : n.factorization q₁ % m < m := Nat.mod_lt _ (by omega)
      have hr₁ : 1 ≤ m - n.factorization q₁ % m := by omega
      have hhead : terms.head? = some (q₁, m - n.factorization q₁ % m) := by simp [terms, hQ_eq]
      obtain ⟨hA, hh, hl⟩ :=
        isMProductSeq_buildSeq_of_dvd hm hpw hterms hhead hr₁ hlast le_rfl hdvd
      exact lt_of_lt_of_le (hQ_prime q₁ hq₁_mem).pos (le_gBar_of_isMProductSeq hA hh hl)

/-- For $m \ge 2$ and every non-prime $n \in \mathbb{N}$, there exists an $m$-product sequence
starting at $\overline{g_m}(n)$ and ending at $n$. -/
theorem exists_isMProductSeq_gBar {m : ℕ} (hm : 2 ≤ m) {n : ℕ} (hnp : ¬ n.Prime) :
    ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some (gBar m n) ∧ A.getLast? = some n := by
  let S := {k : ℕ | ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some k ∧ A.getLast? = some n}
  have hne : S.Nonempty := by
    rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨0, [0], isMProductSeq_iff.mpr ⟨by simp, by simp,
        ⟨0, by simp [zero_pow (by omega : m ≠ 0)]⟩, fun w ↦ ?_⟩, rfl, rfl⟩
      have hle : ([0] : List ℕ).count w ≤ ([0] : List ℕ).length := List.count_le_length
      simp only [List.length_singleton] at hle; omega
    · by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hpos : 0 < gBar m n := gBar_pos hm hnp hn0
      change 0 < sSup S at hpos
      simp [hemp] at hpos
  exact Nat.sSup_mem hne (bddAbove_gBarSet m n)

/-- Upper-bound characterization of `gBar`: for $m \ge 2$ and non-prime $n$, $\overline{g_m}(n) < k$
holds if and only if no $m$-product sequence ending at $n$ starts at an integer $t \ge k$. -/
theorem gBar_lt_iff {m n k : ℕ} (hm : 2 ≤ m) (hnp : ¬ n.Prime) :
    gBar m n < k ↔
      ¬ ∃ t : ℕ, k ≤ t ∧
        ∃ A : List ℕ, IsMProductSeq m A ∧ A.head? = some t ∧ A.getLast? = some n := by
  constructor
  · rintro hlt ⟨t, hkt, A, hA, hh, hl⟩
    exact not_le_of_gt hlt (le_trans hkt (le_gBar_of_isMProductSeq hA hh hl))
  · intro hnone
    by_contra hge
    exact hnone ⟨gBar m n, le_of_not_gt hge, exists_isMProductSeq_gBar hm hnp⟩

/-- For prime $m$ and nonzero $n \in \mathbb{N} \setminus \mathbb{P}$,
$g_m(\overline{g_m}(n)) = n$. -/
theorem g_gBar_eq {m : ℕ} (hm : m.Prime) {n : ℕ} (hnp : ¬ n.Prime) (hn0 : n ≠ 0) :
    g m (gBar m n) = n := by
  let k := gBar m n
  have hk_pos : 0 < k := gBar_pos hm.two_le hnp hn0
  obtain ⟨A, hA, hA_head, hA_last⟩ := exists_isMProductSeq_gBar hm.two_le hnp
  have hle : g m k ≤ n := g_le_of_isMProductSeq hA hA_head hA_last
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq
  · exfalso
    obtain ⟨B, hB⟩ := exists_isCorrespondingSeq hm.two_le k
    have hv_bounds := hB.isMProductSeq.count_bounds_of_head? hB.head?
    have hv_ndvd : ¬ m ∣ B.count k := by
      intro hd; have := Nat.le_of_dvd (by omega) hd; omega
    have hcop : Nat.Coprime (B.count k) m := (hm.coprime_iff_not_dvd.mpr hv_ndvd).symm
    obtain ⟨q, hq⟩ := exists_add_mul_mod_eq_zero_of_gcd_dvd (s := A.count k) hm.pos
      (by rw [hcop.gcd_eq_one]; exact one_dvd (A.count k))
    obtain ⟨hD, hD_last, ⟨d₁, hD_head, hk_le_d₁⟩, -, hD_cnt⟩ :=
      isMProductSeq_iterMulSeq_of_pos_head_eq_of_getLast_lt hA hB.isMProductSeq hA_head hB.head?
        hk_pos hA_last hB.getLast? hlt q
    change (iterMulSeq m A B q).count k = (A.count k + q * B.count k) % m at hD_cnt
    rw [hq] at hD_cnt
    have hd₁_mem : d₁ ∈ iterMulSeq m A B q := List.mem_of_mem_head? hD_head
    have hk_not_mem : k ∉ iterMulSeq m A B q := List.count_eq_zero.mp hD_cnt
    have hk_lt_d₁ : k < d₁ := lt_of_le_of_ne hk_le_d₁ fun h ↦ hk_not_mem (h ▸ hd₁_mem)
    exact not_le_of_gt hk_lt_d₁ (le_gBar_of_isMProductSeq hD hD_head hD_last)

/-- For prime $m$ and every non-prime $n \in \mathbb{N}$ (including $n = 0$),
$g_m(\overline{g_m}(n)) = n$. -/
theorem g_gBar_eq_of_not_prime {m : ℕ} (hm : m.Prime) {n : ℕ} (hnp : ¬ n.Prime) :
    g m (gBar m n) = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [g_zero hm.two_le]
  · exact g_gBar_eq hm hnp hn0

/-- For prime $m$ and every $n \in \mathbb{N}$, $\overline{g_m}(g_m(n)) = n$. -/
@[simp]
theorem gBar_g_eq {m : ℕ} (hm : m.Prime) (n : ℕ) : gBar m (g m n) = n :=
  g_injective hm (g_gBar_eq_of_not_prime hm (g_not_prime hm.two_le n))

/-- For prime $m$ and every non-prime $y \in \mathbb{N}$, there exists $n \in \mathbb{N}$ such
that $g_m(n) = y$. -/
theorem exists_g_eq_of_not_prime {m : ℕ} (hm : m.Prime) {y : ℕ} (hy : ¬ y.Prime) :
    ∃ n : ℕ, g m n = y :=
  ⟨gBar m y, g_gBar_eq_of_not_prime hm hy⟩

/-- For every prime $m$, $g_m$ maps $\mathbb{N}$ surjectively onto the set
$\mathbb{N} \setminus \mathbb{P}$ of non-prime natural numbers. -/
theorem g_surjOn_nonPrimes {m : ℕ} (hm : m.Prime) :
    Set.SurjOn (g m) Set.univ {n : ℕ | ¬ n.Prime} :=
  fun _ hy ↦ ⟨gBar m _, Set.mem_univ _, g_gBar_eq_of_not_prime hm hy⟩

/-- For every prime $m$, the range of $g_m$ is precisely $\mathbb{N} \setminus \mathbb{P}$. -/
theorem g_range_eq_nonPrimes {m : ℕ} (hm : m.Prime) :
    Set.range (g m) = {n : ℕ | ¬ n.Prime} := by
  ext y
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ g_not_prime hm.two_le n, fun hy ↦ exists_g_eq_of_not_prime hm hy⟩

/-- Explicit bijection $\mathbb{N} \simeq \{n : \mathbb{N} // \neg n.\mathrm{Prime}\}$ induced by
$g_m$ with inverse $\overline{g_m}$ when $m$ is prime. -/
noncomputable def gEquivNonPrimes {m : ℕ} (hm : m.Prime) : ℕ ≃ {n : ℕ // ¬ n.Prime} where
  toFun n := ⟨g m n, g_not_prime hm.two_le n⟩
  invFun y := gBar m y.1
  left_inv n := gBar_g_eq hm n
  right_inv y := Subtype.ext (g_gBar_eq_of_not_prime hm y.2)

/-- Forward evaluation of `gEquivNonPrimes`. -/
@[simp]
theorem gEquivNonPrimes_apply {m : ℕ} (hm : m.Prime) (n : ℕ) :
    (gEquivNonPrimes hm n : ℕ) = g m n := by rfl

/-- Inverse evaluation of `gEquivNonPrimes`. -/
@[simp]
theorem gEquivNonPrimes_symm_apply {m : ℕ} (hm : m.Prime) (y : {n : ℕ // ¬ n.Prime}) :
    (gEquivNonPrimes hm).symm y = gBar m y.1 := by rfl

/-! ### Composite non-bijectivity conjecture and general composite non-injectivity criteria -/

/-- Conjecture that for every composite exponent $m$, the function $g_m$ is neither injective nor
surjective onto $\mathbb{N} \setminus \mathbb{P}$ (Adenwalla, `arXiv:2504.19196v2`). -/
def CompositeNonBijConjecture : Prop :=
  ∀ m : ℕ, m.IsComposite →
    ¬ Function.Injective (g m) ∧ ¬ (∀ y : ℕ, ¬ y.Prime → ∃ n : ℕ, g m n = y)

/-- Definitional unfolding of `CompositeNonBijConjecture`. -/
theorem compositeNonBijConjecture_def :
    CompositeNonBijConjecture =
      (∀ m : ℕ, m.IsComposite →
        ¬ Function.Injective (g m) ∧ ¬ (∀ y : ℕ, ¬ y.Prime → ∃ n : ℕ, g m n = y)) := by
  rfl

/-- Logical characterization of `CompositeNonBijConjecture`. -/
@[simp, grind =]
theorem compositeNonBijConjecture_iff :
    CompositeNonBijConjecture ↔
      ∀ m : ℕ, m.IsComposite →
        ¬ Function.Injective (g m) ∧ ¬ (∀ y : ℕ, ¬ y.Prime → ∃ n : ℕ, g m n = y) := by
  rfl

private theorem g_zero_exp_eq_zero (n : ℕ) : g 0 n = 0 := by
  have hempty :
      {s : ℕ | ∃ A : List ℕ, IsMProductSeq 0 A ∧ A.head? = some n ∧ A.getLast? = some s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro A hA; have := hA.two_le; omega
  rw [g_def, hempty, Nat.sInf_empty]

/-- If $p$ is a prime dividing $m$ and $g_m(k) \ne g_p(k)$ for some $k \in \mathbb{N}$, then $g_m$
is not injective. -/
theorem not_injective_g_of_ne_prime_dvd {p m k : ℕ} (hp : p.Prime) (hdvd : p ∣ m)
    (hne : g m k ≠ g p k) : ¬ Function.Injective (g m) := by
  intro hinj
  rcases eq_or_ne m 0 with rfl | hm0
  · exact absurd (hinj (by rw [g_zero_exp_eq_zero, g_zero_exp_eq_zero] : g 0 0 = g 0 1))
      (by decide)
  · have hm : 2 ≤ m := le_trans hp.two_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)
    have hlt_init : g m k < g p k := lt_of_le_of_ne (g_le_g_of_dvd hp.two_le hdvd k) hne
    suffices hdesc : ∀ v : ℕ, ∀ x : ℕ, g p x = v → g m x < g p x → False from
      hdesc (g p k) k rfl hlt_init
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro x hvx hlt
      obtain ⟨y, hy⟩ := exists_g_eq_of_not_prime hp (g_not_prime hm x)
      have hne_yx : y ≠ x := fun h ↦ by rw [h] at hy; omega
      have hgm_ne : g m y ≠ g m x := fun h ↦ hne_yx (hinj h)
      have hgm_le : g m y ≤ g p y := g_le_g_of_dvd hp.two_le hdvd y
      exact ih (g p y) (by omega) y rfl (by omega)

/-- If $p$ is a prime dividing $m$, then $g_m$ is injective if and only if $g_m(n) = g_p(n)$ for
all $n \in \mathbb{N}$. -/
theorem injective_g_iff_forall_eq_of_prime_dvd {p m : ℕ} (hp : p.Prime) (hdvd : p ∣ m) :
    Function.Injective (g m) ↔ ∀ n : ℕ, g m n = g p n := by
  constructor
  · intro hinj n
    by_contra hne
    exact not_injective_g_of_ne_prime_dvd hp hdvd hne hinj
  · intro hall
    have hfun : g m = g p := funext hall
    exact hfun ▸ g_injective hp

/-- If $m \ge 2$ is not a prime power, then $g_m$ is not injective. -/
theorem not_injective_g_of_not_isPrimePow {m : ℕ} (hm : 2 ≤ m) (hnpow : ¬ IsPrimePow m) :
    ¬ Function.Injective (g m) := by
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨q, hq, hq_dvd, hqp⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ≠ p := by
    by_contra hall
    push Not at hall
    have hm_ne : m ≠ 0 := by omega
    have hk_pos : 1 ≤ m.factorization p :=
      (hp.pow_dvd_iff_le_factorization (k := 1) hm_ne).mp (by simpa using hp_dvd)
    have hm_eq : m = p ^ m.factorization p := by
      apply Nat.factorization_inj hm_ne (pow_ne_zero _ hp.ne_zero)
      ext r
      by_cases hr : r.Prime
      · by_cases hr_dvd : r ∣ m
        · have hrp : r = p := hall r hr hr_dvd
          subst hrp
          simp [hp.factorization_pow]
        · have hf0 : m.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_dvd
          have hrp : r ≠ p := fun h ↦ hr_dvd (h ▸ hp_dvd)
          simp [hf0, hp.factorization_pow, Ne.symm hrp]
      · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
    exact hnpow (hm_eq ▸ hp.prime.isPrimePow.pow (Nat.ne_of_gt hk_pos))
  have hgm_eq : g m (2 ^ q) = 2 ^ q :=
    (g_eq_self_iff hm (2 ^ q)).mpr ⟨2, q, rfl, by rw [Nat.gcd_eq_left hq_dvd]; exact hq.one_lt⟩
  have hgp_ne : g p (2 ^ q) ≠ 2 ^ q := by
    intro hgp_eq
    obtain ⟨a, d, had, hgcd⟩ := (g_eq_self_iff hp.two_le (2 ^ q)).mp hgp_eq
    have hp_dvd_d : p ∣ d := by
      rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_right d p) with h1 | hp_eq
      · omega
      · exact hp_eq ▸ Nat.gcd_dvd_left d p
    have hd_ne0 : d ≠ 0 := by
      rintro rfl
      have hq2 := hq.two_le
      have hpos : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
      simp at had; omega
    have hf2 : (2 ^ q).factorization 2 = (a ^ d).factorization 2 := congrArg (·.factorization 2) had
    simp only [Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.factorization_pow,
      Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf2
    have hp_dvd_q : p ∣ q := dvd_trans hp_dvd_d ⟨a.factorization 2, hf2⟩
    exact hqp ((hq.dvd_iff_eq hp.ne_one).mp hp_dvd_q)
  exact not_injective_g_of_ne_prime_dvd hp hp_dvd (by omega : g m (2 ^ q) ≠ g p (2 ^ q))

/-- If $m \ge 2$ and $g_m$ is not surjective onto $\mathbb{N} \setminus \mathbb{P}$, then $g_m$ is
not injective. -/
theorem not_injective_g_of_not_surjective {m : ℕ} (hm : 2 ≤ m)
    (hnsurj : ¬ ∀ y : ℕ, ¬ y.Prime → ∃ n : ℕ, g m n = y) :
    ¬ Function.Injective (g m) := by
  push Not at hnsurj
  obtain ⟨y, hy_np, hy_none⟩ := hnsurj
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨k, hk⟩ := exists_g_eq_of_not_prime hp hy_np
  exact not_injective_g_of_ne_prime_dvd hp hp_dvd (hk.symm ▸ hy_none k)

/-- Conditional converse under `CompositeNonBijConjecture`: for $m \ge 2$, if $g_m$ is surjective
onto $\mathbb{N} \setminus \mathbb{P}$, then $g_m$ is injective. -/
theorem injective_g_of_surjective_of_compositeNonBijConjecture (hc : CompositeNonBijConjecture)
    {m : ℕ} (hm : 2 ≤ m) (hsurj : ∀ y : ℕ, ¬ y.Prime → ∃ n : ℕ, g m n = y) :
    Function.Injective (g m) := by
  by_cases hp : m.Prime
  · exact g_injective hp
  · exact absurd hsurj (hc m ⟨by omega, hp⟩).2

/-! ### Composite non-bijectivity for $\mathrm{minFac}(m) \in \{2, 3, 5, 7, 11, 17\}$ -/

private def pValAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, p, x => match x % p == 0 with
    | true => 1 + pValAux k p (x / p)
    | false => 0

private def pVal (p x : ℕ) : ℕ := pValAux 6 p x

private def smoothPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]

private theorem prod_map_mul {L : List ℕ} (f₁ f₂ : ℕ → ℕ) :
    (L.map f₁).prod * (L.map f₂).prod = (L.map fun q ↦ f₁ q * f₂ q).prod := by
  induction L with
  | nil => simp
  | cons q rest ih => simp only [List.map_cons, List.prod_cons]; rw [← ih]; ac_rfl

private theorem prod_pow_eq_map {L : List ℕ} (f : ℕ → ℕ) (r : ℕ) :
    (L.map f).prod ^ r = (L.map fun q ↦ f q ^ r).prod := by
  induction L with
  | nil => simp
  | cons q rest ih => simp [mul_pow, ih]

private theorem prod_terms_eq_prod_primes {P : List ℕ} {terms : List (ℕ × ℕ)}
    (hfact : ∀ t ∈ terms, (P.map fun q ↦ q ^ pVal q t.1).prod = t.1) :
    (terms.map fun t ↦ t.1 ^ t.2).prod =
      (P.map fun q ↦ q ^ (terms.map fun t ↦ t.2 * pVal q t.1).sum).prod := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
    have ht : t.1 ^ t.2 = (P.map fun q ↦ q ^ pVal q t.1).prod ^ t.2 :=
      congrArg (· ^ t.2) (hfact t (List.mem_cons_self ..)).symm
    have hrest := ih fun u hu ↦ hfact u (List.mem_cons_of_mem t hu)
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ht, prod_pow_eq_map, hrest, prod_map_mul]
    congr 1; apply List.map_congr_left; intro q _
    rw [← pow_mul, mul_comm (pVal q t.1) t.2, ← pow_add]

private def validSmoothEntry (p y n : ℕ) (terms : List (ℕ × ℕ)) : Bool :=
  match terms.head?, terms.getLast? with
  | some (n₀, r₁), some (s, rₖ) =>
    (n₀ == n) && decide (1 ≤ r₁) && decide (1 ≤ rₖ) && decide (s < y) &&
      decide ((terms.map Prod.fst).Pairwise (· < ·)) &&
      terms.all (fun t ↦ decide (t.2 ≤ p - 1) &&
        ((smoothPrimes.map fun q ↦ q ^ pVal q t.1).prod == t.1)) &&
      smoothPrimes.all (fun q ↦ (terms.map fun t ↦ t.2 * pVal q t.1).sum % p == 0)
  | _, _ => false

private theorem g_lt_of_validSmoothEntry {p y n : ℕ} {terms : List (ℕ × ℕ)}
    (h : validSmoothEntry p y n terms = true) : g p n < y := by
  cases hh : terms.head? with
  | none => simp [validSmoothEntry, hh] at h
  | some p₁ =>
    rcases p₁ with ⟨n₀, r₁⟩
    cases hl : terms.getLast? with
    | none => simp [validSmoothEntry, hh, hl] at h
    | some pₖ =>
      rcases pₖ with ⟨s, rₖ⟩
      simp only [validSmoothEntry, hh, hl, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, hr₁⟩, hrₖ⟩, hs_lt⟩, hpw⟩, hterms⟩, hdvd⟩ := h
      let S : ℕ → ℕ := fun q ↦ (terms.map fun t ↦ t.2 * pVal q t.1).sum
      let R : ℕ := (smoothPrimes.map fun q ↦ q ^ (S q / p)).prod
      have hprod : (terms.map fun t ↦ t.1 ^ t.2).prod = R ^ p := by
        rw [prod_terms_eq_prod_primes (fun t ht ↦ (hterms t ht).2), prod_pow_eq_map]
        congr 1; apply List.map_congr_left; intro q hq
        rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (hdvd q hq))]
      obtain ⟨hA, hA_head, hA_last⟩ := isMProductSeq_buildSeq_of_prod_eq_pow hpw
        (fun t ht ↦ (hterms t ht).1) hh hr₁ hl hrₖ ⟨R, hprod⟩
      exact lt_of_le_of_lt (g_le_of_isMProductSeq hA hA_head hA_last) hs_lt

private def validPrimeGapEntry (y n q j : ℕ) : Bool :=
  decide (q.Prime ∧ 1 ≤ j ∧ q ^ j ∣ n ∧ ¬ q ^ (j + 1) ∣ n ∧ y < n + q)

private theorem lt_g_of_validPrimeGapEntry {m y n q j : ℕ} (hm : 2 ≤ m)
    (hcop : Nat.Coprime j m) (h : validPrimeGapEntry y n q j = true) : y < g m n := by
  simp only [validPrimeGapEntry, decide_eq_true_eq] at h
  obtain ⟨hq, hj, hd1, hd2, hgt⟩ := h
  exact lt_of_lt_of_le hgt (add_prime_le_g hm hq hj hcop (exactPrimePowDvd_iff.mpr ⟨hd1, hd2⟩))

private theorem g_ne_of_interval_tables {m p y J lo hi : ℕ}
    {exc : List ℕ} {smoothTab : List (ℕ × List (ℕ × ℕ))} {gapTab : List (ℕ × ℕ × ℕ)}
    (hm : 2 ≤ m) (hp : 2 ≤ p) (hdvd : p ∣ m)
    (hcop : ∀ j, 1 ≤ j → j ≤ J → Nat.Coprime j m)
    (hsmooth : smoothTab.all (fun e ↦ validSmoothEntry p y e.1 e.2) = true)
    (hgap : gapTab.all (fun e ↦ validPrimeGapEntry y e.1 e.2.1 e.2.2 &&
      decide (e.2.2 ≤ J)) = true)
    (hcov : (List.range' lo (hi + 1 - lo)).all (fun k ↦
      decide (k ∈ exc ∨ k ∈ smoothTab.map Prod.fst ∨ k ∈ gapTab.map Prod.fst)) = true)
    {n : ℕ} (hlo : lo ≤ n) (hhi : n ≤ hi) (hn_exc : n ∉ exc) : g m n ≠ y := by
  have hmem_range : n ∈ List.range' lo (hi + 1 - lo) :=
    List.mem_range'.mpr ⟨n - lo, by omega, by omega⟩
  have hcase := (List.all_eq_true.mp hcov) n hmem_range
  simp only [decide_eq_true_eq] at hcase
  rcases hcase with hexc | hs | hg
  · exact absurd hexc hn_exc
  · obtain ⟨⟨n', terms⟩, he, rfl⟩ := List.mem_map.mp hs
    dsimp only
    have hlt : g p n' < y := g_lt_of_validSmoothEntry ((List.all_eq_true.mp hsmooth) _ he)
    have hle : g m n' ≤ g p n' := g_le_g_of_dvd hp hdvd n'
    omega
  · obtain ⟨⟨n', q, j⟩, he, rfl⟩ := List.mem_map.mp hg
    dsimp only
    have hent := (List.all_eq_true.mp hgap) _ he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hent
    have hj1 : 1 ≤ j := by
      have hv := hent.1; simp only [validPrimeGapEntry, decide_eq_true_eq] at hv; exact hv.2.1
    have hgt : y < g m n' := lt_g_of_validPrimeGapEntry hm (hcop j hj1 hent.2) hent.1
    omega

private def validElimEntry (lo s x q : ℕ) : Bool :=
  decide (q.Prime ∧ q ∣ x ∧ ¬ q ^ 2 ∣ x ∧ x < lo + q ∧ s < x + q)

private theorem subset_of_validElimTable {m n lo s : ℕ} {A U : List ℕ}
    {elimTab : List (ℕ × ℕ)} (hm : 2 ≤ m) (hcorr : IsCorrespondingSeq m n A)
    (hlo : lo ≤ n) (hs : g m n ≤ s)
    (helim : elimTab.all (fun e ↦ validElimEntry lo s e.1 e.2) = true)
    (hcov : (List.range' lo (s + 1 - lo)).all (fun x ↦
      decide (x ∈ U ∨ x ∈ elimTab.map Prod.fst)) = true) :
    ∀ x ∈ A, x ∈ U := by
  intro x hx
  have hbx := hcorr.bounds_of_mem hx
  have hcase := (List.all_eq_true.mp hcov) x (List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩)
  simp only [decide_eq_true_eq] at hcase
  rcases hcase with hxU | hxE
  · exact hxU
  · exfalso
    obtain ⟨⟨x', q⟩, he, rfl⟩ := List.mem_map.mp hxE
    have hv := (List.all_eq_true.mp helim) _ he
    simp only [validElimEntry, decide_eq_true_eq] at hv
    obtain ⟨hq, hd1, hd2, hlt1, hlt2⟩ := hv
    exact not_mem_of_prime_mul_gt_getLast hm hq hcorr.isMProductSeq hcorr.head? hcorr.getLast?
      (exactPrimePowDvd_iff.mpr ⟨by simpa using hd1, hd2⟩) (by omega) (by omega) hx

private theorem dvd_sum_count_pVal_of_subset {m : ℕ} {A U : List ℕ}
    (hA : IsMProductSeq m A) (hpos : ∀ x ∈ A, 0 < x) (hnd : U.Nodup) (hsub : ∀ x ∈ A, x ∈ U)
    {q : ℕ} (hq : q.Prime)
    (hval : U.all (fun x ↦ decide (q ^ pVal q x ∣ x ∧ ¬ q ^ (pVal q x + 1) ∣ x)) = true) :
    m ∣ (U.map fun x ↦ A.count x * pVal q x).sum := by
  have hd := dvd_sum_count_mul_factorization_of_subset hA hpos hnd hsub hq
  have heq : (U.map fun x ↦ A.count x * x.factorization q) =
      (U.map fun x ↦ A.count x * pVal q x) := by
    apply List.map_congr_left; intro x hx
    have hv := (List.all_eq_true.mp hval) x hx
    simp only [decide_eq_true_eq] at hv
    rw [(exactPrimePowDvd_iff.mpr hv).factorization_eq hq]
  exact heq ▸ hd

private theorem g_le_of_smooth_dvd {m n s r₁ rₖ : ℕ} {P xs : List ℕ} {terms : List (ℕ × ℕ)}
    (hxs : terms.map Prod.fst = xs) (hpw : xs.Pairwise (· < ·))
    (hmult : ∀ t ∈ terms, t.2 ≤ m - 1)
    (hhead : terms.head? = some (n, r₁)) (hr₁ : 1 ≤ r₁)
    (hlast : terms.getLast? = some (s, rₖ)) (hrₖ : 1 ≤ rₖ)
    (hfact : xs.all (fun x ↦ (P.map fun q ↦ q ^ pVal q x).prod == x) = true)
    (hdvd : ∀ q ∈ P, m ∣ (terms.map fun t ↦ t.2 * pVal q t.1).sum) :
    g m n ≤ s := by
  let S : ℕ → ℕ := fun q ↦ (terms.map fun t ↦ t.2 * pVal q t.1).sum
  let R : ℕ := (P.map fun q ↦ q ^ (S q / m)).prod
  have hfact' : ∀ t ∈ terms, (P.map fun q ↦ q ^ pVal q t.1).prod = t.1 := fun t ht ↦
    beq_iff_eq.mp ((List.all_eq_true.mp hfact) t.1 (hxs ▸ List.mem_map_of_mem ht))
  have hprod : (terms.map fun t ↦ t.1 ^ t.2).prod = R ^ m := by
    rw [prod_terms_eq_prod_primes hfact', prod_pow_eq_map]
    congr 1; apply List.map_congr_left; intro q hq
    rw [← pow_mul, Nat.div_mul_cancel (hdvd q hq)]
  obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow (hxs.symm ▸ hpw) hmult hhead hr₁
    hlast hrₖ ⟨R, hprod⟩
  exact g_le_of_isMProductSeq hA hh hl

private theorem coprime_up_to_three {m : ℕ} (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (j : ℕ)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3) : Nat.Coprime j m := by
  rcases (by omega : j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl
  · exact Nat.coprime_one_left m
  · exact (Nat.prime_two.coprime_iff_not_dvd).mpr h2
  · exact (Nat.prime_three.coprime_iff_not_dvd).mpr h3

private theorem coprime_one_only {m : ℕ} (j : ℕ) (hj1 : 1 ≤ j) (hjle : j ≤ 1) :
    Nat.Coprime j m := by
  obtain rfl : j = 1 := by omega
  exact Nat.coprime_one_left m

private theorem g_le_two_mul_of_four_le {m : ℕ} (hm : 4 ≤ m) (n : ℕ) : g m n ≤ 2 * n :=
  (g_le_two_mul_iff (by omega) n).mpr
    ⟨fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
     fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega,
     fun h ↦ by have := congrArg Prod.fst h; dsimp at this; omega⟩

private theorem exists_unhit_minFac_two {m : ℕ} (hm : 4 ≤ m) (h2 : 2 ∣ m) :
    ∃ y : ℕ, ¬ y.Prime ∧ ∀ n : ℕ, g m n ≠ y := by
  by_cases h3 : 3 ∣ m
  · refine ⟨35, by decide, fun n hn35 ↦ ?_⟩
    rcases (by omega : n ≤ 17 ∨ (18 ≤ n ∧ n ≤ 35) ∨ 36 ≤ n) with hn17 | ⟨hn18, hn35_le⟩ | hn36
    · have := g_le_two_mul_of_four_le hm n; omega
    · by_cases hexc : n ∈ ([27, 28, 30, 32, 35] : List ℕ)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hexc
        rcases hexc with rfl | h28
        · have hle : g m 27 ≤ 27 := le_trans (g_le_g_of_dvd (by decide : 2 ≤ 3) h3 27)
            (by simpa using (g_pow_self (by decide : 2 ≤ 3) 3).le)
          omega
        · have hn_lo : 28 ≤ n := by rcases h28 with rfl | rfl | rfl | rfl <;> omega
          obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by omega : 2 ≤ m) n
          have hA := hcorr.isMProductSeq
          have hsub : ∀ x ∈ A, x ∈ ([28, 30, 32, 35] : List ℕ) :=
            subset_of_validElimTable (elimTab := [(29, 29), (31, 31), (33, 11), (34, 17)])
              (by omega) hcorr hn_lo hn35.le (by decide) (by decide)
          have hpos := hcorr.pos_of_pos (by omega)
          have hd3 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_three
            (by decide)
          have hd5 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub
            (by norm_num : (5 : ℕ).Prime) (by decide)
          change m ∣ A.count 28 * 0 + (A.count 30 * 1 + (A.count 32 * 0 + (A.count 35 * 0 + 0)))
            at hd3
          change m ∣ A.count 28 * 0 + (A.count 30 * 1 + (A.count 32 * 0 + (A.count 35 * 1 + 0)))
            at hd5
          have hc30 : A.count 30 = 0 :=
            Nat.eq_zero_of_dvd_of_lt (by simpa using hd3) (hA.count_lt 30)
          rw [hc30] at hd5
          have hc35 : A.count 35 = 0 :=
            Nat.eq_zero_of_dvd_of_lt (by simpa using hd5) (hA.count_lt 35)
          exact absurd (hn35 ▸ hcorr.getLast_mem) (List.count_eq_zero.mp hc35)
      · exact g_ne_of_interval_tables (J := 1) (lo := 18) (hi := 35) (exc := [27, 28, 30, 32, 35])
          (smoothTab := [(18, [(18, 1), (32, 1)]), (20, [(20, 1), (24, 1), (30, 1)]),
            (21, [(21, 1), (27, 1), (28, 1)]), (22, [(22, 1), (24, 1), (33, 1)]),
            (24, [(24, 1), (27, 1), (32, 1)]), (25, [(25, 1)])])
          (gapTab := [(19, 19, 1), (23, 23, 1), (26, 13, 1), (29, 29, 1), (31, 31, 1),
            (33, 11, 1), (34, 17, 1)])
          (by omega) (by decide) h2 coprime_one_only (by decide) (by decide) (by decide)
          hn18 hn35_le hexc hn35
    · have := le_g (by omega : 2 ≤ m) n; omega
  · refine ⟨8, by decide, fun n hn8 ↦ ?_⟩
    rcases (by omega : n ≤ 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n) with
      hn3 | rfl | rfl | rfl | rfl | rfl | hn9
    · have := g_le_two_mul_of_four_le hm n; omega
    · rw [g_four_of_even (by omega) h2] at hn8; omega
    · rw [g_five (by omega)] at hn8; omega
    · rw [g_six_of_ne (by omega) (by omega) (by omega) (by omega)] at hn8; omega
    · rw [g_seven (by omega)] at hn8; omega
    · obtain ⟨a, d, had, hgcd⟩ := (g_eq_self_iff (by omega) 8).mp hn8
      have hf2 : (8 : ℕ).factorization 2 = (a ^ d).factorization 2 :=
        congrArg (·.factorization 2) had
      have h8f : (8 : ℕ).factorization 2 = 3 :=
        (exactPrimePowDvd_iff.mpr (by decide : 2 ^ 3 ∣ 8 ∧ ¬ 2 ^ 4 ∣ 8)).factorization_eq
          Nat.prime_two
      simp only [h8f, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hf2
      have hgcd_dvd3 : Nat.gcd d m ∣ 3 := dvd_trans (Nat.gcd_dvd_left d m) ⟨a.factorization 2, hf2⟩
      rcases Nat.prime_three.eq_one_or_self_of_dvd _ hgcd_dvd3 with h1 | h3eq
      · omega
      · exact h3 (h3eq ▸ Nat.gcd_dvd_right d m)
    · have := le_g (by omega : 2 ≤ m) n; omega

private theorem exists_unhit_minFac_three {m : ℕ} (hm : 9 ≤ m) (h3 : 3 ∣ m) (h2 : ¬ 2 ∣ m) :
    ∃ y : ℕ, ¬ y.Prime ∧ ∀ n : ℕ, g m n ≠ y := by
  refine ⟨12, by decide, fun n hn12 ↦ ?_⟩
  rcases (by omega : n ≤ 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 11 ∨
      (9 ≤ n ∧ n ≤ 12) ∨ 13 ≤ n) with
    hn5 | rfl | rfl | rfl | rfl | rfl | ⟨hn9, _⟩ | hn13
  · have := g_le_two_mul_of_four_le (by omega : 4 ≤ m) n; omega
  · rw [g_six_of_ne (by omega) (by omega) (by omega) (by omega)] at hn12; omega
  · rw [g_seven (by omega)] at hn12; omega
  · have hle : g m 8 ≤ 8 := le_trans (g_le_g_of_dvd (by decide : 2 ≤ 3) h3 8)
      (by simpa using (g_pow_self (by decide : 2 ≤ 3) 2).le)
    omega
  · exact absurd hn12 (lt_g_of_validPrimeGapEntry (by omega) (Nat.coprime_one_left m)
      (q := 5) (j := 1) (by decide)).ne'
  · exact absurd hn12 (lt_g_of_validPrimeGapEntry (by omega) (Nat.coprime_one_left m)
      (q := 11) (j := 1) (by decide)).ne'
  · obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by omega : 2 ≤ m) n
    have hA := hcorr.isMProductSeq
    have hsub : ∀ x ∈ A, x ∈ ([9, 12] : List ℕ) :=
      subset_of_validElimTable (elimTab := [(10, 5), (11, 11)])
        (by omega) hcorr hn9 hn12.le (by decide) (by decide)
    have hd2 := dvd_sum_count_pVal_of_subset hA (hcorr.pos_of_pos (by omega)) (by decide) hsub
      Nat.prime_two (by decide)
    change m ∣ A.count 9 * 0 + (A.count 12 * 2 + 0) at hd2
    have hcop2 : Nat.Coprime 2 m := (Nat.prime_two.coprime_iff_not_dvd).mpr h2
    have hc12 : A.count 12 = 0 := Nat.eq_zero_of_dvd_of_lt
      (hcop2.symm.dvd_of_dvd_mul_left (by simpa [mul_comm] using hd2)) (hA.count_lt 12)
    exact absurd (hn12 ▸ hcorr.getLast_mem) (List.count_eq_zero.mp hc12)
  · have := le_g (by omega : 2 ≤ m) n; omega

private theorem exists_unhit_minFac_five {m : ℕ} (hm : 25 ≤ m) (h5 : 5 ∣ m) (h2 : ¬ 2 ∣ m) :
    ∃ y : ℕ, ¬ y.Prime ∧ ∀ n : ℕ, g m n ≠ y := by
  refine ⟨25, by decide, fun n hn25 ↦ ?_⟩
  rcases (by omega : n ≤ 12 ∨ (13 ≤ n ∧ n ≤ 25) ∨ 26 ≤ n) with hn12 | ⟨hn13, hn25_le⟩ | hn26
  · have := g_le_two_mul_of_four_le (by omega : 4 ≤ m) n; omega
  · by_cases hexc : n ∈ ([16, 20, 24, 25] : List ℕ)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hexc
      rcases hexc with rfl | h20
      · obtain ⟨d, rfl⟩ : ∃ d, m = d + 25 := Nat.exists_eq_add_of_le' hm
        have hle : g (d + 25) 16 ≤ 24 := g_le_of_smooth_dvd (P := [2, 3]) (xs := [16, 18, 24])
          (terms := [(16, 5), (18, 4), (24, d + 17)]) rfl (by decide)
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl <;> omega)
          rfl (by omega) rfl (by omega) (by decide)
          (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl
              · exact ⟨3, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
              · exact ⟨1, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩)
        omega
      · have hn_lo : 20 ≤ n := by rcases h20 with rfl | rfl | rfl <;> omega
        obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by omega : 2 ≤ m) n
        have hA := hcorr.isMProductSeq
        have hsub : ∀ x ∈ A, x ∈ ([20, 24, 25] : List ℕ) :=
          subset_of_validElimTable (elimTab := [(21, 7), (22, 11), (23, 23)])
            (by omega) hcorr hn_lo hn25.le (by decide) (by decide)
        have hpos := hcorr.pos_of_pos (by omega)
        have hd3 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_three
          (by decide)
        have hd2 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_two (by decide)
        have hd5 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub
          (by norm_num : (5 : ℕ).Prime) (by decide)
        change m ∣ A.count 20 * 0 + (A.count 24 * 1 + (A.count 25 * 0 + 0)) at hd3
        change m ∣ A.count 20 * 2 + (A.count 24 * 3 + (A.count 25 * 0 + 0)) at hd2
        change m ∣ A.count 20 * 1 + (A.count 24 * 0 + (A.count 25 * 2 + 0)) at hd5
        have hcop2 : Nat.Coprime 2 m := (Nat.prime_two.coprime_iff_not_dvd).mpr h2
        have hc24 : A.count 24 = 0 :=
          Nat.eq_zero_of_dvd_of_lt (by simpa using hd3) (hA.count_lt 24)
        rw [hc24] at hd2
        have hc20 : A.count 20 = 0 := Nat.eq_zero_of_dvd_of_lt
          (hcop2.symm.dvd_of_dvd_mul_left (by simpa [mul_comm] using hd2)) (hA.count_lt 20)
        rw [hc20] at hd5
        have hc25 : A.count 25 = 0 := Nat.eq_zero_of_dvd_of_lt
          (hcop2.symm.dvd_of_dvd_mul_left (by simpa [mul_comm] using hd5)) (hA.count_lt 25)
        exact absurd (hn25 ▸ hcorr.getLast_mem) (List.count_eq_zero.mp hc25)
    · exact g_ne_of_interval_tables (J := 1) (lo := 13) (hi := 25) (exc := [16, 20, 24, 25])
        (smoothTab := [(14, [(14, 1), (16, 4), (18, 3), (21, 4)]),
          (15, [(15, 1), (18, 2), (20, 4)]), (18, [(18, 1), (24, 3)])])
        (gapTab := [(13, 13, 1), (17, 17, 1), (19, 19, 1), (21, 7, 1), (22, 11, 1), (23, 23, 1)])
        (by omega) (by decide) h5 coprime_one_only (by decide) (by decide) (by decide)
        hn13 hn25_le hexc hn25
  · have := le_g (by omega : 2 ≤ m) n; omega

private theorem exists_unhit_eleven_dvd {m : ℕ} (hm : 12 ≤ m) (h11 : 11 ∣ m)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) : ∃ y : ℕ, ¬ y.Prime ∧ ∀ n : ℕ, g m n ≠ y := by
  refine ⟨49, by decide, fun n hn49 ↦ ?_⟩
  rcases (by omega : n ≤ 24 ∨ (25 ≤ n ∧ n ≤ 49) ∨ 50 ≤ n) with hn24 | ⟨hn25, hn49_le⟩ | hn50
  · have := g_le_two_mul_of_four_le (by omega : 4 ≤ m) n; omega
  · by_cases hexc : n ∈ ([36, 42, 48] : List ℕ)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hexc
      rcases hexc with rfl | rfl | rfl
      · obtain ⟨d, rfl⟩ : ∃ d, m = d + 12 := Nat.exists_eq_add_of_le' hm
        have hle : g (d + 12) 36 ≤ 48 := g_le_of_smooth_dvd (P := [2, 3, 5])
          (xs := [36, 40, 45, 48]) (terms := [(36, 11), (40, 6), (45, d + 6), (48, d + 2)])
          rfl (by decide)
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl | rfl <;> omega)
          rfl (by omega) rfl (by omega) (by decide)
          (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl
              · exact ⟨4, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
              · exact ⟨3, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
              · exact ⟨1, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩)
        omega
      · obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by omega : 2 ≤ m) 42
        have hA := hcorr.isMProductSeq
        have hsub : ∀ x ∈ A, x ∈ ([42, 48, 49] : List ℕ) :=
          subset_of_validElimTable (elimTab := [(43, 43), (44, 11), (45, 5), (46, 23), (47, 47)])
            (by omega) hcorr le_rfl hn49.le (by decide) (by decide)
        have hpos := hcorr.pos_of_pos (by decide)
        have hd2 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_two (by decide)
        have hd3 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_three
          (by decide)
        change m ∣ A.count 42 * 1 + (A.count 48 * 4 + (A.count 49 * 0 + 0)) at hd2
        change m ∣ A.count 42 * 1 + (A.count 48 * 1 + (A.count 49 * 0 + 0)) at hd3
        have hd_diff : m ∣ (A.count 42 + A.count 48) + 3 * A.count 48 := by
          convert hd2 using 1; ring
        have hcop3 : Nat.Coprime 3 m := (Nat.prime_three.coprime_iff_not_dvd).mpr h3
        have hc48 : A.count 48 = 0 := Nat.eq_zero_of_dvd_of_lt
          (hcop3.symm.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right (by simpa using hd3)).mpr
            hd_diff)) (hA.count_lt 48)
        rw [hc48] at hd3
        have hc42 : A.count 42 = 0 :=
          Nat.eq_zero_of_dvd_of_lt (by simpa using hd3) (hA.count_lt 42)
        exact absurd hcorr.head_mem (List.count_eq_zero.mp hc42)
      · rw [g_fortyEight_of_eleven_dvd (by omega) h11] at hn49; omega
    · exact g_ne_of_interval_tables (J := 3) (lo := 25) (hi := 49) (exc := [36, 42, 48])
        (smoothTab := [(25, [(25, 1), (27, 5), (45, 9)]),
          (26, [(26, 1), (27, 4), (32, 2), (39, 10)]), (27, [(27, 1), (32, 5), (36, 4)]),
          (28, [(28, 1), (30, 10), (42, 10), (45, 1)]),
          (30, [(30, 1), (32, 5), (36, 5), (40, 10)]), (32, [(32, 1), (36, 10), (48, 2)]),
          (33, [(33, 1), (36, 10), (44, 10), (48, 1)]),
          (35, [(35, 1), (40, 4), (42, 10), (45, 6)]), (40, [(40, 1), (45, 10), (48, 2)])])
        (gapTab := [(29, 29, 1), (31, 31, 1), (34, 17, 1), (37, 37, 1), (38, 19, 1),
          (39, 13, 1), (41, 41, 1), (43, 43, 1), (44, 11, 1), (45, 5, 1), (46, 23, 1),
          (47, 47, 1), (49, 7, 2)])
        (by omega) (by decide) h11 (coprime_up_to_three h2 h3)
        (by decide) (by decide) (by decide) hn25 hn49_le hexc hn49
  · have := le_g (by omega : 2 ≤ m) n; omega

private theorem exists_unhit_minFac_seven {m : ℕ} (hm : 49 ≤ m) (h7 : 7 ∣ m)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) : ∃ y : ℕ, ¬ y.Prime ∧ ∀ n : ℕ, g m n ≠ y := by
  by_cases h11 : 11 ∣ m
  · exact exists_unhit_eleven_dvd (by omega) h11 h2 h3
  · refine ⟨63, by decide, fun n hn63 ↦ ?_⟩
    rcases (by omega : n ≤ 31 ∨ (32 ≤ n ∧ n ≤ 63) ∨ 64 ≤ n) with hn31 | ⟨hn32, hn63_le⟩ | hn64
    · have := g_le_two_mul_of_four_le (by omega : 4 ≤ m) n; omega
    · by_cases hexc : n ∈ ([49, 54, 56] : List ℕ)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hexc
        rcases hexc with rfl | h54
        · obtain ⟨d, rfl⟩ : ∃ d, m = d + 49 := Nat.exists_eq_add_of_le' hm
          have hle : g (d + 49) 49 ≤ 60 := g_le_of_smooth_dvd (P := [2, 3, 5, 7])
            (xs := [49, 50, 54, 56, 60])
            (terms := [(49, 7), (50, d + 31), (54, d + 37), (56, d + 35), (60, 36)])
            rfl (by decide)
            (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
                rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega)
            rfl (by omega) rfl (by omega) (by decide)
            (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · exact ⟨5, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
                · exact ⟨3, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
                · exact ⟨2, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
                · exact ⟨1, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩)
          omega
        · have hn_lo : 54 ≤ n := by rcases h54 with rfl | rfl <;> omega
          obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq (by omega : 2 ≤ m) n
          have hA := hcorr.isMProductSeq
          have hsub : ∀ x ∈ A, x ∈ ([54, 56, 60, 63] : List ℕ) :=
            subset_of_validElimTable
              (elimTab := [(55, 11), (57, 19), (58, 29), (59, 59), (61, 61), (62, 31)])
              (by omega) hcorr hn_lo hn63.le (by decide) (by decide)
          have hpos := hcorr.pos_of_pos (by omega)
          have hd5 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub
            (by norm_num : (5 : ℕ).Prime) (by decide)
          have hd2 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_two
            (by decide)
          have hd3 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_three
            (by decide)
          have hd7 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub
            (by norm_num : (7 : ℕ).Prime) (by decide)
          change m ∣ A.count 54 * 0 + (A.count 56 * 0 + (A.count 60 * 1 + (A.count 63 * 0 + 0)))
            at hd5
          change m ∣ A.count 54 * 1 + (A.count 56 * 3 + (A.count 60 * 2 + (A.count 63 * 0 + 0)))
            at hd2
          change m ∣ A.count 54 * 3 + (A.count 56 * 0 + (A.count 60 * 1 + (A.count 63 * 2 + 0)))
            at hd3
          change m ∣ A.count 54 * 0 + (A.count 56 * 1 + (A.count 60 * 0 + (A.count 63 * 1 + 0)))
            at hd7
          have hc60 : A.count 60 = 0 :=
            Nat.eq_zero_of_dvd_of_lt (by simpa using hd5) (hA.count_lt 60)
          rw [hc60] at hd2 hd3
          have hd_comb : m ∣ 6 * (A.count 56 + A.count 63) + 11 * A.count 54 := by
            convert dvd_add (dvd_mul_of_dvd_right hd2 2) (dvd_mul_of_dvd_right hd3 3) using 1; ring
          have hd_11c54 : m ∣ 11 * A.count 54 := (Nat.dvd_add_iff_right
            (dvd_mul_of_dvd_right (by simpa using hd7) 6)).mpr hd_comb
          have hcop11 : Nat.Coprime 11 m :=
            ((by norm_num : (11 : ℕ).Prime).coprime_iff_not_dvd).mpr h11
          have hc54 : A.count 54 = 0 :=
            Nat.eq_zero_of_dvd_of_lt (hcop11.symm.dvd_of_dvd_mul_left hd_11c54) (hA.count_lt 54)
          rw [hc54] at hd2
          have hcop3 : Nat.Coprime 3 m := (Nat.prime_three.coprime_iff_not_dvd).mpr h3
          have hc56 : A.count 56 = 0 := Nat.eq_zero_of_dvd_of_lt
            (hcop3.symm.dvd_of_dvd_mul_left (by simpa [mul_comm] using hd2)) (hA.count_lt 56)
          rcases h54 with rfl | rfl
          · exact absurd hcorr.head_mem (List.count_eq_zero.mp hc54)
          · exact absurd hcorr.head_mem (List.count_eq_zero.mp hc56)
      · exact g_ne_of_interval_tables (J := 1) (lo := 32) (hi := 63) (exc := [49, 54, 56])
          (smoothTab := [(32, [(32, 1), (36, 2), (48, 3)]), (33, [(33, 1), (44, 6), (54, 2)]),
            (34, [(34, 1), (36, 2), (48, 4), (51, 6)]), (35, [(35, 1), (50, 3), (56, 6)]),
            (36, [(36, 1), (42, 5), (49, 1)]), (38, [(38, 1), (40, 6), (57, 6), (60, 1)]),
            (39, [(39, 1), (52, 6), (54, 2)]), (40, [(40, 1), (44, 6), (50, 6), (55, 1)]),
            (42, [(42, 1), (54, 2), (56, 6)]), (44, [(44, 1), (48, 6), (55, 6), (60, 1)]),
            (45, [(45, 1), (50, 3), (54, 4)]), (48, [(48, 1), (49, 1), (54, 2), (56, 5)]),
            (50, [(50, 1), (54, 3), (60, 5)])])
          (gapTab := [(37, 37, 1), (41, 41, 1), (43, 43, 1), (46, 23, 1), (47, 47, 1),
            (51, 17, 1), (52, 13, 1), (53, 53, 1), (55, 11, 1), (57, 19, 1), (58, 29, 1),
            (59, 59, 1), (60, 5, 1), (61, 61, 1), (62, 31, 1), (63, 7, 1)])
          (by omega) (by decide) h7 coprime_one_only
          (by decide) (by decide) (by decide) hn32 hn63_le hexc hn63
    · have := le_g (by omega : 2 ≤ m) n; omega

private theorem exists_unhit_minFac_seventeen {m : ℕ} (hm : 35 ≤ m) (h17 : 17 ∣ m)
    (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h11 : ¬ 11 ∣ m) :
    ∃ y : ℕ, ¬ y.Prime ∧ ∀ n : ℕ, g m n ≠ y := by
  refine ⟨54, by decide, fun n hn54 ↦ ?_⟩
  rcases (by omega : n ≤ 26 ∨ (27 ≤ n ∧ n ≤ 54) ∨ 55 ≤ n) with hn26 | ⟨hn27, hn54_le⟩ | hn55
  · have := g_le_two_mul_of_four_le (by omega : 4 ≤ m) n; omega
  · by_cases hexc : n ∈ ([42, 48] : List ℕ)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hexc
      rcases hexc with rfl | rfl
      · obtain ⟨d, rfl⟩ : ∃ d, m = d + 35 := Nat.exists_eq_add_of_le' hm
        have hle : g (d + 35) 42 ≤ 50 := g_le_of_smooth_dvd (P := [2, 3, 5, 7])
          (xs := [42, 45, 48, 49, 50])
          (terms := [(42, 34), (45, d + 23), (48, d + 25), (49, d + 18), (50, 6)])
          rfl (by decide)
          (by intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
              rcases ht with rfl | rfl | rfl | rfl | rfl <;> omega)
          rfl (by omega) rfl (by omega) (by decide)
          (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl
              · exact ⟨4, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
              · exact ⟨3, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
              · exact ⟨1, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
              · exact ⟨2, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩)
        omega
      · rw [g_fortyEight_of_odd_of_not_eleven_dvd_of_ne (by omega) h2 h11 (by omega) (by omega)]
          at hn54
        omega
    · exact g_ne_of_interval_tables (J := 3) (lo := 27) (hi := 54) (exc := [42, 48])
        (smoothTab := [(27, [(27, 1), (32, 4), (36, 7)]), (28, [(28, 1), (32, 3), (49, 8)]),
          (30, [(30, 1), (32, 4), (36, 8), (40, 16)]), (32, [(32, 1), (36, 15), (48, 4)]),
          (33, [(33, 1), (36, 16), (44, 16), (48, 1)]),
          (34, [(34, 1), (36, 15), (48, 5), (51, 16)]),
          (35, [(35, 1), (40, 16), (42, 16), (48, 1)]), (36, [(36, 1), (42, 15), (49, 1)]),
          (39, [(39, 1), (40, 16), (45, 1), (48, 14), (52, 16)]),
          (40, [(40, 1), (42, 15), (45, 16), (48, 4), (49, 1)]),
          (45, [(45, 1), (48, 15), (50, 8)])])
        (gapTab := [(29, 29, 1), (31, 31, 1), (37, 37, 1), (38, 19, 1), (41, 41, 1),
          (43, 43, 1), (44, 11, 1), (46, 23, 1), (47, 47, 1), (49, 7, 2), (50, 5, 2),
          (51, 17, 1), (52, 13, 1), (53, 53, 1), (54, 3, 3)])
        (by omega) (by decide) h17 (coprime_up_to_three h2 h3)
        (by decide) (by decide) (by decide) hn27 hn54_le hexc hn54
  · have := le_g (by omega : 2 ≤ m) n; omega

/-- If $m$ is composite and its smallest prime factor $\mathrm{minFac}(m)$ belongs to
$\{2, 3, 5, 7, 11, 17\}$, then $g_m$ is neither surjective onto $\mathbb{N} \setminus \mathbb{P}$
nor injective. -/
theorem not_surjective_and_not_injective_of_minFac_mem {m : ℕ} (hm : m.IsComposite)
    (hmin : m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 5 ∨
      m.minFac = 7 ∨ m.minFac = 11 ∨ m.minFac = 17) :
    ¬ (∀ y : ℕ, ¬ y.Prime → ∃ n : ℕ, g m n = y) ∧ ¬ Function.Injective (g m) := by
  have hm4 : 4 ≤ m := hm.four_le
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hm.2
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hnot_dvd_of_lt : ∀ q : ℕ, 2 ≤ q → q < m.minFac → ¬ q ∣ m := fun q hq2 hlt hd ↦
    not_le_of_gt hlt (Nat.minFac_le_of_dvd hq2 hd)
  obtain ⟨y, hy_np, hy_none⟩ : ∃ y : ℕ, ¬ y.Prime ∧ ∀ n : ℕ, g m n ≠ y := by
    rcases hmin with h | h | h | h | h | h
    · rw [h] at hdvd; exact exists_unhit_minFac_two hm4 hdvd
    · have h2 : ¬ 2 ∣ m := hnot_dvd_of_lt 2 le_rfl (by omega)
      rw [h] at hdvd hsq; exact exists_unhit_minFac_three (by omega) hdvd h2
    · have h2 : ¬ 2 ∣ m := hnot_dvd_of_lt 2 le_rfl (by omega)
      rw [h] at hdvd hsq; exact exists_unhit_minFac_five (by omega) hdvd h2
    · have h2 : ¬ 2 ∣ m := hnot_dvd_of_lt 2 le_rfl (by omega)
      have h3 : ¬ 3 ∣ m := hnot_dvd_of_lt 3 (by decide) (by omega)
      rw [h] at hdvd hsq; exact exists_unhit_minFac_seven (by omega) hdvd h2 h3
    · have h2 : ¬ 2 ∣ m := hnot_dvd_of_lt 2 le_rfl (by omega)
      have h3 : ¬ 3 ∣ m := hnot_dvd_of_lt 3 (by decide) (by omega)
      rw [h] at hdvd hsq; exact exists_unhit_eleven_dvd (by omega) hdvd h2 h3
    · have h2 : ¬ 2 ∣ m := hnot_dvd_of_lt 2 le_rfl (by omega)
      have h3 : ¬ 3 ∣ m := hnot_dvd_of_lt 3 (by decide) (by omega)
      have h11 : ¬ 11 ∣ m := hnot_dvd_of_lt 11 (by decide) (by omega)
      rw [h] at hdvd hsq; exact exists_unhit_minFac_seventeen (by omega) hdvd h2 h3 h11
  have hnsurj : ¬ ∀ y : ℕ, ¬ y.Prime → ∃ n : ℕ, g m n = y := fun hsurj ↦
    let ⟨n, hn⟩ := hsurj y hy_np; hy_none n hn
  exact ⟨hnsurj, not_injective_g_of_not_surjective (by omega) hnsurj⟩

/-! ### Prime-square collision conjecture and conditional $g_{4t}$ collisions -/

/-- Conjecture that for every prime $p$, there exists $r \ne 2^p$ satisfying $g_{p^2}(r) = 2^p$
(Adenwalla, `arXiv:2504.19196v2`). -/
def PrimeSqCollisionConjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, r ≠ 2 ^ p ∧ g (p ^ 2) r = 2 ^ p

/-- Definitional unfolding of `PrimeSqCollisionConjecture`. -/
theorem primeSqCollisionConjecture_def :
    PrimeSqCollisionConjecture =
      (∀ p : ℕ, p.Prime → ∃ r : ℕ, r ≠ 2 ^ p ∧ g (p ^ 2) r = 2 ^ p) := by rfl

/-- Logical characterization of `PrimeSqCollisionConjecture`. -/
@[simp, grind =]
theorem primeSqCollisionConjecture_iff :
    PrimeSqCollisionConjecture ↔
      ∀ p : ℕ, p.Prime → ∃ r : ℕ, r ≠ 2 ^ p ∧ g (p ^ 2) r = 2 ^ p := by rfl

/-- Under `PrimeSqCollisionConjecture`, $g_{p^k}$ is not injective for every prime $p$ and every
exponent $k > 1$. -/
theorem not_injective_g_pow_of_primeSqCollisionConjecture (hc : PrimeSqCollisionConjecture)
    {p k : ℕ} (hp : p.Prime) (hk : 1 < k) : ¬ Function.Injective (g (p ^ k)) := by
  obtain ⟨r, hr_ne, hr_eq⟩ := hc p hp
  have hp2 : 2 ≤ p ^ 2 := by have := hp.two_le; nlinarith
  have hg_pow : g p (2 ^ p) = 2 ^ p := g_pow_self hp.two_le 2
  have hgp_ne : g p r ≠ 2 ^ p := fun h ↦ hr_ne (g_injective hp (h.trans hg_pow.symm))
  have hgp_le := g_le_g_of_dvd hp.two_le (dvd_pow_self p (by decide : 2 ≠ 0)) r
  have hgpk_le : g (p ^ k) r ≤ 2 ^ p := hr_eq ▸ g_le_g_of_dvd hp2 (Nat.pow_dvd_pow p hk) r
  exact not_injective_g_of_ne_prime_dvd (k := r) hp (dvd_pow_self p (by omega)) (by omega)

/-- For every $t \ge 1$ and $a \in \mathbb{N}$ such that $p = a^2 + 1$ is prime,
$g_{4t}(a^2(a^2 + 1)) = (a^2 + 1)^2 = g_{4t}((a^2 + 1)^2)$. -/
theorem g_four_mul_sq_mul_prime {t a : ℕ} (ht : 1 ≤ t) (hp : (a ^ 2 + 1).Prime) :
    g (4 * t) (a ^ 2 * (a ^ 2 + 1)) = (a ^ 2 + 1) ^ 2 ∧
      g (4 * t) ((a ^ 2 + 1) ^ 2) = (a ^ 2 + 1) ^ 2 := by
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact absurd hp (by decide)
  let p := a ^ 2 + 1
  have hm : 2 ≤ 4 * t := by omega
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · have hlt : a ^ 2 * p < p ^ 2 := by dsimp [p]; nlinarith
    have hprod : (a ^ 2 * p) ^ (2 * t) * ((p ^ 2) ^ t * 1) = (a * p) ^ (4 * t) := by
      rw [mul_one, mul_pow, ← pow_mul, ← pow_mul, mul_assoc (a ^ (2 * (2 * t))), ← pow_add,
        show 2 * (2 * t) = 4 * t by ring, show 2 * t + 2 * t = 4 * t by ring, mul_pow]
    obtain ⟨hA, hh, hl⟩ := isMProductSeq_buildSeq_of_prod_eq_pow
      (terms := [(a ^ 2 * p, 2 * t), (p ^ 2, t)]) (by simp [hlt])
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> omega)
      rfl (by omega) rfl ht ⟨a * p, hprod⟩
    exact g_le_of_isMProductSeq hA hh hl
  · have hexact : ExactPrimePowDvd p 1 (a ^ 2 * p) := by
      simpa using exactPrimePowDvd_mul_prime_pow (k := 1) hp (by simp)
    have hge := add_prime_le_g hm hp le_rfl (Nat.coprime_one_left (4 * t)) hexact
    exact le_trans (by dsimp [p]; ring_nf; rfl) hge
  · exact (g_eq_self_iff hm (p ^ 2)).mpr ⟨p, 2, rfl, by
      rw [Nat.gcd_eq_left (⟨2 * t, by ring⟩ : 2 ∣ 4 * t)]; decide⟩

/-- Collision phrasing $g_{4t}(p(p - 1)) = g_{4t}(p^2)$ for primes of the form $p = a^2 + 1$ and
$t \ge 1$. -/
theorem g_four_mul_pred_prime_mul_sq {t a : ℕ} (ht : 1 ≤ t) (hp : (a ^ 2 + 1).Prime) :
    g (4 * t) ((a ^ 2 + 1) * (a ^ 2 + 1 - 1)) = g (4 * t) ((a ^ 2 + 1) ^ 2) := by
  obtain ⟨h1, h2⟩ := g_four_mul_sq_mul_prime ht hp
  rw [show (a ^ 2 + 1) * (a ^ 2 + 1 - 1) = a ^ 2 * (a ^ 2 + 1) by simp [mul_comm], h1, h2]

/-- If there are infinitely many natural numbers $a$ for which $a^2 + 1$ is prime, then for every
$t \ge 1$ there are infinitely many distinct pairs $(n, n') \in \mathbb{N}^2$ satisfying
$g_{4t}(n) = g_{4t}(n')$. -/
theorem infinite_collision_pairs_of_infinite_sq_add_one_prime
    (hinf : {a : ℕ | (a ^ 2 + 1).Prime}.Infinite) {t : ℕ} (ht : 1 ≤ t) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ g (4 * t) p.1 = g (4 * t) p.2}.Infinite := by
  let f : ℕ → ℕ × ℕ := fun a ↦ (a ^ 2 * (a ^ 2 + 1), (a ^ 2 + 1) ^ 2)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hsq := Nat.pow_left_injective (by decide : 2 ≠ 0) (congrArg Prod.snd hab)
    exact Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : a ^ 2 = b ^ 2)
  refine (hinf.image hf_inj.injOn).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact absurd ha (by decide)
  obtain ⟨hg1, hg2⟩ := g_four_mul_sq_mul_prime ht ha
  exact ⟨by dsimp [f]; nlinarith, hg1.trans hg2.symm⟩

/-- Conditional corollary under Bunyakovsky's conjecture: for every $t \ge 1$, there are infinitely
many distinct pairs $(n, n') \in \mathbb{N}^2$ satisfying $g_{4t}(n) = g_{4t}(n')$. -/
theorem infinite_collision_pairs_of_bunyakovsky (hB : Polynomial.BunyakovskyConjecture)
    {t : ℕ} (ht : 1 ≤ t) :
    {p : ℕ × ℕ | p.1 ≠ p.2 ∧ g (4 * t) p.1 = g (4 * t) p.2}.Infinite :=
  infinite_collision_pairs_of_infinite_sq_add_one_prime hB.landau_sq_add_one ht

/-! ### Divisor-count bound on fiber cardinality $k(m) < d(m)$ and tightness -/

/-- For every exponent $m \ge 2$, any strictly increasing $k$-tuple $n_0 < \dots < n_{k-1}$ on
which $g_m$ is constant has length strictly less than the number $d(m)$ of divisors of $m$. -/
theorem card_preimage_lt_divisors {m k : ℕ} (hm : 2 ≤ m) {n : Fin k → ℕ}
    (hstrict : StrictMono n) (hconst : ∀ i j : Fin k, g m (n i) = g m (n j)) :
    k < m.divisors.card := by
  have hmem1 : 1 ∈ m.divisors := Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
  have hmem_m : m ∈ m.divisors := Nat.mem_divisors_self m (by omega)
  have hcard2 : 2 ≤ m.divisors.card := by
    have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      exact hx.elim (· ▸ hmem1) (· ▸ hmem_m)
    exact Finset.card_pair (by omega : 1 ≠ m) ▸ Finset.card_le_card hsub
  rcases eq_or_ne k 0 with rfl | hk0
  · omega
  · let i₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk0⟩
    rcases eq_or_ne (n i₀) 0 with hn0 | hn_pos
    · have hall0 : ∀ i : Fin k, i = i₀ := fun i ↦ by
        have hg0 : g m (n i) = 0 := by rw [hconst i i₀, hn0, g_zero hm]
        have hni0 : n i = 0 := by have := le_g hm (n i); omega
        exact hstrict.injective (hni0.trans hn0.symm)
      have hk1 : k ≤ 1 := by
        by_contra hgt
        have heq := congrArg Fin.val (hall0 ⟨1, by omega⟩)
        simp [i₀] at heq
      omega
    · classical
      let y := g m (n i₀)
      let A : Fin k → List ℕ := fun i ↦ (exists_isCorrespondingSeq hm (n i)).choose
      have hA : ∀ i : Fin k, IsCorrespondingSeq m (n i) (A i) :=
        fun i ↦ (exists_isCorrespondingSeq hm (n i)).choose_spec
      have hlast_y : ∀ i : Fin k, (A i).getLast? = some y := fun i ↦ by
        simpa [y, hconst i i₀] using (hA i).getLast?
      let r : Fin k → ℕ := fun i ↦ (A i).count y
      have hr_bounds : ∀ i : Fin k, 1 ≤ r i ∧ r i ≤ m - 1 := fun i ↦
        (hA i).isMProductSeq.count_bounds_of_getLast? (hlast_y i)
      let d : Fin k → ℕ := fun i ↦ Nat.gcd (r i) m
      have hd_mem : ∀ i : Fin k, d i ∈ m.divisors.erase m := fun i ↦ by
        have hri := hr_bounds i; have hd_le : d i ≤ r i := Nat.gcd_le_left m (by omega)
        exact Finset.mem_erase.mpr
          ⟨by omega, Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩⟩
      have hnot_dvd : ∀ {j i : Fin k}, j < i → ¬ (d i ∣ d j) := by
        intro j i hji hdvd_gcd
        obtain ⟨q, hq⟩ := exists_add_mul_mod_eq_zero_of_gcd_dvd (by omega)
          (dvd_trans hdvd_gcd (Nat.gcd_dvd_left (r j) m))
        obtain ⟨hC, hC_head, ⟨c_end, hC_last, hc_le⟩, -, hC_cnt⟩ :=
          isMProductSeq_iterMulSeq (hA j).isMProductSeq (hA i).isMProductSeq (hA j).head?
            (hA i).head? (hstrict hji) (hlast_y j) (hlast_y i) q
        change (r j + q * r i) % m = 0 at hq; rw [hq] at hC_cnt
        have hc_mem : c_end ∈ iterMulSeq m (A j) (A i) q := List.mem_of_getLast? hC_last
        have hy_not_mem : y ∉ iterMulSeq m (A j) (A i) q := List.count_eq_zero.mp hC_cnt
        have hc_lt_y : c_end < y := lt_of_le_of_ne hc_le fun h ↦ hy_not_mem (h ▸ hc_mem)
        have hc_lt : c_end < g m (n j) := by rw [hconst j i₀]; exact hc_lt_y
        exact not_le_of_gt hc_lt (g_le_of_isMProductSeq hC hC_head hC_last)
      have hd_inj : Function.Injective d := fun i j hij ↦ by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd (hij ▸ dvd_rfl) (hnot_dvd hlt)
        · rfl
        · exact absurd (hij.symm ▸ dvd_rfl) (hnot_dvd hgt)
      have himg_sub : Finset.univ.image d ⊆ m.divisors.erase m := fun x hx ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact hd_mem i
      have hcard_le : k ≤ (m.divisors.erase m).card := by
        simpa [Finset.card_image_of_injective _ hd_inj] using Finset.card_le_card himg_sub
      have herase := Finset.card_erase_of_mem hmem_m
      omega

/-- Maximum fiber cardinality $k(m)$: the largest integer $k$ for which there exist
$n_0 < n_1 < \dots < n_{k-1}$ with $g_m(n_0) = \dots = g_m(n_{k-1})$. -/
noncomputable def maxFiberSize (m : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ n : Fin k → ℕ, StrictMono n ∧ ∀ i j : Fin k, g m (n i) = g m (n j)}

/-- Definitional unfolding of `maxFiberSize`. -/
theorem maxFiberSize_def (m : ℕ) :
    maxFiberSize m =
      sSup {k : ℕ | ∃ n : Fin k → ℕ, StrictMono n ∧ ∀ i j : Fin k, g m (n i) = g m (n j)} := by
  rfl

private theorem nonempty_fiberSizeSet (m : ℕ) :
    {k : ℕ | ∃ n : Fin k → ℕ, StrictMono n ∧ ∀ i j : Fin k, g m (n i) = g m (n j)}.Nonempty :=
  ⟨1, fun _ ↦ 0, fun _ _ h ↦ by omega, fun _ _ ↦ rfl⟩

private theorem bddAbove_fiberSizeSet {m : ℕ} (hm : 2 ≤ m) :
    BddAbove {k : ℕ | ∃ n : Fin k → ℕ, StrictMono n ∧ ∀ i j : Fin k, g m (n i) = g m (n j)} :=
  ⟨m.divisors.card - 1, fun _ ⟨_, hs, hc⟩ ↦
    Nat.le_sub_one_of_lt (card_preimage_lt_divisors hm hs hc)⟩

/-- Any constant-value strictly increasing $k$-tuple bounds `maxFiberSize m` below when
$m \ge 2$. -/
theorem le_maxFiberSize_of_fiber {m k : ℕ} (hm : 2 ≤ m) {n : Fin k → ℕ}
    (hstrict : StrictMono n) (hconst : ∀ i j : Fin k, g m (n i) = g m (n j)) :
    k ≤ maxFiberSize m :=
  le_csSup (bddAbove_fiberSizeSet hm) ⟨n, hstrict, hconst⟩

/-- For every $m \ge 2$, `1 ≤ maxFiberSize m`. -/
theorem one_le_maxFiberSize {m : ℕ} (hm : 2 ≤ m) : 1 ≤ maxFiberSize m :=
  le_maxFiberSize_of_fiber hm (n := fun _ : Fin 1 ↦ 0) (fun _ _ h ↦ by omega) (fun _ _ ↦ rfl)

/-- For every $m \ge 2$, the supremum `maxFiberSize m` is attained by a strictly increasing tuple on
which $g_m$ is constant. -/
theorem exists_fiber_eq_maxFiberSize {m : ℕ} (hm : 2 ≤ m) :
    ∃ n : Fin (maxFiberSize m) → ℕ,
      StrictMono n ∧ ∀ i j : Fin (maxFiberSize m), g m (n i) = g m (n j) :=
  Nat.sSup_mem (nonempty_fiberSizeSet m) (bddAbove_fiberSizeSet hm)

/-- For every $m \ge 2$, the maximum fiber size satisfies $k(m) < d(m)$. -/
theorem maxFiberSize_lt_divisors {m : ℕ} (hm : 2 ≤ m) : maxFiberSize m < m.divisors.card := by
  obtain ⟨n, hs, hc⟩ := exists_fiber_eq_maxFiberSize hm
  exact card_preimage_lt_divisors hm hs hc

/-- For every prime $m$, $k(m) = 1$, matching $d(m) - 1 = 1$. -/
theorem maxFiberSize_eq_one_of_prime {m : ℕ} (hm : m.Prime) : maxFiberSize m = 1 := by
  have hlo : 1 ≤ maxFiberSize m := one_le_maxFiberSize hm.two_le
  have hhi : maxFiberSize m < m.divisors.card := maxFiberSize_lt_divisors hm.two_le
  rw [hm.divisors, Finset.card_pair hm.one_lt.ne] at hhi
  omega

/-- Triple fiber family at $25$: for every $m > 4$ with $4 \mid m$ and $5 \nmid m$,
$g_m(18) = g_m(20) = g_m(25) = 25$. -/
theorem g_triple_fiber_twentyFive {m : ℕ} (hm4 : 4 < m) (hdvd4 : 4 ∣ m) (hnot5 : ¬ 5 ∣ m) :
    g m 18 = 25 ∧ g m 20 = 25 ∧ g m 25 = 25 := by
  have hm2 : 2 ≤ m := by omega
  refine ⟨g_eighteen_of_not_five_dvd_of_ne hm2 hnot5 (by omega) (by omega), le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := hdvd4
    exact g_le_of_smooth_dvd (P := [2, 5]) (xs := [20, 25]) (terms := [(20, 2 * k), (25, k)])
      rfl (by decide)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)
      rfl (by omega) rfl (by omega) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;>
            exact ⟨1, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩)
  · simpa using add_prime_le_g hm2 (by norm_num : (5 : ℕ).Prime) le_rfl (Nat.coprime_one_left m)
      (exactPrimePowDvd_iff.mpr (by norm_num))
  · exact (g_eq_self_iff hm2 25).mpr ⟨5, 2, by norm_num, by
      rw [Nat.gcd_eq_left (dvd_trans (by decide : 2 ∣ 4) hdvd4)]; decide⟩

/-- Triple fiber family at $27$: for every $m > 18$ with $9 \mid m$ and $4 \nmid m$,
$g_m(20) = g_m(24) = g_m(27) = 27$. -/
theorem g_triple_fiber_twentySeven {m : ℕ} (hm18 : 18 < m) (hdvd9 : 9 ∣ m) (hnot4 : ¬ 4 ∣ m) :
    g m 20 = 27 ∧ g m 24 = 27 ∧ g m 27 = 27 := by
  have hm2 : 2 ≤ m := by omega
  obtain ⟨k, rfl⟩ := hdvd9
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := Nat.exists_eq_add_of_le' (by omega)
    exact g_le_of_smooth_dvd (P := [2, 3, 5]) (xs := [20, 24, 25, 27])
      (terms := [(20, 18), (24, 6 * d + 6), (25, 9 * d + 18), (27, d + 7)]) rfl (by decide)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl <;> omega)
      rfl (by omega) rfl (by omega) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl
          · exact ⟨2, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
          · exact ⟨1, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩
          · exact ⟨2, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩)
  · by_contra hlt
    obtain ⟨A, hcorr⟩ := exists_isCorrespondingSeq hm2 20
    have hA := hcorr.isMProductSeq
    have hsub : ∀ x ∈ A, x ∈ ([20, 24, 25] : List ℕ) :=
      subset_of_validElimTable (elimTab := [(21, 7), (22, 11), (23, 23), (26, 13)])
        hm2 hcorr le_rfl (by omega : g (9 * k) 20 ≤ 26) (by decide) (by decide)
    have hpos := hcorr.pos_of_pos (by decide)
    have hd2 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_two (by decide)
    have hd3 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub Nat.prime_three (by decide)
    have hd5 := dvd_sum_count_pVal_of_subset hA hpos (by decide) hsub
      (by norm_num : (5 : ℕ).Prime) (by decide)
    change 9 * k ∣ A.count 20 * 2 + (A.count 24 * 3 + (A.count 25 * 0 + 0)) at hd2
    change 9 * k ∣ A.count 20 * 0 + (A.count 24 * 1 + (A.count 25 * 0 + 0)) at hd3
    change 9 * k ∣ A.count 20 * 1 + (A.count 24 * 0 + (A.count 25 * 2 + 0)) at hd5
    have hc24_zero : A.count 24 = 0 :=
      Nat.eq_zero_of_dvd_of_lt (by simpa using hd3) (hA.count_lt 24)
    rw [hc24_zero] at hd2 hd5
    have hc20_bounds := hA.count_bounds_of_head? hcorr.head?
    have hc20_lt : A.count 20 < 9 * k := hA.count_lt 20
    obtain ⟨u, hu⟩ : 9 * k ∣ A.count 20 * 2 := by simpa using hd2
    have hu1 : u = 1 := by
      rcases (by omega : u = 0 ∨ u = 1 ∨ 2 ≤ u) with rfl | rfl | hu2
      · simp at hu; omega
      · rfl
      · have := Nat.mul_le_mul_left (9 * k) hu2; omega
    rw [hu1, mul_one] at hu
    have h2_9k : 2 ∣ 9 * k := ⟨A.count 20, by omega⟩
    obtain ⟨w, rfl⟩ : 2 ∣ k := (Nat.Prime.dvd_mul Nat.prime_two).mp h2_9k |>.resolve_left
      (by decide)
    have hd5' : 9 * (2 * w) ∣ 9 * w + A.count 25 * 2 := by
      simpa [show A.count 20 = 9 * w by omega] using hd5
    have h2_9w : 2 ∣ 9 * w := (Nat.dvd_add_iff_left ⟨A.count 25, by ring⟩).mpr
      (dvd_trans ⟨9 * w, by ring⟩ hd5')
    obtain ⟨z, rfl⟩ : 2 ∣ w := (Nat.Prime.dvd_mul Nat.prime_two).mp h2_9w |>.resolve_left
      (by decide)
    exact hnot4 ⟨9 * z, by ring⟩
  · exact g_le_of_smooth_dvd (P := [2, 3]) (xs := [24, 27]) (terms := [(24, 3 * k), (27, 2 * k)])
      rfl (by decide)
      (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl <;> omega)
      rfl (by omega) rfl (by omega) (by decide)
      (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;>
            exact ⟨1, by dsimp [List.map, List.sum, pVal, pValAux]; ring⟩)
  · simpa using add_prime_le_g hm2 Nat.prime_three le_rfl (Nat.coprime_one_left (9 * k))
      (exactPrimePowDvd_iff.mpr (by norm_num))
  · exact (g_eq_self_iff hm2 27).mpr ⟨3, 3, by norm_num, by
      rw [Nat.gcd_eq_left (⟨3 * k, by ring⟩ : 3 ∣ 9 * k)]; decide⟩

/-- Tightness at $m = 4$: `maxFiberSize 4 = 2 = d(4) - 1`. -/
theorem maxFiberSize_four : maxFiberSize 4 = 2 := by
  have hhi : maxFiberSize 4 < (4 : ℕ).divisors.card := maxFiberSize_lt_divisors (by decide)
  have hcard : (4 : ℕ).divisors.card = 3 := by decide
  have hg2 : g 4 2 = 4 := g_two_of_gt_two (by decide)
  have hg4 : g 4 4 = 4 := g_four_of_even (by decide) (by decide)
  have hlo : 2 ≤ maxFiberSize 4 := le_maxFiberSize_of_fiber (by decide) (n := ![2, 4])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hg2, hg4])
  omega

/-- Tightness at $m = 8$: `maxFiberSize 8 = 3 = d(8) - 1`. -/
theorem maxFiberSize_eight : maxFiberSize 8 = 3 := by
  have hhi : maxFiberSize 8 < (8 : ℕ).divisors.card := maxFiberSize_lt_divisors (by decide)
  have hcard : (8 : ℕ).divisors.card = 4 := by decide
  obtain ⟨hg18, hg20, hg25⟩ :=
    g_triple_fiber_twentyFive (m := 8) (by decide) (by decide) (by decide)
  have hlo : 3 ≤ maxFiberSize 8 := le_maxFiberSize_of_fiber (by decide) (n := ![18, 20, 25])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hg18, hg20, hg25])
  omega

/-- Tightness at $m = 27$: `maxFiberSize 27 = 3 = d(27) - 1`. -/
theorem maxFiberSize_twentySeven : maxFiberSize 27 = 3 := by
  have hhi : maxFiberSize 27 < (27 : ℕ).divisors.card := maxFiberSize_lt_divisors (by decide)
  have hcard : (27 : ℕ).divisors.card = 4 := by decide
  obtain ⟨hg20, hg24, hg27⟩ :=
    g_triple_fiber_twentySeven (m := 27) (by decide) (by decide) (by decide)
  have hlo : 3 ≤ maxFiberSize 27 := le_maxFiberSize_of_fiber (by decide) (n := ![20, 24, 27])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [hg20, hg24, hg27])
  omega

/-- Conjecture that the divisor-count bound $k(m) \le d(m) - 1$ is attained with equality for every
prime power $m$ (Adenwalla, `arXiv:2504.19196v2`). -/
def PrimePowFiberTightConjecture : Prop :=
  ∀ m : ℕ, IsPrimePow m → maxFiberSize m = m.divisors.card - 1

/-- Definitional unfolding of `PrimePowFiberTightConjecture`. -/
theorem primePowFiberTightConjecture_def :
    PrimePowFiberTightConjecture =
      (∀ m : ℕ, IsPrimePow m → maxFiberSize m = m.divisors.card - 1) := by rfl

/-- Logical characterization of `PrimePowFiberTightConjecture`. -/
@[simp, grind =]
theorem primePowFiberTightConjecture_iff :
    PrimePowFiberTightConjecture ↔
      ∀ m : ℕ, IsPrimePow m → maxFiberSize m = m.divisors.card - 1 := by rfl

end Papers.arxiv_2504_19196
