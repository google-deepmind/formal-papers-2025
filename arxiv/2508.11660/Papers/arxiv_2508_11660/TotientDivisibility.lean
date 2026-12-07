module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, "Divisibility and Sequence
   Properties of $\sigma^+$ and $\varphi^+$", arXiv:2508.11660 (v2),
   https://arxiv.org/abs/2508.11660v2, DOI: https://doi.org/10.7546/nntdm.2025.31.4.899-907.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.PrimePowerShift

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divisibility and Ratio Bounds for $\varphi^+$

This module formalizes the prime-power-shifted totient divisibility theorems and ratio bounds
from Section 2 of Sagar Mandal, *"Divisibility and Sequence Properties of $\sigma^+$ and
$\varphi^+$"* (`arXiv:2508.11660v2`), together with a formal counterexample at $n = 4$ to the
unrestricted lower bound $\prod_{j=1}^r (1 + p_j^{-2}) \le (n - 1) / \varphi^+(n)$ and its exact
repair for all powerful integers $n > 4$.

## Main declarations

- `Papers.arxiv_2508_11660.not_totientPlus_dvd_sub_one_of_prime`: non-divisibility
  $\varphi^+(p) \nmid (p - 1)$ for every prime $p$.
- `Papers.arxiv_2508_11660.not_totientPlus_dvd_sub_one_of_squarefree`,
  `Papers.arxiv_2508_11660.not_totientPlus_dvd_sub_one_of_prime_prod`: non-divisibility
  $\varphi^+(n) \nmid (n - 1)$ for every squarefree integer $n > 1$ (equivalently every nonempty
  product of distinct primes).
- `Papers.arxiv_2508_11660.totientPlus_four_eq`,
  `Papers.arxiv_2508_11660.totientPlus_four_dvd_sub_one`: the exceptional value
  $\varphi^+(4) = 3$ and divisibility $\varphi^+(4) \mid (4 - 1)$.
- `Papers.arxiv_2508_11660.totientPlus_dvd_sub_one_of_prime_pow`,
  `Papers.arxiv_2508_11660.totientPlus_dvd_sub_one_of_prime_pow_iff`: prime-power classification
  $\varphi^+(p^r) \mid (p^r - 1)$ ($r \ge 1$) $\iff r = 2$ and $p = 2$.
- `Papers.arxiv_2508_11660.prod_one_add_inv_sq_lt_self_div_totientPlus`,
  `Papers.arxiv_2508_11660.prod_one_add_inv_sq_lt_self_div_totientPlus_prod`: the strict bound
  $\prod_{p \mid n} (1 + p^{-2}) < n / \varphi^+(n) < 2^{\omega(n)}$ for every powerful integer
  $n > 1$ ($v_p(n) \ge 2$ for all $p \mid n$), in both prime-factor and indexed prime-power forms.
- `Papers.arxiv_2508_11660.prod_one_add_inv_sq_le_sub_one_div_totientPlus`,
  `Papers.arxiv_2508_11660.prod_one_add_inv_sq_le_sub_one_div_totientPlus_prod`: the repaired
  bound $\prod_{p \mid n} (1 + p^{-2}) \le (n - 1) / \varphi^+(n) < 2^{\omega(n)}$ for every
  powerful integer $n > 4$ (equivalently $n \neq 4$ in indexed prime-power form).
- `Papers.arxiv_2508_11660.four_counterexample_totientPlus_lower_bound`,
  `Papers.arxiv_2508_11660.not_forall_prod_one_add_inv_sq_le_sub_one_div_totientPlus`: compiling
  counterexample at $n = 2^2 = 4$ ($1 + 2^{-2} = 5/4 > 1 = (4 - 1) / \varphi^+(4)$) and universal
  disproof of the unrestricted indexed-product lower bound.

## Source correspondence

- `main.tex` (`arXiv:2508.11660v2`):
  - Remark (line 214): `not_totientPlus_dvd_sub_one_of_prime`.
  - Theorem (`\label{thm1}`, lines 218--227): `not_totientPlus_dvd_sub_one_of_squarefree`,
    `not_totientPlus_dvd_sub_one_of_prime_prod`.
  - Remark (lines 228--230): `totientPlus_four_eq`, `totientPlus_four_dvd_sub_one`.
  - Theorem (lines 231--241): `totientPlus_dvd_sub_one_of_prime_pow`,
    `totientPlus_dvd_sub_one_of_prime_pow_iff`.
  - Theorem (lines 243--265): `prod_one_add_inv_sq_lt_self_div_totientPlus`,
    `prod_one_add_inv_sq_lt_self_div_totientPlus_prod`,
    `prod_one_add_inv_sq_le_sub_one_div_totientPlus`,
    `prod_one_add_inv_sq_le_sub_one_div_totientPlus_prod`,
    `four_counterexample_totientPlus_lower_bound`,
    `not_forall_prod_one_add_inv_sq_le_sub_one_div_totientPlus`.

## Formalization Notes

- In the powerful-number ratio bound (lines 243--265), the proof step from
  $\prod (1 + p_j^{-2})(p_j^{r_j} - p_j^{r_j - 1} + 1) < n$ to $\le n - 1$ treats a non-integer
  rational product as an integer and fails at $n = 2^2 = 4$, where $5/4 > (4 - 1)/\varphi^+(4) = 1$.
  The inequality holds for all powerful integers $n > 4$ (and with $n / \varphi^+(n)$ for all
  powerful integers $n > 1$).
-/

public section

namespace Papers.arxiv_2508_11660

section Helpers

private lemma prime_sq_add_one_mul_totientPlus_lt {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    (p ^ 2 + 1) * (p ^ e).totientPlus < p ^ e * p ^ 2 := by
  have he_pos : 0 < e := by omega
  rw [Nat.totientPlus_prime_pow_sub hp he_pos]
  have hp2 : 2 ≤ p := hp.two_le
  have hpe_ge_p2 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ e := by
    exact_mod_cast Nat.pow_le_pow_right hp.pos he
  have hpe1_ge2 : (2 : ℤ) ≤ (p : ℤ) ^ (e - 1) := by
    have h1 : 2 ≤ p ^ (e - 1) := by
      calc
        2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (e - 1) := Nat.pow_le_pow_right hp.pos (by omega)
    exact_mod_cast h1
  have hpe1_le : p ^ (e - 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
  have hpe_eq : (p : ℤ) ^ e = (p : ℤ) ^ (e - 1) * (p : ℤ) := by
    have h1 : p ^ e = p ^ (e - 1) * p := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel he_pos]
    exact_mod_cast h1
  have hpZ2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
  have hp_sub1 : (1 : ℤ) ≤ (p : ℤ) - 1 := by linarith
  have hmul : (p : ℤ) ^ 2 * 1 ≤ (p : ℤ) ^ e * ((p : ℤ) - 1) :=
    mul_le_mul hpe_ge_p2 hp_sub1 zero_le_one (by positivity)
  have hring : ((p : ℤ) ^ 2 + 1) * ((p : ℤ) ^ e - (p : ℤ) ^ (e - 1) + 1) +
      ((p : ℤ) ^ e * ((p : ℤ) - 1) + (p : ℤ) ^ (e - 1) - (p : ℤ) ^ 2 - 1) =
      (p : ℤ) ^ e * (p : ℤ) ^ 2 := by
    rw [hpe_eq]
    ring
  zify [hpe1_le]
  linarith

private lemma prime_sq_add_one_mul_totientPlus_le_sub_one {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hne : ¬ (p = 2 ∧ e = 2)) :
    (p ^ 2 + 1) * (p ^ e).totientPlus ≤ (p ^ e - 1) * p ^ 2 := by
  have he_pos : 0 < e := by omega
  rw [Nat.totientPlus_prime_pow_sub hp he_pos]
  have hp2 : 2 ≤ p := hp.two_le
  have hpe1_le : p ^ (e - 1) ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have hpeZ_eq : (p : ℤ) ^ e = (p : ℤ) ^ (e - 1) * (p : ℤ) := by
    have h1 : p ^ e = p ^ (e - 1) * p := by
      rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel he_pos]
    exact_mod_cast h1
  have hring : ((p : ℤ) ^ 2 + 1) * ((p : ℤ) ^ e - (p : ℤ) ^ (e - 1) + 1) +
      ((p : ℤ) ^ (e - 1) * ((p : ℤ) ^ 2 - (p : ℤ) + 1) - 2 * (p : ℤ) ^ 2 - 1) =
      ((p : ℤ) ^ e - 1) * (p : ℤ) ^ 2 := by
    rw [hpeZ_eq]
    ring
  have hnonneg : (0 : ℤ) ≤
      (p : ℤ) ^ (e - 1) * ((p : ℤ) ^ 2 - (p : ℤ) + 1) - 2 * (p : ℤ) ^ 2 - 1 := by
    rcases eq_or_ne e 2 with rfl | he3
    · have hp_ne2 : p ≠ 2 := fun h ↦ hne ⟨h, rfl⟩
      have hp3 : (3 : ℤ) ≤ (p : ℤ) := by
        exact_mod_cast Nat.lt_of_le_of_ne hp2 (Ne.symm hp_ne2)
      have hsq : (p : ℤ) ^ 2 * 3 ≤ (p : ℤ) ^ 2 * (p : ℤ) :=
        mul_le_mul_of_nonneg_left hp3 (sq_nonneg _)
      norm_num
      nlinarith
    · have hp2Z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp2
      have hpe1_ge_p2 : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (e - 1) := by
        exact_mod_cast Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ e - 1)
      have hquad : (3 : ℤ) ≤ (p : ℤ) ^ 2 - (p : ℤ) + 1 := by nlinarith
      have hmul : (p : ℤ) ^ 2 * 3 ≤ (p : ℤ) ^ (e - 1) * ((p : ℤ) ^ 2 - (p : ℤ) + 1) :=
        mul_le_mul hpe1_ge_p2 hquad (by norm_num) (by positivity)
      nlinarith
  zify [hpe1_le, hpe_pos]
  linarith

private lemma totientPlus_eq_prod_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    n.totientPlus = ∏ p ∈ n.primeFactors, (p ^ n.factorization p).totientPlus := by
  rw [Nat.totientPlus_eq_prod_primeFactors hn]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hprime : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have hpos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp))
  rw [Nat.totientPlus_prime_pow hprime hpos, Nat.totient_prime_pow hprime hpos]

private lemma prod_primeFactors_pow_self_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  have hprod_ne : ∏ p ∈ n.primeFactors, p ^ n.factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  refine Nat.eq_of_factorization_eq hprod_ne hn fun q ↦ ?_
  rw [← Nat.support_factorization]
  have h := Nat.factorization_prod_pow_eq_self fun p hp ↦
    (Nat.mem_primeFactors.mp (Nat.support_factorization n ▸ hp)).1
  exact DFunLike.congr_fun h q

private lemma finset_prod_lt_prod_nat_aux {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) (hle : ∀ i ∈ s, f i ≤ g i) (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hlt with ⟨_, hmem, _⟩
    simp at hmem
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hlea : f a ≤ g a := hle a (Finset.mem_insert_self a s)
    have hga : 0 < g a := lt_of_lt_of_le hfa hlea
    have hfs : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hles : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      Finset.prod_le_prod fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)
    rcases hlt with ⟨i, hi, hilt⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact Nat.mul_lt_mul_of_lt_of_le' hilt hles hfs
    · refine Nat.mul_lt_mul_of_le_of_lt hlea ?_ hga
      exact ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hle j (Finset.mem_insert_of_mem hj)) ⟨i, his, hilt⟩

private lemma squarefree_finset_prod_primes {ι : Type*} (s : Finset ι) {p : ι → ℕ}
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) :
    Squarefree (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
    refine ⟨?_, (hp a (Finset.mem_insert_self a s)).squarefree, ?_⟩
    · refine Nat.Coprime.prod_right fun b hb ↦ ?_
      refine (Nat.coprime_primes (hp a (Finset.mem_insert_self a s))
        (hp b (Finset.mem_insert_of_mem hb))).2 ?_
      intro heq
      exact ha (hinj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) heq ▸ hb)
    · exact ih (fun i hi ↦ hp i (Finset.mem_insert_of_mem hi))
        (hinj.mono (Finset.subset_insert a s))

private lemma primeFactors_finset_prod_prime_pow {r : ℕ} (s : Finset (Fin r)) {p e : Fin r → ℕ}
    (hp : ∀ j, (p j).Prime) (he : ∀ j, 0 < e j) :
    (∏ j ∈ s, p j ^ e j).primeFactors = s.image p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne_a : p a ^ e a ≠ 0 := pow_ne_zero _ (hp a).ne_zero
    have hne_s : ∏ j ∈ s, p j ^ e j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hp j).ne_zero
    rw [Finset.prod_insert ha, Nat.primeFactors_mul hne_a hne_s,
      Nat.primeFactors_prime_pow (he a).ne' (hp a), ih, Finset.image_insert, Finset.singleton_union]

private lemma factorization_finset_prod_prime_pow {r : ℕ} (s : Finset (Fin r)) {p e : Fin r → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (j : Fin r) :
    (∏ i ∈ s, p i ^ e i).factorization (p j) = if j ∈ s then e j else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hne_a : p a ^ e a ≠ 0 := pow_ne_zero _ (hp a).ne_zero
    have hne_s : ∏ i ∈ s, p i ^ e i ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp i).ne_zero
    rw [Finset.prod_insert ha, Nat.factorization_mul hne_a hne_s, Finsupp.coe_add, Pi.add_apply,
      (hp a).factorization_pow, Finsupp.single_apply, ih]
    by_cases hja : a = j
    · subst hja
      simp [ha]
    · have hpne : p a ≠ p j := fun h ↦ hja (hinj h)
      simp [hpne, Ne.symm hja]

private lemma four_le_prod_prime_pow {r : ℕ} (hr : 0 < r) {p e : Fin r → ℕ}
    (hp : ∀ j, (p j).Prime) (he : ∀ j, 2 ≤ e j) :
    4 ≤ ∏ j, p j ^ e j := by
  let j₀ : Fin r := ⟨0, hr⟩
  have h4 : 4 ≤ p j₀ ^ e j₀ := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ p j₀ ^ 2 := Nat.pow_le_pow_left (hp j₀).two_le 2
      _ ≤ p j₀ ^ e j₀ := Nat.pow_le_pow_right (hp j₀).pos (he j₀)
  have hle : p j₀ ^ e j₀ ≤ ∏ j, p j ^ e j := by
    calc
      p j₀ ^ e j₀ = ∏ j ∈ ({j₀} : Finset (Fin r)), p j ^ e j := by simp
      _ ≤ ∏ j ∈ Finset.univ, p j ^ e j :=
        Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
          fun j _ _ ↦ Nat.one_le_pow _ _ (hp j).pos
  exact h4.trans hle

end Helpers

/-- For every squarefree integer $n > 1$, $\varphi^+(n) \nmid (n - 1)$. -/
theorem not_totientPlus_dvd_sub_one_of_squarefree {n : ℕ} (hn : Squarefree n) (hn1 : 1 < n) :
    ¬ (n.totientPlus ∣ n - 1) := by
  rw [Nat.totientPlus_eq_self_of_squarefree hn]
  intro hdvd
  have hle : n ≤ n - 1 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- For every prime $p$, $\varphi^+(p) \nmid (p - 1)$. -/
theorem not_totientPlus_dvd_sub_one_of_prime {p : ℕ} (hp : p.Prime) :
    ¬ (p.totientPlus ∣ p - 1) :=
  not_totientPlus_dvd_sub_one_of_squarefree hp.squarefree hp.one_lt

/-- For any $r \ge 1$ distinct primes $p_1, \dots, p_r$ and $n = p_1 p_2 \cdots p_r$,
$\varphi^+(n) \nmid (n - 1)$. -/
theorem not_totientPlus_dvd_sub_one_of_prime_prod {r : ℕ} (hr : 0 < r) {p : Fin r → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ¬ ((∏ i, p i).totientPlus ∣ (∏ i, p i) - 1) := by
  have hsf : Squarefree (∏ i, p i) :=
    squarefree_finset_prod_primes Finset.univ (fun i _ ↦ hp i) hinj.injOn
  have hn1 : 1 < ∏ i, p i := by
    obtain ⟨i₀⟩ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
    have hge : p i₀ ≤ ∏ i, p i := by
      calc
        p i₀ = ∏ i ∈ ({i₀} : Finset (Fin r)), p i := by simp
        _ ≤ ∏ i ∈ Finset.univ, p i :=
          Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
            fun i _ _ ↦ (hp i).pos
    exact lt_of_lt_of_le (hp i₀).one_lt hge
  exact not_totientPlus_dvd_sub_one_of_squarefree hsf hn1

/-- The shifted totient of $4$ equals $3$. -/
theorem totientPlus_four_eq : (4 : ℕ).totientPlus = 3 := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  rw [h4, Nat.totientPlus_prime_pow Nat.prime_two (by decide)]
  norm_num

/-- At $n = 4$, $\varphi^+(4) \mid (4 - 1)$. -/
theorem totientPlus_four_dvd_sub_one : (4 : ℕ).totientPlus ∣ 4 - 1 := by
  rw [totientPlus_four_eq]

/-- If $\varphi^+(p^r) \mid (p^r - 1)$ for a prime $p$ and $r \ge 1$, then $r = 2$ and $p = 2$. -/
theorem totientPlus_dvd_sub_one_of_prime_pow {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r)
    (hdvd : (p ^ r).totientPlus ∣ p ^ r - 1) :
    r = 2 ∧ p = 2 := by
  rw [Nat.totientPlus_prime_pow_sub hp hr] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hpr_ge2 : 2 ≤ p ^ r := by
    calc
      2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hr
  have hpr1_le : p ^ (r - 1) ≤ p ^ r := Nat.pow_le_pow_right hp.pos (by omega)
  have hpr_eq : p ^ r = p ^ (r - 1) * p := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hr]
  have hk1 : k = 1 := by
    rcases k with _ | _ | k
    · omega
    · rfl
    · exfalso
      have hge2 : 2 ≤ k + 2 := by omega
      have h1 : (p ^ r - p ^ (r - 1) + 1) * 2 ≤ (p ^ r - p ^ (r - 1) + 1) * (k + 2) :=
        Nat.mul_le_mul_left _ hge2
      have h2 : p ^ (r - 1) * 2 ≤ p ^ r := by
        rw [hpr_eq]
        exact Nat.mul_le_mul_left _ hp2
      zify [hpr1_le, show 1 ≤ p ^ r by omega] at hk h1 h2
      linarith
  rw [hk1, mul_one] at hk
  have hpow2 : p ^ (r - 1) = 2 := by omega
  have hp_eq2 : p = 2 := by
    by_contra! hp_ne2
    have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne hp2 (Ne.symm hp_ne2)
    rcases eq_or_ne (r - 1) 0 with hr0 | hr1
    · rw [hr0, pow_zero] at hpow2
      omega
    · have hge3 : 3 ≤ p ^ (r - 1) := by
        calc
          3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (r - 1) := Nat.pow_le_pow_right hp.pos (by omega)
      omega
  subst hp_eq2
  have hr_eq2 : r = 2 := by
    rcases lt_trichotomy r 2 with hlt | rfl | hgt
    · interval_cases r
      simp at hpow2
    · rfl
    · exfalso
      have hge4 : 4 ≤ 2 ^ (r - 1) := by
        calc
          4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  exact ⟨hr_eq2, rfl⟩

/-- For a prime $p$ and $r \ge 1$, $\varphi^+(p^r) \mid (p^r - 1)$ if and only if $r = 2$ and
$p = 2$. -/
theorem totientPlus_dvd_sub_one_of_prime_pow_iff {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (p ^ r).totientPlus ∣ p ^ r - 1 ↔ r = 2 ∧ p = 2 := by
  refine ⟨totientPlus_dvd_sub_one_of_prime_pow hp hr, ?_⟩
  rintro ⟨rfl, rfl⟩
  exact totientPlus_four_dvd_sub_one

/-- For every powerful integer $n > 1$ ($v_p(n) \ge 2$ for every prime factor $p \mid n$),
$$
  \prod_{p \mid n} \left(1 + \frac{1}{p^2}\right) < \frac{n}{\varphi^+(n)} < 2^{\omega(n)}.
$$ -/
theorem prod_one_add_inv_sq_lt_self_div_totientPlus {n : ℕ} (hn : 1 < n)
    (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) < (n : ℚ) / (n.totientPlus : ℚ) ∧
      (n : ℚ) / (n.totientPlus : ℚ) < (2 : ℚ) ^ n.primeFactors.card := by
  have hn0 : n ≠ 0 := by omega
  have htp_pos : (0 : ℚ) < (n.totientPlus : ℚ) := by
    exact_mod_cast Nat.totientPlus_pos (by omega)
  obtain ⟨p₀, hp₀⟩ := Nat.nonempty_primeFactors.mpr hn
  refine ⟨?_, ?_⟩
  · have hP_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors, (p : ℚ) ^ 2 :=
      Finset.prod_pos fun p hp ↦
        sq_pos_of_pos (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
    rw [lt_div_iff₀ htp_pos]
    have hmul_lhs : (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) * (n.totientPlus : ℚ) *
        (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2) =
        ((∏ p ∈ n.primeFactors, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus : ℕ) : ℚ) := by
      have hrew : (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) *
          (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2) =
          ∏ p ∈ n.primeFactors, ((p : ℚ) ^ 2 + 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ne : (p : ℚ) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)
        rw [one_add_div hp_ne, div_mul_cancel₀ _ hp_ne, add_comm]
      calc
        (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) * (n.totientPlus : ℚ) *
            (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2)
          = ((∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) *
              (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2)) * (n.totientPlus : ℚ) := by ring
        _ = (∏ p ∈ n.primeFactors, ((p : ℚ) ^ 2 + 1)) *
              ∏ p ∈ n.primeFactors, ((p ^ n.factorization p).totientPlus : ℚ) := by
            rw [hrew, totientPlus_eq_prod_of_ne_zero hn0, Nat.cast_prod]
        _ = ∏ p ∈ n.primeFactors, (((p : ℚ) ^ 2 + 1) *
              ((p ^ n.factorization p).totientPlus : ℚ)) := by
            rw [← Finset.prod_mul_distrib]
        _ = ((∏ p ∈ n.primeFactors, (p ^ 2 + 1) *
              (p ^ n.factorization p).totientPlus : ℕ) : ℚ) := by
            push_cast
            rfl
    have hn_eq : (n : ℚ) = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p := by
      have h1 : (n : ℚ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℚ) := by
        exact_mod_cast (prod_primeFactors_pow_self_of_ne_zero hn0).symm
      rw [h1]
      push_cast
      rfl
    have hmul_rhs : (n : ℚ) * (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2) =
        ((∏ p ∈ n.primeFactors, p ^ n.factorization p * p ^ 2 : ℕ) : ℚ) := by
      rw [hn_eq, ← Finset.prod_mul_distrib]
      push_cast
      rfl
    suffices hlt_nat :
        ∏ p ∈ n.primeFactors, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus <
          ∏ p ∈ n.primeFactors, p ^ n.factorization p * p ^ 2 by
      have hlt_q :
          ((∏ p ∈ n.primeFactors, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus : ℕ) : ℚ) <
            ((∏ p ∈ n.primeFactors, p ^ n.factorization p * p ^ 2 : ℕ) : ℚ) := by
        exact_mod_cast hlt_nat
      rw [← hmul_lhs, ← hmul_rhs] at hlt_q
      exact lt_of_mul_lt_mul_right hlt_q hP_pos.le
    refine finset_prod_lt_prod_nat_aux n.primeFactors _ _ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      ⟨p₀, hp₀, prime_sq_add_one_mul_totientPlus_lt
        (Nat.mem_primeFactors.mp hp₀).1 (hpow p₀ hp₀)⟩
    · exact Nat.mul_pos (Nat.succ_pos _)
        (Nat.totientPlus_pos (pow_pos (Nat.mem_primeFactors.mp hp).1.pos _))
    · exact (prime_sq_add_one_mul_totientPlus_lt
        (Nat.mem_primeFactors.mp hp).1 (hpow p hp)).le
  · rw [div_lt_iff₀ htp_pos]
    suffices hnat : n < 2 ^ n.primeFactors.card * n.totientPlus by
      exact_mod_cast hnat
    conv_lhs => rw [← prod_primeFactors_pow_self_of_ne_zero hn0]
    rw [totientPlus_eq_prod_of_ne_zero hn0]
    have htwo : (2 : ℕ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    rw [htwo, ← Finset.prod_mul_distrib]
    refine finset_prod_lt_prod_nat_aux n.primeFactors _ _ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      ⟨p₀, hp₀, ?_⟩
    · exact pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
    · have hprime := (Nat.mem_primeFactors.mp hp).1
      have he := hpow p hp
      rw [Nat.totientPlus_prime_pow_sub hprime (by omega)]
      have hpe1_le : p ^ (n.factorization p - 1) ≤ p ^ n.factorization p :=
        Nat.pow_le_pow_right hprime.pos (by omega)
      have hpe_ge2 : 2 * p ^ (n.factorization p - 1) ≤ p ^ n.factorization p := by
        have hpe_eq : p ^ n.factorization p = p ^ (n.factorization p - 1) * p := by
          rw [← Nat.pow_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p)]
        rw [hpe_eq]
        have hmul := Nat.mul_le_mul_left (p ^ (n.factorization p - 1)) hprime.two_le
        omega
      omega
    · have hprime := (Nat.mem_primeFactors.mp hp₀).1
      have he := hpow p₀ hp₀
      rw [Nat.totientPlus_prime_pow_sub hprime (by omega)]
      have hpe1_le : p₀ ^ (n.factorization p₀ - 1) ≤ p₀ ^ n.factorization p₀ :=
        Nat.pow_le_pow_right hprime.pos (by omega)
      have hpe_ge2 : 2 * p₀ ^ (n.factorization p₀ - 1) ≤ p₀ ^ n.factorization p₀ := by
        have hpe_eq : p₀ ^ n.factorization p₀ = p₀ ^ (n.factorization p₀ - 1) * p₀ := by
          rw [← Nat.pow_succ, Nat.succ_eq_add_one,
            Nat.sub_add_cancel (by omega : 1 ≤ n.factorization p₀)]
        rw [hpe_eq]
        have hmul := Nat.mul_le_mul_left (p₀ ^ (n.factorization p₀ - 1)) hprime.two_le
        omega
      omega

/-- Repaired lower and upper bounds for every powerful integer $n > 4$ ($v_p(n) \ge 2$ for every
prime factor $p \mid n$):
$$
  \prod_{p \mid n} \left(1 + \frac{1}{p^2}\right) \le \frac{n - 1}{\varphi^+(n)} < 2^{\omega(n)}.
$$ -/
theorem prod_one_add_inv_sq_le_sub_one_div_totientPlus {n : ℕ} (hn : 4 < n)
    (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) ≤ ((n : ℚ) - 1) / (n.totientPlus : ℚ) ∧
      ((n : ℚ) - 1) / (n.totientPlus : ℚ) < (2 : ℚ) ^ n.primeFactors.card := by
  have hn1 : 1 < n := by omega
  have hn0 : n ≠ 0 := by omega
  have htp_pos : (0 : ℚ) < (n.totientPlus : ℚ) := by
    exact_mod_cast Nat.totientPlus_pos (by omega)
  refine ⟨?_, ?_⟩
  · have hP_pos : (0 : ℚ) < ∏ p ∈ n.primeFactors, (p : ℚ) ^ 2 :=
      Finset.prod_pos fun p hp ↦
        sq_pos_of_pos (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)
    rw [le_div_iff₀ htp_pos]
    have hexists : ∃ p₀ ∈ n.primeFactors, ¬ (p₀ = 2 ∧ n.factorization p₀ = 2) := by
      by_contra! hall
      have hsub : n.primeFactors ⊆ ({2} : Finset ℕ) := fun p hp ↦ by
        simp [(hall p hp).1]
      have h2mem : 2 ∈ n.primeFactors := by
        obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hn1
        have hq2 := (hall q hq).1
        subst hq2
        exact hq
      have hpf_eq : n.primeFactors = {2} :=
        Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr h2mem)
      have hval : n = 4 := by
        rw [← prod_primeFactors_pow_self_of_ne_zero hn0, hpf_eq, Finset.prod_singleton,
          (hall 2 h2mem).2]
        norm_num
      omega
    obtain ⟨p₀, hp₀, hne₀⟩ := hexists
    have hrest_le :
        ∏ p ∈ n.primeFactors.erase p₀, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus ≤
          ∏ p ∈ n.primeFactors.erase p₀, p ^ n.factorization p * p ^ 2 := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hp' : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      exact (prime_sq_add_one_mul_totientPlus_lt
        (Nat.mem_primeFactors.mp hp').1 (hpow p hp')).le
    have hrest_pos : 1 ≤ ∏ p ∈ n.primeFactors.erase p₀, p ^ n.factorization p :=
      Finset.one_le_prod fun p hp ↦
        Nat.one_le_pow _ p (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1.pos
    have hprod_nat :
        ∏ p ∈ n.primeFactors, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus ≤
          (n - 1) * ∏ p ∈ n.primeFactors, p ^ 2 := by
      rw [← Finset.mul_prod_erase n.primeFactors _ hp₀]
      calc
        ((p₀ ^ 2 + 1) * (p₀ ^ n.factorization p₀).totientPlus) *
            ∏ p ∈ n.primeFactors.erase p₀, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus
          ≤ ((p₀ ^ n.factorization p₀ - 1) * p₀ ^ 2) *
              ∏ p ∈ n.primeFactors.erase p₀, p ^ n.factorization p * p ^ 2 :=
            Nat.mul_le_mul
              (prime_sq_add_one_mul_totientPlus_le_sub_one
                (Nat.mem_primeFactors.mp hp₀).1 (hpow p₀ hp₀) hne₀)
              hrest_le
        _ = ((p₀ ^ n.factorization p₀ - 1) *
              ∏ p ∈ n.primeFactors.erase p₀, p ^ n.factorization p) *
              (p₀ ^ 2 * ∏ p ∈ n.primeFactors.erase p₀, p ^ 2) := by
            rw [Finset.prod_mul_distrib]
            ring
        _ ≤ (n - 1) * ∏ p ∈ n.primeFactors, p ^ 2 := by
            rw [Finset.mul_prod_erase n.primeFactors (fun p ↦ p ^ 2) hp₀]
            refine Nat.mul_le_mul_right _ ?_
            have hn_split : n = p₀ ^ n.factorization p₀ *
                ∏ p ∈ n.primeFactors.erase p₀, p ^ n.factorization p := by
              conv_lhs => rw [← prod_primeFactors_pow_self_of_ne_zero hn0,
                ← Finset.mul_prod_erase n.primeFactors (fun p ↦ p ^ n.factorization p) hp₀]
            have hpe0_pos : 1 ≤ p₀ ^ n.factorization p₀ :=
              Nat.one_le_pow _ p₀ (Nat.mem_primeFactors.mp hp₀).1.pos
            zify [hpe0_pos, show 1 ≤ n by omega] at hn_split ⊢
            nlinarith
    have hmul_lhs : (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) * (n.totientPlus : ℚ) *
        (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2) =
        ((∏ p ∈ n.primeFactors, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus : ℕ) : ℚ) := by
      have hrew : (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) *
          (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2) =
          ∏ p ∈ n.primeFactors, ((p : ℚ) ^ 2 + 1) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ne : (p : ℚ) ^ 2 ≠ 0 :=
          pow_ne_zero 2 (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)
        rw [one_add_div hp_ne, div_mul_cancel₀ _ hp_ne, add_comm]
      calc
        (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) * (n.totientPlus : ℚ) *
            (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2)
          = ((∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ 2)) *
              (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2)) * (n.totientPlus : ℚ) := by ring
        _ = (∏ p ∈ n.primeFactors, ((p : ℚ) ^ 2 + 1)) *
              ∏ p ∈ n.primeFactors, ((p ^ n.factorization p).totientPlus : ℚ) := by
            rw [hrew, totientPlus_eq_prod_of_ne_zero hn0, Nat.cast_prod]
        _ = ∏ p ∈ n.primeFactors, (((p : ℚ) ^ 2 + 1) *
              ((p ^ n.factorization p).totientPlus : ℚ)) := by
            rw [← Finset.prod_mul_distrib]
        _ = ((∏ p ∈ n.primeFactors, (p ^ 2 + 1) *
              (p ^ n.factorization p).totientPlus : ℕ) : ℚ) := by
            push_cast
            rfl
    have hmul_rhs : ((n : ℚ) - 1) * (∏ p ∈ n.primeFactors, (p : ℚ) ^ 2) =
        (((n - 1) * ∏ p ∈ n.primeFactors, p ^ 2 : ℕ) : ℚ) := by
      have hn_ge1 : 1 ≤ n := by omega
      rw [Nat.cast_mul, Nat.cast_sub hn_ge1, Nat.cast_one, Nat.cast_prod]
      push_cast
      rfl
    have hle_q :
        ((∏ p ∈ n.primeFactors, (p ^ 2 + 1) * (p ^ n.factorization p).totientPlus : ℕ) : ℚ) ≤
          (((n - 1) * ∏ p ∈ n.primeFactors, p ^ 2 : ℕ) : ℚ) := by
      exact_mod_cast hprod_nat
    rw [← hmul_lhs, ← hmul_rhs] at hle_q
    exact le_of_mul_le_mul_right hle_q hP_pos
  · have hup := (prod_one_add_inv_sq_lt_self_div_totientPlus hn1 hpow).2
    have hlt : ((n : ℚ) - 1) / (n.totientPlus : ℚ) < (n : ℚ) / (n.totientPlus : ℚ) :=
      div_lt_div_of_pos_right (by linarith) htp_pos
    exact lt_trans hlt hup

/-- Counterexample at $n = 2^2 = 4$: $4$ is powerful ($v_2(4) = 2$), yet
$1 + \frac{1}{2^2} = \frac{5}{4} > 1 = \frac{4 - 1}{\varphi^+(4)}$. -/
theorem four_counterexample_totientPlus_lower_bound :
    1 < (4 : ℕ) ∧ (∀ p ∈ (4 : ℕ).primeFactors, 2 ≤ (4 : ℕ).factorization p) ∧
      ¬ ((∏ p ∈ (4 : ℕ).primeFactors, (1 + 1 / (p : ℚ) ^ 2)) ≤
        ((4 : ℚ) - 1) / ((4 : ℕ).totientPlus : ℚ)) := by
  have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
  have hpf : (4 : ℕ).primeFactors = {2} := by
    rw [h4, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
  have hfac : (4 : ℕ).factorization 2 = 2 := by
    rw [h4, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have htp4 : (4 : ℕ).totientPlus = 3 := by
    rw [h4, Nat.totientPlus_prime_pow Nat.prime_two (by decide)]
    norm_num
  refine ⟨by decide, ?_, ?_⟩
  · intro p hp
    rw [hpf, Finset.mem_singleton] at hp
    subst hp
    omega
  · rw [hpf, Finset.prod_singleton, htp4]
    norm_num

/-- Indexed prime-power form of the strict ratio bound: for $r \ge 1$ distinct primes
$p_1, \dots, p_r$, exponents $e_j \ge 2$, and $n = \prod_{j=1}^r p_j^{e_j}$,
$$
  \prod_{j=1}^r \left(1 + \frac{1}{p_j^2}\right) < \frac{n}{\varphi^+(n)} < 2^r.
$$ -/
theorem prod_one_add_inv_sq_lt_self_div_totientPlus_prod {r : ℕ} (hr : 0 < r) {p e : Fin r → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (he : ∀ j, 2 ≤ e j) :
    let n := ∏ j, p j ^ e j
    (∏ j, (1 + 1 / (p j : ℚ) ^ 2)) < (n : ℚ) / (n.totientPlus : ℚ) ∧
      (n : ℚ) / (n.totientPlus : ℚ) < (2 : ℚ) ^ r := by
  intro n
  have hge4 : 4 ≤ n := four_le_prod_prime_pow hr hp he
  have hpf : n.primeFactors = Finset.univ.image p :=
    primeFactors_finset_prod_prime_pow Finset.univ hp fun j ↦ by have := he j; omega
  have hpow : ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q := by
    intro q hq
    rw [hpf, Finset.mem_image] at hq
    rcases hq with ⟨j, _, rfl⟩
    rw [factorization_finset_prod_prime_pow Finset.univ hp hinj j]
    simpa using he j
  have hmain := prod_one_add_inv_sq_lt_self_div_totientPlus (by omega : 1 < n) hpow
  rw [hpf, Finset.prod_image (fun i _ j _ h ↦ hinj h),
    Finset.card_image_of_injective _ hinj, Finset.card_fin] at hmain
  exact hmain

/-- Indexed prime-power form of the repaired ratio bound: for $r \ge 1$ distinct primes
$p_1, \dots, p_r$, exponents $e_j \ge 2$, and $n = \prod_{j=1}^r p_j^{e_j} \ne 4$,
$$
  \prod_{j=1}^r \left(1 + \frac{1}{p_j^2}\right) \le \frac{n - 1}{\varphi^+(n)} < 2^r.
$$ -/
theorem prod_one_add_inv_sq_le_sub_one_div_totientPlus_prod {r : ℕ} (hr : 0 < r) {p e : Fin r → ℕ}
    (hp : ∀ j, (p j).Prime) (hinj : Function.Injective p) (he : ∀ j, 2 ≤ e j)
    (hne4 : ∏ j, p j ^ e j ≠ 4) :
    let n := ∏ j, p j ^ e j
    (∏ j, (1 + 1 / (p j : ℚ) ^ 2)) ≤ ((n : ℚ) - 1) / (n.totientPlus : ℚ) ∧
      ((n : ℚ) - 1) / (n.totientPlus : ℚ) < (2 : ℚ) ^ r := by
  intro n
  have hge4 : 4 ≤ n := four_le_prod_prime_pow hr hp he
  have hpf : n.primeFactors = Finset.univ.image p :=
    primeFactors_finset_prod_prime_pow Finset.univ hp fun j ↦ by have := he j; omega
  have hpow : ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q := by
    intro q hq
    rw [hpf, Finset.mem_image] at hq
    rcases hq with ⟨j, _, rfl⟩
    rw [factorization_finset_prod_prime_pow Finset.univ hp hinj j]
    simpa using he j
  have hmain := prod_one_add_inv_sq_le_sub_one_div_totientPlus (by omega : 4 < n) hpow
  rw [hpf, Finset.prod_image (fun i _ j _ h ↦ hinj h),
    Finset.card_image_of_injective _ hinj, Finset.card_fin] at hmain
  exact hmain

/-- Universal disproof of the unrestricted indexed-product lower bound
$\prod_{j=1}^r (1 + p_j^{-2}) \le (n - 1) / \varphi^+(n)$ for $n = \prod_{j=1}^r p_j^{e_j}$
with $r \ge 1$ and $e_j \ge 2$, witnessed at $r = 1$, $p_1 = 2$, $e_1 = 2$ ($n = 4$). -/
theorem not_forall_prod_one_add_inv_sq_le_sub_one_div_totientPlus :
    ¬ ∀ (r : ℕ), 0 < r → ∀ (p e : Fin r → ℕ),
      (∀ j, (p j).Prime) → Function.Injective p → (∀ j, 2 ≤ e j) →
      (∏ j, (1 + 1 / (p j : ℚ) ^ 2)) ≤
        (((∏ j, p j ^ e j : ℕ) : ℚ) - 1) / ((∏ j, p j ^ e j).totientPlus : ℚ) := by
  intro hall
  have h := hall 1 (by decide) (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ Nat.prime_two)
    (fun i j _ ↦ Subsingleton.elim i j) (fun _ ↦ le_rfl)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at h
  have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
  rw [h4, totientPlus_four_eq] at h
  norm_num at h

end Papers.arxiv_2508_11660
