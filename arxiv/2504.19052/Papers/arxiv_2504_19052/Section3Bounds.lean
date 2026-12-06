module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_19052.HeightsAndMatveev
public import Papers.arxiv_2504_19052.KPellIdentities

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic
import Papers.arxiv_2504_19052.SmartAndGuzman

/-!
# Section 3 Bounds and Conditional Theorem 1.1 for $k$-Generalized Pell Numbers

This module formalizes Section 3 of Herbert Batte, *"On the Largest Prime factor of the
$k$-generalized Pell numbers"* (`arXiv:2504.19052v1`), establishing upper bounds on $n$ and $k$
in terms of the prime-support index $s$, lower bounds on the $s$-th prime $p_{s-1}$ in all
regimes, and the conditional lower bound $\mathcal{P}(P_n^{(k)}) > \frac{1}{104} \log \log n$
whenever $\mathcal{P}(P_n^{(k)}) > 2$.

## Main declarations

- `exists_prime_factorization_of_maxPrimeFacConv_le`: prime-support factorization of $P_n^{(k)}$
  in terms of the first $s$ primes when $\mathcal{P}(P_n^{(k)}) \le p_{s-1}$.
- `absLogHeight₁_kPellRoot_eq`, `absLogHeight₁_kPellRoot_le`: exact evaluation and upper bound for
  $h(\alpha(k)) = \frac{\log \alpha(k)}{k}$.
- `kPell_gamma1_ne_zero`, `abs_kPell_gamma1_lt`: nonvanishing and approximation bound for
  $\Gamma_1 = \bigl(\prod_i p_i^{\beta_i}\bigr) \alpha(k)^{-n} f_k(\alpha(k))^{-1} - 1$.
- `n_lt_matveev_kPell_of_bound`, `n_lt_matveev_kPell_of_factorization`, `lemma_3_1`:
  Matveev upper bound on $n$ and logarithmic bound
  $\log n < 27 s \log s + 5 s \log k + \log(10 s + 2 k)$.
- `nth_prime_gt_log_div_37_of_le`: lower bound $p_{s-1} > \frac{1}{37} \log n$ when $k \le s$.
- `k_lt_and_log_k_lt_of_goldenRatio_rpow_le`,
  `nth_prime_gt_log_div_104_of_goldenRatio_rpow_le`: bounds $k < 2547 s \log s$,
  $\log k < 14 \log s$, and $p_{s-1} > \frac{1}{104} \log n$ when $s < k$ and
  $n \ge \varphi^{k/2}$.
- `abs_kPellRoot_pow_sub_goldenRatio_pow_lt`, `abs_kPellBinetCoeff_sub_golden_lt`,
  `kPell_gamma2_ne_zero`, `abs_kPell_gamma2_lt`, `abs_kPell_gamma2_lt_sharp`: approximation of
  $\alpha(k)^n$ by $\varphi^{2n}$, $f_k(\alpha(k))$ by $(5 - \sqrt{5})/10$, and bounds on
  $|\Gamma_2|$ (both the $\varphi^{\min(2n, k/2)}$ form and the sharp $n / \varphi^{k-2}$ form).
- `min_two_n_k_div_two_lt`, `k_lt_of_min_eq_k_div_two`,
  `nth_prime_gt_log_log_div_35_of_case_I`, `nth_prime_gt_log_div_31_of_case_II`: Matveev bound
  for $\min(2n, k/2)$ and the Case I / Case II prime lower bounds when $s < k$ and
  $n < \varphi^{k/2}$.
- `theorem_1_1_of_two_lt_maxPrimeFacConv`: conditional Theorem 1.1 under
  $2 < \mathcal{P}(P_n^{(k)})$.

## Source correspondence

From `main.tex` (`arXiv:2504.19052v1`), Section 3 (`\label{Sec3p}`,
lines 289–566):
- Section 3.1 (`\label{subsec3.1p}`, `\label{lem3.1p}`, `\eqref{eq3.2p}`, `\eqref{eq3.5p}`,
  `\eqref{ps0}`): `exists_prime_factorization_of_maxPrimeFacConv_le`,
  `absLogHeight₁_kPellRoot_eq`, `absLogHeight₁_kPellRoot_le`, `kPell_gamma1_ne_zero`,
  `abs_kPell_gamma1_lt`, `n_lt_matveev_kPell_of_bound`, `n_lt_matveev_kPell_of_factorization`,
  `lemma_3_1`, `nth_prime_gt_log_div_37_of_le`.
- Section 3.2 (`\eqref{eq3.7p}`, `\eqref{ps1}`):
  `k_lt_and_log_k_lt_of_goldenRatio_rpow_le`, `nth_prime_gt_log_div_104_of_goldenRatio_rpow_le`.
- Section 3.3 (`\label{subsec3.3p}`, `\eqref{eq3.9p}`, `\eqref{eq3.10p}`, `\eqref{eq3.14p}`,
  `\eqref{min}`, `\eqref{eq3.16p}`, `\eqref{ps2}`, `\eqref{ps3}`):
  `abs_kPellRoot_pow_sub_goldenRatio_pow_lt`, `abs_kPellBinetCoeff_sub_golden_lt`,
  `kPell_gamma2_ne_zero`, `abs_kPell_gamma2_lt`, `abs_kPell_gamma2_lt_sharp`,
  `min_two_n_k_div_two_lt`, `k_lt_of_min_eq_k_div_two`, `nth_prime_gt_log_log_div_35_of_case_I`,
  `nth_prime_gt_log_div_31_of_case_II`, `theorem_1_1_of_two_lt_maxPrimeFacConv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Int Polynomial Finset Real
open scoped IntermediateField

section Helpers

private lemma log_lt_mul_log_two (x r : ℝ) (p q : ℕ) (hx : 0 < x) (hq : 0 < q)
    (hr : (p : ℝ) / (q : ℝ) ≤ r) (hpow : x ^ q < (2 : ℝ) ^ p) :
    Real.log x < r * Real.log 2 := by
  have hlog := Real.log_lt_log (pow_pos hx q) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdiv : Real.log x < ((p : ℝ) / (q : ℝ)) * Real.log 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hq_pos]
    linarith only [hlog]
  exact hdiv.trans_le (mul_le_mul_of_nonneg_right hr (Real.log_pos one_lt_two).le)

private lemma log_four_eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  norm_num

private lemma two_mul_log_two_le_log {n : ℕ} (hn : 4 ≤ n) :
    2 * Real.log 2 ≤ Real.log (n : ℝ) := by
  have h := Real.log_le_log (by norm_num) (by exact_mod_cast hn : (4 : ℝ) ≤ (n : ℝ))
  rwa [log_four_eq] at h

private lemma log_div_lt_self {x : ℝ} (hx : 1 ≤ x) : Real.log x < x := by
  linarith only [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]

private lemma log_120_mul_log_lt {s : ℕ} (hs : 2 ≤ s) :
    Real.log (120 * Real.log (s : ℝ)) < 8 * Real.log (s : ℝ) := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have h120 : Real.log (120 : ℝ) < 7 * Real.log 2 :=
    log_lt_mul_log_two 120 7 7 1 (by norm_num) one_pos (by norm_num) (by norm_num)
  have hll : Real.log (Real.log (s : ℝ)) ≤ Real.log (s : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hlogs_pos
  rw [Real.log_mul (by norm_num) hlogs_pos.ne']
  linarith only [h120, hlogs_ge, hll]

private lemma log_120_tight : Real.log (120 : ℝ) < (76 / 11 : ℝ) * Real.log 2 :=
  log_lt_mul_log_two 120 (76 / 11 : ℝ) 76 11 (by norm_num) (by decide) (by norm_num) (by norm_num)

private lemma log_three_gt : (3 / 2 : ℝ) * Real.log 2 < Real.log 3 := by
  have h := Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 3 < 3 ^ 2)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith only [h]

private lemma case_three_le_log_ub {A a M : ℝ} {s : ℕ} (hs : 3 ≤ s) (hM : 11 ≤ M)
    (hA : A < (M - 11) * ((9 / 2 : ℝ) * Real.log 2)) (ha : a ≤ 8) :
    A + a * Real.log (s : ℝ) + (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) +
      Real.log (Real.log (s : ℝ)) < M * (s : ℝ) * Real.log (s : ℝ) := by
  have hs_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogs_ge3 : Real.log 3 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_r
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hs_logs_lb : (9 / 2 : ℝ) * Real.log 2 < (s : ℝ) * Real.log (s : ℝ) := by
    nlinarith only [log_three_gt, hlogs_ge3, hs_r, Real.log_pos one_lt_two]
  have hA_lt : A < (M - 11) * ((s : ℝ) * Real.log (s : ℝ)) :=
    hA.trans_le (mul_le_mul_of_nonneg_left hs_logs_lb.le (by linarith only [hM]))
  have hll : Real.log (Real.log (s : ℝ)) < Real.log (s : ℝ) := by
    linarith only [Real.log_le_sub_one_of_pos hlogs_pos]
  have h120 := log_120_mul_log_lt (by omega : 2 ≤ s)
  have h_s120 : (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) <
      8 * ((s : ℝ) * Real.log (s : ℝ)) := by
    nlinarith only [h120, hs_r]
  have h_rest : a * Real.log (s : ℝ) + Real.log (Real.log (s : ℝ)) <
      3 * ((s : ℝ) * Real.log (s : ℝ)) := by
    nlinarith only [hll, ha, hs_r, hlogs_pos]
  linarith only [hA_lt, h_s120, h_rest]

private lemma lt_two_mul_rpow_120_step {x c a B : ℝ} {s : ℕ} (hx : 1 < x) (hs : 2 ≤ s)
    (hc : 4 < c) (ha : 0 ≤ a)
    (hdiv : x / Real.log x < c * (s : ℝ) ^ a * (120 * Real.log (s : ℝ)) ^ s)
    (hlogT : Real.log c + a * Real.log (s : ℝ) +
      (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) < B * (s : ℝ) * Real.log (s : ℝ)) :
    x < 2 * c * B * (s : ℝ) ^ (a + 1) * (120 * Real.log (s : ℝ)) ^ s * Real.log (s : ℝ) := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  set T : ℝ := c * (s : ℝ) ^ a * (120 * Real.log (s : ℝ)) ^ s
  have hT_gt4 : 4 < T := by
    have h1 : (1 : ℝ) ≤ (s : ℝ) ^ a := Real.one_le_rpow (by linarith) ha
    have h2 : (1 : ℝ) ≤ (120 * Real.log (s : ℝ)) ^ s :=
      one_le_pow₀ (by linarith only [hlogs_ge, Real.log_two_gt_d9])
    have hmul : c * 1 * 1 ≤ T := by dsimp [T]; gcongr
    linarith only [hc, hmul]
  have hguz := lt_two_mul_log_of_div_log_lt hT_gt4 hx hdiv
  have hlogT_eq : Real.log T = Real.log c + a * Real.log (s : ℝ) +
      (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) := by
    dsimp [T]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity), Real.log_pow]
  have hT_pos : 0 < T := by linarith only [hT_gt4]
  have hmul := mul_lt_mul_of_pos_left (hlogT_eq ▸ hlogT) (by linarith only [hT_pos] : 0 < 2 * T)
  have hrpow_s : (s : ℝ) ^ a * (s : ℝ) = (s : ℝ) ^ (a + 1) := by
    rw [Real.rpow_add (by positivity), Real.rpow_one]
  calc x < 2 * T * Real.log T := hguz
    _ < 2 * T * (B * (s : ℝ) * Real.log (s : ℝ)) := hmul
    _ = 2 * c * B * ((s : ℝ) ^ a * (s : ℝ)) * (120 * Real.log (s : ℝ)) ^ s *
        Real.log (s : ℝ) := by dsimp [T]; ring
    _ = _ := by rw [hrpow_s]

private lemma log_goldenRatio_gt : (481 / 1000 : ℝ) < Real.log Real.goldenRatio := by
  have hbound := Real.exp_bound (x := (481 / 1000 : ℝ)) (by norm_num) (n := 5) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hbound
  norm_num [Nat.factorial] at hbound
  have hexp_lt : Real.exp (481 / 1000 : ℝ) < 16178 / 10000 := by
    linarith only [(abs_le.mp hbound).2]
  have hsqrt5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ_gt : (1618 / 1000 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]; linarith only [hsqrt5]
  exact (Real.lt_log_iff_exp_lt Real.goldenRatio_pos).mpr (by linarith only [hexp_lt, hφ_gt])

private lemma sixteen_le_rpow_four_half {s : ℕ} (hs : 2 ≤ s) :
    (16 : ℝ) ≤ (s : ℝ) ^ (4.5 : ℝ) := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    _ ≤ (2 : ℝ) ^ (4.5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ ≤ (s : ℝ) ^ (4.5 : ℝ) := Real.rpow_le_rpow (by norm_num) hs_real (by norm_num)

end Helpers

section PrimeFactorizationAndHeight

/-- If the largest prime factor of $P_n^{(k)}$ ($n \ge 1$) is at most the $s$-th prime $p_{s-1}$
with $s \ge 1$, then $P_n^{(k)}$ factors as $\prod_{i=0}^{s-1} p_i^{\beta_i}$. -/
theorem exists_prime_factorization_of_maxPrimeFacConv_le {k n s : ℕ}
    (hn : 1 ≤ n) (hs : 1 ≤ s)
    (hle : maxPrimeFacConv (kPellStdSeq k n) ≤ Nat.nth Nat.Prime (s - 1)) :
    ∃ β : Fin s → ℕ,
      (kPellStdSeq k n : ℤ) = ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i := by
  have hP_pos : 0 < kPellStdSeq k n := kPellStdSeq_pos (by omega)
  set m : ℕ := (kPellStdSeq k n).toNat
  have hm_cast : (m : ℤ) = kPellStdSeq k n := Int.toNat_of_nonneg hP_pos.le
  have hm_ne : m ≠ 0 := by omega
  let β : Fin s → ℕ := fun i ↦ m.factorization (Nat.nth Nat.Prime i.1)
  refine ⟨β, ?_⟩
  rw [← hm_cast]
  have hprod_image :
      ∏ p ∈ Finset.image (fun i : Fin s ↦ Nat.nth Nat.Prime i.1) Finset.univ,
          p ^ m.factorization p =
        ∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i :=
    Finset.prod_image (fun _ _ _ _ hab ↦
      Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective hab))
  have hsub : m.factorization.support ⊆
      Finset.image (fun i : Fin s ↦ Nat.nth Nat.Prime i.1) Finset.univ := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ hp)
    have hp_le : p ≤ Nat.nth Nat.Prime (s - 1) :=
      (le_maxPrimeFacConv hP_pos.ne' hp_prime (hm_cast ▸ Int.natCast_dvd_natCast.mpr
        (Nat.dvd_of_mem_primeFactors (Nat.support_factorization m ▸ hp)))).trans hle
    have hcount_le : Nat.count Nat.Prime p ≤ s - 1 :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp
        (by rwa [Nat.nth_count hp_prime])
    exact Finset.mem_image.mpr
      ⟨⟨Nat.count Nat.Prime p, by omega⟩, Finset.mem_univ _, Nat.nth_count hp_prime⟩
  have hnat_eq : (∏ i : Fin s, Nat.nth Nat.Prime i.1 ^ β i) = m := by
    rw [← hprod_image, ← Finset.prod_subset hsub (fun p _ hpnot ↦ by
      simp [Finsupp.notMem_support_iff.mp hpnot])]
    exact Nat.prod_factorization_pow_eq_self hm_ne
  rw [← hnat_eq]
  push_cast
  rfl

private lemma isIntegral_rat_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    IsIntegral ℚ (Int.kPellRoot k) :=
  ⟨(Int.kPellCharPoly k).map (algebraMap ℤ ℚ), (Int.monic_kPellCharPoly k).map _,
    by rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap, Int.aeval_kPellRoot hk]⟩

private lemma primitiveMinpoly_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    TauCeti.primitiveMinpoly (Int.kPellRoot k) = Int.kPellCharPoly k :=
  TauCeti.primitiveMinpoly_eq_of_irreducible (irreducible_kPellCharPoly hk)
    (by rw [(Int.monic_kPellCharPoly k).leadingCoeff]; exact zero_lt_one)
    (Int.aeval_kPellRoot hk)

/-- Exact evaluation of the logarithmic Weil height of the dominant $k$-Pell root:
$h(\alpha(k)) = \frac{\log \alpha(k)}{k}$ for all $k \ge 2$. -/
theorem absLogHeight₁_kPellRoot_eq {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (Int.kPellRoot k) = Real.log (Int.kPellRoot k) / (k : ℝ) := by
  set α := Int.kPellRoot k
  have hα_alg : IsAlgebraic ℚ α := (isIntegral_rat_kPellRoot hk).isAlgebraic
  rw [absLogHeight₁_eq_primitiveMinpoly_sum hα_alg, primitiveMinpoly_kPellRoot hk,
    (Int.monic_kPellCharPoly k).leadingCoeff, Int.cast_one, Real.log_one, zero_add,
    minpoly_rat_kPellRoot hk, (Int.monic_kPellCharPoly k).natDegree_map,
    Int.natDegree_kPellCharPoly, Polynomial.aroots_map, Polynomial.aroots_def]
  set rts := ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).roots
  have hnodup : rts.Nodup := Int.nodup_roots_map_complex_kPellCharPoly hk
  have hmonicC : ((Int.kPellCharPoly k).map (algebraMap ℤ ℂ)).Monic :=
    (Int.monic_kPellCharPoly k).map _
  have hα_mem : (α : ℂ) ∈ rts := by
    rw [Polynomial.mem_roots hmonicC.ne_zero, Polynomial.IsRoot.def,
      Polynomial.eval_map_algebraMap]
    have hcast : aeval (α : ℂ) (Int.kPellCharPoly k) =
        ((aeval α (Int.kPellCharPoly k) : ℝ) : ℂ) := by
      rw [Int.aeval_kPellCharPoly_eq (by omega), Int.aeval_kPellCharPoly_eq (by omega)]
      push_cast; rfl
    rw [hcast, Int.aeval_kPellRoot hk, Complex.ofReal_zero]
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hα_mem
  have hnot : (α : ℂ) ∉ t := by rw [ht, Multiset.nodup_cons] at hnodup; exact hnodup.1
  have ht_zero : (t.map fun z ↦ Real.log (max 1 ‖z‖)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨z, hz_mem, rfl⟩ := Multiset.mem_map.mp hx
    have hz_rts : z ∈ rts := ht ▸ Multiset.mem_cons_of_mem hz_mem
    have hne : z ≠ (α : ℂ) := fun h ↦ hnot (h ▸ hz_mem)
    have hz_eval : aeval z (Int.kPellCharPoly k) = 0 := by
      rwa [Polynomial.mem_roots hmonicC.ne_zero, Polynomial.IsRoot.def,
        Polynomial.eval_map_algebraMap] at hz_rts
    rw [max_eq_left (norm_lt_one_of_aeval_kPellCharPoly_eq_zero_of_ne hk hz_eval hne).le,
      Real.log_one]
  rw [ht, Multiset.map_cons, Multiset.sum_cons, ht_zero, add_zero, Complex.norm_real,
    Real.norm_of_nonneg (Int.kPellRoot_pos hk).le, max_eq_right (Int.one_lt_kPellRoot hk).le,
    one_div_mul_eq_div]

/-- Upper bound $h(\alpha(k)) \le \frac{\log \alpha(k)}{k}$ for all $k \ge 2$. -/
theorem absLogHeight₁_kPellRoot_le {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (Int.kPellRoot k) ≤ Real.log (Int.kPellRoot k) / (k : ℝ) :=
  (absLogHeight₁_kPellRoot_eq hk).le

end PrimeFactorizationAndHeight

section GammaOneAndLemma31

private lemma isIntegral_int_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    IsIntegral ℤ (Int.kPellRoot k) :=
  ⟨Int.kPellCharPoly k, Int.monic_kPellCharPoly k,
    by rw [← Polynomial.aeval_def]; exact Int.aeval_kPellRoot hk⟩

private lemma isIntegral_int_kPellRoot_inv {k : ℕ} (hk : 2 ≤ k) :
    IsIntegral ℤ (Int.kPellRoot k)⁻¹ := by
  set α := Int.kPellRoot k
  have hα_int := isIntegral_int_kPellRoot hk
  have hα_ne : α ≠ 0 := (Int.kPellRoot_pos hk).ne'
  have heval : α ^ k - 2 * α ^ (k - 1) - ∑ j ∈ range (k - 1), α ^ j = 0 := by
    simpa [Int.aeval_kPellCharPoly_eq (by omega : 1 ≤ k)] using Int.aeval_kPellRoot hk
  have hsplit : ∑ j ∈ range (k - 1), α ^ j = 1 + α * ∑ j ∈ range (k - 2), α ^ j := by
    rw [show k - 1 = (k - 2) + 1 by omega, Finset.sum_range_succ', pow_zero, add_comm 1 _,
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
  have hmul : α * (α ^ (k - 1) - 2 * α ^ (k - 2) - ∑ j ∈ range (k - 2), α ^ j) = 1 := by
    have h1 : α * α ^ (k - 1) = α ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]
    have h2 : α * α ^ (k - 2) = α ^ (k - 1) := by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
    rw [mul_sub, mul_sub, h1, mul_left_comm, h2]
    linear_combination hsplit + heval
  have hinv_eq : α⁻¹ = α ^ (k - 1) - 2 * α ^ (k - 2) - ∑ j ∈ range (k - 2), α ^ j :=
    mul_left_cancel₀ hα_ne ((mul_inv_cancel₀ hα_ne).trans hmul.symm)
  have hsum_int : ∀ m : ℕ, IsIntegral ℤ (∑ j ∈ range m, α ^ j) := by
    intro m; induction m with
    | zero => simp [isIntegral_zero]
    | succ m ih => rw [Finset.sum_range_succ]; exact ih.add (hα_int.pow m)
  rw [hinv_eq]
  exact ((hα_int.pow (k - 1)).sub ((isIntegral_natCast 2).mul (hα_int.pow (k - 2)))).sub
    (hsum_int (k - 2))

private lemma isIntegral_int_kPellRoot_zpow {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    IsIntegral ℤ (Int.kPellRoot k ^ m) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simpa only [zpow_natCast] using (isIntegral_int_kPellRoot hk).pow n
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact (isIntegral_int_kPellRoot_inv hk).pow n

/-- Nonvanishing of $\Gamma_1 = \bigl(\prod_{i=0}^{s-1} p_i^{\beta_i}\bigr) \alpha(k)^{-n}
f_k(\alpha(k))^{-1} - 1$ for all $k \ge 2$, $n \in \mathbb{N}$, and $p, \beta : \mathrm{Fin}\,s
\to \mathbb{N}$. -/
theorem kPell_gamma1_ne_zero {k s : ℕ} (hk : 2 ≤ k) (n : ℕ) (p β : Fin s → ℕ) :
    (∏ i : Fin s, (p i : ℝ) ^ β i) * Int.kPellRoot k ^ (-(n : ℤ)) *
      (Int.kPellBinetCoeff k (Int.kPellRoot k)) ^ (-1 : ℤ) - 1 ≠ 0 := by
  intro hzero
  have hf_ne : Int.kPellBinetCoeff k (Int.kPellRoot k) ≠ 0 :=
    (Int.kPellBinetCoeff_kPellRoot_pos hk).ne'
  have heq : (∏ i : Fin s, (p i : ℝ) ^ β i) * Int.kPellRoot k ^ (-(n : ℤ)) *
      (Int.kPellBinetCoeff k (Int.kPellRoot k))⁻¹ = 1 := by
    simpa only [zpow_neg_one] using sub_eq_zero.mp hzero
  have hf_eq : Int.kPellBinetCoeff k (Int.kPellRoot k) =
      ((∏ i : Fin s, p i ^ β i : ℕ) : ℝ) * Int.kPellRoot k ^ (-(n : ℤ)) := by
    apply mul_right_cancel₀ (inv_ne_zero hf_ne)
    rw [mul_inv_cancel₀ hf_ne, ← heq]; push_cast; rfl
  exact not_isIntegral_int_kPellBinetCoeff hk
    (hf_eq ▸ (isIntegral_natCast _).mul (isIntegral_int_kPellRoot_zpow hk _))

/-- Approximation bound $|\Gamma_1| < 1.82 / \alpha(k)^n$ for $k \ge 2$ whenever
$P_n^{(k)} = \prod_{i=0}^{s-1} p_i^{\beta_i}$. -/
theorem abs_kPell_gamma1_lt {k n s : ℕ} (hk : 2 ≤ k) {p β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) = ∏ i : Fin s, (p i : ℤ) ^ β i) :
    |(∏ i : Fin s, (p i : ℝ) ^ β i) * Int.kPellRoot k ^ (-(n : ℤ)) *
        (Int.kPellBinetCoeff k (Int.kPellRoot k)) ^ (-1 : ℤ) - 1| <
      1.82 / Int.kPellRoot k ^ n := by
  set α := Int.kPellRoot k
  set c := Int.kPellBinetCoeff k α
  have hα_pos : 0 < α := Int.kPellRoot_pos hk
  have hc_pos : 0 < c := Int.kPellBinetCoeff_kPellRoot_pos hk
  have hden_pos : 0 < c * α ^ n := mul_pos hc_pos (pow_pos hα_pos n)
  have hP_cast : (∏ i : Fin s, (p i : ℝ) ^ β i) = (kPellStdSeq k n : ℝ) := by
    exact_mod_cast hprod.symm
  have hrew : (∏ i : Fin s, (p i : ℝ) ^ β i) * α ^ (-(n : ℤ)) * c ^ (-1 : ℤ) - 1 =
      ((kPellStdSeq k n : ℝ) - c * α ^ (n : ℤ)) / (c * α ^ n) := by
    rw [hP_cast, zpow_neg_one, zpow_neg, zpow_natCast]
    field_simp [hc_pos.ne', (pow_pos hα_pos n).ne']
  rw [hrew, abs_div, abs_of_pos hden_pos]
  have herr := (isKPellSequence_kPellStdSeq k).abs_sub_kPellBinetCoeff_mul_zpow_lt_half hk (n : ℤ)
  have hc_gt : (0.276 : ℝ) < c := Int.kPellBinetCoeff_kPellRoot_gt hk
  have hlt1 : |(kPellStdSeq k n : ℝ) - c * α ^ (n : ℤ)| / (c * α ^ n) <
      (1 / 2) / (c * α ^ n) := div_lt_div_of_pos_right herr hden_pos
  have hlt2 : (1 / 2 : ℝ) / (c * α ^ n) < 1.82 / α ^ n := by
    rw [div_lt_div_iff₀ hden_pos (pow_pos hα_pos n)]
    nlinarith only [hc_gt, pow_pos hα_pos n]
  exact hlt1.trans hlt2

/-- General Matveev upper bound on $n$ for any factorization $P_n^{(k)} = \prod_i p_i^{\beta_i}$
with $2 \le p_i \le P$. -/
theorem n_lt_matveev_kPell_of_bound {k n s P : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) (hP : 2 ≤ P)
    {p β : Fin s → ℕ} (hp2 : ∀ i : Fin s, 2 ≤ p i) (hpP : ∀ i : Fin s, p i ≤ P)
    (hprod : (kPellStdSeq k n : ℤ) = ∏ i : Fin s, (p i : ℤ) ^ β i) :
    (n : ℝ) < 4 * 10 ^ 10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
      (Real.log (k : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) := by
  set α := Int.kPellRoot k
  set γ := Int.kPellBinetCoeff k α
  let E : IntermediateField ℚ ℝ := ℚ⟮α⟯
  have hα_intQ : IsIntegral ℚ α := isIntegral_rat_kPellRoot hk
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hα_intQ
  have hdeg : Module.finrank ℚ E ≤ k := (finrank_adjoin_kPellRoot hk).le
  have hα_mem : α ∈ E := IntermediateField.mem_adjoin_simple_self ℚ α
  have hγ_mem : γ ∈ E := by
    dsimp [γ]; rw [Int.kPellBinetCoeff_def]
    refine E.div_mem (E.sub_mem hα_mem E.one_mem) (E.add_mem (E.sub_mem (E.mul_mem
      (E.add_mem (E.natCast_mem k) E.one_mem) (E.pow_mem hα_mem 2))
      (E.mul_mem (E.mul_mem (E.natCast_mem 3) (E.natCast_mem k)) hα_mem))
      (E.sub_mem (E.natCast_mem k) E.one_mem))
  have hβ : ∀ i : Fin s, (β i : ℝ) ≤ 1.4 * (n : ℝ) :=
    fun i ↦ (prime_exponent_lt hk hn hp2 hprod.symm i).le
  have hγ_pos : 0 < γ := Int.kPellBinetCoeff_kPellRoot_pos hk
  have hγ_gt : (0.276 : ℝ) < γ := Int.kPellBinetCoeff_kPellRoot_gt hk
  have hγ_log : |Real.log γ| ≤ 4.5 * (k : ℝ) ^ 2 * Real.log (k : ℝ) := by
    rw [abs_of_neg (Real.log_neg hγ_pos (by linarith only [Int.kPellBinetCoeff_kPellRoot_lt hk]))]
    have hlog_inv : -Real.log γ < Real.log 4 := by
      rw [← Real.log_inv]
      exact Real.log_lt_log (inv_pos.mpr hγ_pos) ((inv_lt_comm₀ hγ_pos (by norm_num)).mpr
        (by linarith only [hγ_gt]))
    have hlogk : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have h2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith only [h2]
    nlinarith only [hlog_inv, log_four_eq, hlogk, hk2, Real.log_pos one_lt_two]
  have hγ_ht : NumberField.absLogHeight₁ γ ≤ 4.5 * (k : ℝ) * Real.log (k : ℝ) := by
    dsimp [γ]; rw [Int.kPellBinetCoeff_def]
    exact (absLogHeight₁_ratFunc_kPell_lt_mul_log hk hα_intQ.isAlgebraic
      (Int.one_lt_kPellRoot hk) (Int.kPellRoot_lt_goldenRatio_sq hk)
      (absLogHeight₁_kPellRoot_le hk)).le
  have hΓ₁_ne := kPell_gamma1_ne_zero hk n p β
  have hmat := log_abs_kPell_matveev_gt hs hk hn hP E hdeg (fun i ↦ by have := hp2 i; omega) hpP
    hβ hα_mem hγ_mem (Int.one_lt_kPellRoot hk) (Int.kPellRoot_lt_goldenRatio_sq hk)
    (absLogHeight₁_kPellRoot_le hk) hγ_pos hγ_log hγ_ht hΓ₁_ne
  have hlog_upper :
      Real.log |(∏ i : Fin s, (p i : ℝ) ^ β i) * α ^ (-(n : ℤ)) * γ ^ (-1 : ℤ) - 1| <
        Real.log 1.82 - (n : ℝ) * Real.log α := by
    have h1 := Real.log_lt_log (abs_pos.mpr hΓ₁_ne) (abs_kPell_gamma1_lt hk hprod)
    rw [Real.log_div (by norm_num) (pow_ne_zero n (Int.kPellRoot_pos hk).ne'), Real.log_pow] at h1
    linarith only [h1]
  set R : ℝ := 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
    (Real.log (k : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ)
  have hlog2_gt := Real.log_two_gt_d9
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hP_real : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
  have hlogP_ge : Real.log 2 ≤ Real.log (P : ℝ) := Real.log_le_log (by norm_num) hP_real
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := two_mul_log_two_le_log hn
  have hR_lb : (10 ^ 4 : ℝ) ≤ R := by
    have h1 : (20 : ℝ) ^ 2 ≤ (30 * Real.log (P : ℝ)) ^ s :=
      (pow_le_pow_right₀ (by norm_num) hs).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hlogP_ge, hlog2_gt]) s)
    have h2 : (16 : ℝ) ≤ (s : ℝ) ^ (4.5 : ℝ) := sixteen_le_rpow_four_half hs
    have h3 : (64 : ℝ) ≤ (k : ℝ) ^ (4 + s) :=
      (by norm_num : (64 : ℝ) ≤ 2 ^ 6).trans
        ((pow_le_pow_right₀ (by norm_num) (by omega)).trans
          (pow_le_pow_left₀ (by norm_num) hk_real _))
    have h4 : (0.69 : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hlogk_ge, hlog2_gt]) 2
    have h5 : (1.38 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge, hlog2_gt]
    calc (10 ^ 4 : ℝ) ≤ 20 ^ 2 * 16 * 64 * 0.69 ^ 2 * 1.38 := by norm_num
      _ ≤ (30 * Real.log (P : ℝ)) ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
          (Real.log (k : ℝ)) ^ 2 * Real.log (n : ℝ) := by gcongr
      _ = R := by dsimp [R]; rw [mul_pow]; ring
  have hlog182 : Real.log (1.82 : ℝ) < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith only [Real.exp_one_gt_d9])
  have hn_mul : (n : ℝ) * Real.log 2 < (n : ℝ) * Real.log α :=
    mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (Int.two_lt_kPellRoot hk))
      (by positivity)
  have h1 : 1.7 * 10 ^ 10 * R + 1 < 4 * Real.log 2 * 10 ^ 10 * R := by
    nlinarith only [hR_lb, hlog2_gt]
  have hlt : (n : ℝ) * Real.log 2 < (4 * 10 ^ 10 * R) * Real.log 2 := by
    linarith only [hn_mul, hmat, hlog_upper, hlog182, h1,
      show 1.7 * 10 ^ 10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
        (Real.log (k : ℝ)) ^ 2 * (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) =
        1.7 * 10 ^ 10 * R by dsimp [R]; ring]
  exact (_root_.lt_of_mul_lt_mul_right hlt (Real.log_pos one_lt_two).le).trans_eq
    (by dsimp [R]; ring)

/-- Matveev upper bound (Eq. (3.5)) when $P_n^{(k)}$ factors over the first $s$ primes. -/
theorem n_lt_matveev_kPell_of_factorization {k n s : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    (n : ℝ) < 4 * 10 ^ 10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
      (Real.log (k : ℝ)) ^ 2 *
      (Real.log (Nat.nth Nat.Prime (s - 1) : ℝ)) ^ s * Real.log (n : ℝ) :=
  n_lt_matveev_kPell_of_bound hk hn hs
    (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).two_le
    (fun i ↦ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).two_le)
    (fun i ↦ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by have := i.2; omega))
    hprod

/-- Lemma 3.1: for $n \ge 4$, $k \ge 2$, and $s \ge 2$, if $P_n^{(k)}$ factors over the first $s$
primes, then $\log n < 27 s \log s + 5 s \log k + \log(10 s + 2 k)$. -/
theorem lemma_3_1 {k n s : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s)
    {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    Real.log (n : ℝ) < 27 * (s : ℝ) * Real.log (s : ℝ) +
      5 * (s : ℝ) * Real.log (k : ℝ) + Real.log (10 * (s : ℝ) + 2 * (k : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hps_pos : (0 : ℝ) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
    exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).pos
  have hlog_ps : Real.log (Nat.nth Nat.Prime (s - 1) : ℝ) < 2 * Real.log (s : ℝ) := by
    have h := Real.log_lt_log hps_pos (cast_nth_prime_sub_one_lt_sq hs)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlog_ps_nn : 0 ≤ Real.log (Nat.nth Nat.Prime (s - 1) : ℝ) :=
    Real.log_nonneg (by
      exact_mod_cast (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).one_lt.le)
  have h30_pow : (30 : ℝ) ^ s * (Real.log (Nat.nth Nat.Prime (s - 1) : ℝ)) ^ s <
      (60 * Real.log (s : ℝ)) ^ s := by
    rw [← mul_pow, show (60 : ℝ) * Real.log (s : ℝ) = 30 * (2 * Real.log (s : ℝ)) by ring]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlog_ps (by norm_num))
      (mul_nonneg (by norm_num) hlog_ps_nn) (by omega)
  set T : ℝ := 4 * 10 ^ 10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
    (Real.log (k : ℝ)) ^ 2 * (60 * Real.log (s : ℝ)) ^ s
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := two_mul_log_two_le_log hn
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge, hlog2_gt]
  have hlogs_pos : 0 < Real.log (s : ℝ) := by linarith only [hlogs_ge, hlog2_gt]
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge, hlog2_gt]
  have hn_div_lt : (n : ℝ) / Real.log (n : ℝ) < T := by
    rw [div_lt_iff₀ hlogn_pos]
    calc (n : ℝ)
        < 4 * 10 ^ 10 * 30 ^ s * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
            (Real.log (k : ℝ)) ^ 2 * (Real.log (Nat.nth Nat.Prime (s - 1) : ℝ)) ^ s *
            Real.log (n : ℝ) := n_lt_matveev_kPell_of_factorization hk hn hs hprod
      _ = 4 * 10 ^ 10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
            (Real.log (k : ℝ)) ^ 2 *
            ((30 : ℝ) ^ s * (Real.log (Nat.nth Nat.Prime (s - 1) : ℝ)) ^ s) *
            Real.log (n : ℝ) := by ring
      _ < T * Real.log (n : ℝ) := by
          dsimp [T]
          exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h30_pow (by positivity)) hlogn_pos
  have hT_gt4 : 4 < T := by
    have h1 : (1 : ℝ) ≤ (s : ℝ) ^ (4.5 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (1 : ℝ) ≤ (k : ℝ) ^ (4 + s) := one_le_pow₀ (by linarith)
    have h3 : (0.69 : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hlogk_ge, hlog2_gt]) 2
    have h4 : (60 * 0.69 : ℝ) ^ 2 ≤ (60 * Real.log (s : ℝ)) ^ s :=
      (pow_le_pow_right₀ (by norm_num) hs).trans
        (pow_le_pow_left₀ (by positivity) (by linarith only [hlogs_ge, hlog2_gt]) s)
    calc (4 : ℝ) < 4 * 10 ^ 10 * 1 * 1 * 0.69 ^ 2 * (60 * 0.69) ^ 2 := by norm_num
      _ ≤ T := by dsimp [T]; gcongr
  have hguz := lt_two_mul_log_of_div_log_lt hT_gt4 (by exact_mod_cast (by omega : 1 < n)) hn_div_lt
  have hlog810 : Real.log (8 * 10 ^ 10 : ℝ) < 25.19 := by
    have h := log_lt_mul_log_two (8 * 10 ^ 10 : ℝ) (109 / 3 : ℝ) 109 3
      (by positivity) (by decide) (by norm_num) (by norm_num)
    linarith only [h, hlog2_lt]
  have hlog410 : Real.log (4 * 10 ^ 10 : ℝ) < 25 := by
    have h := log_lt_mul_log_two (4 * 10 ^ 10 : ℝ) 36 36 1
      (by positivity) one_pos (by norm_num) (by norm_num)
    linarith only [h, hlog2_lt]
  have hlog60 : Real.log (60 : ℝ) < 6 * Real.log 2 :=
    log_lt_mul_log_two 60 6 6 1 (by norm_num) one_pos (by norm_num) (by norm_num)
  have hlog_logk := Real.log_le_sub_one_of_pos hlogk_pos
  have hlog_logs := Real.log_le_sub_one_of_pos hlogs_pos
  have h60_logs_le : Real.log (60 * Real.log (s : ℝ)) ≤ 3.16 + Real.log (s : ℝ) := by
    rw [Real.log_mul (by norm_num) hlogs_pos.ne']
    linarith only [hlog60, hlog2_lt, hlog_logs]
  have hlogT_ub : Real.log T < (k : ℝ) * (s : ℝ) * (10 * (s : ℝ) + 2 * (k : ℝ)) := by
    have hlogs_lt_s := log_div_lt_self (by linarith only [hs_real] : 1 ≤ (s : ℝ))
    have h60_logs : Real.log (60 * Real.log (s : ℝ)) < 4.2 + (s : ℝ) := by
      linarith only [h60_logs_le, hlogs_lt_s]
    have hterm_k : ((4 + s : ℕ) : ℝ) * Real.log (k : ℝ) + 2 * Real.log (Real.log (k : ℝ)) <
        2 * (s : ℝ) * (k : ℝ) ^ 2 := by
      have h1 : (6 + (s : ℝ)) * Real.log (k : ℝ) < (6 + (s : ℝ)) * (k : ℝ) :=
        mul_lt_mul_of_pos_left (log_div_lt_self (by linarith)) (by positivity)
      have hsk2 : 6 + (s : ℝ) ≤ 2 * (s : ℝ) * (k : ℝ) := by nlinarith only [hk_real, hs_real]
      have h2 : (6 + (s : ℝ)) * (k : ℝ) ≤ 2 * (s : ℝ) * (k : ℝ) ^ 2 := by
        nlinarith only [hsk2, hk_real]
      have h3 : ((4 + s : ℕ) : ℝ) * Real.log (k : ℝ) + 2 * Real.log (Real.log (k : ℝ)) ≤
          (6 + (s : ℝ)) * Real.log (k : ℝ) := by push_cast; linarith only [hlog_logk]
      linarith only [h1, h2, h3]
    have hterm_s : Real.log (4 * 10 ^ 10 : ℝ) + 4.5 * Real.log (s : ℝ) +
        (s : ℝ) * Real.log (60 * Real.log (s : ℝ)) < 10 * (s : ℝ) ^ 2 * (k : ℝ) := by
      calc Real.log (4 * 10 ^ 10 : ℝ) + 4.5 * Real.log (s : ℝ) +
            (s : ℝ) * Real.log (60 * Real.log (s : ℝ))
          < 25 + 4.5 * (s : ℝ) + (s : ℝ) * (4.2 + (s : ℝ)) := by gcongr
        _ ≤ 10 * (s : ℝ) ^ 2 * (k : ℝ) := by nlinarith only [hk_real, hs_real]
    have hlogT_eq : Real.log T =
        Real.log (4 * 10 ^ 10 : ℝ) + 4.5 * Real.log (s : ℝ) +
          ((4 + s : ℕ) : ℝ) * Real.log (k : ℝ) + 2 * Real.log (Real.log (k : ℝ)) +
          (s : ℝ) * Real.log (60 * Real.log (s : ℝ)) := by
      dsimp [T]
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [hlogT_eq]
    linarith only [hterm_k, hterm_s, show 10 * (s : ℝ) ^ 2 * (k : ℝ) + 2 * (s : ℝ) * (k : ℝ) ^ 2 =
      (k : ℝ) * (s : ℝ) * (10 * (s : ℝ) + 2 * (k : ℝ)) by ring]
  have hn_ub : (n : ℝ) < 8 * 10 ^ 10 * (s : ℝ) ^ (5.5 : ℝ) * (k : ℝ) ^ (7 + s) *
      (60 * Real.log (s : ℝ)) ^ s * (10 * (s : ℝ) + 2 * (k : ℝ)) := by
    have hlogk_sq : (Real.log (k : ℝ)) ^ 2 < (k : ℝ) ^ 2 :=
      pow_lt_pow_left₀ (log_div_lt_self (by linarith)) hlogk_pos.le (by decide)
    have hT_lt : T < 4 * 10 ^ 10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
        (k : ℝ) ^ 2 * (60 * Real.log (s : ℝ)) ^ s := by dsimp [T]; gcongr
    have hmul_T := mul_lt_mul hT_lt hlogT_ub.le (Real.log_pos (by linarith only [hT_gt4]))
      (by positivity)
    calc (n : ℝ) < 2 * T * Real.log T := hguz
      _ < 2 * (4 * 10 ^ 10 * (s : ℝ) ^ (4.5 : ℝ) * (k : ℝ) ^ (4 + s) *
            (k : ℝ) ^ 2 * (60 * Real.log (s : ℝ)) ^ s) *
          ((k : ℝ) * (s : ℝ) * (10 * (s : ℝ) + 2 * (k : ℝ))) := by linarith only [hmul_T]
      _ = 8 * 10 ^ 10 * ((s : ℝ) ^ (4.5 : ℝ) * (s : ℝ)) *
            ((k : ℝ) ^ (4 + s) * (k : ℝ) ^ 2 * (k : ℝ)) *
            (60 * Real.log (s : ℝ)) ^ s * (10 * (s : ℝ) + 2 * (k : ℝ)) := by ring
      _ = _ := by
          rw [show (s : ℝ) ^ (4.5 : ℝ) * (s : ℝ) = (s : ℝ) ^ (5.5 : ℝ) by
              rw [show (5.5 : ℝ) = 4.5 + (1 : ℕ) by norm_num, Real.rpow_add_natCast (by positivity),
                pow_one],
            ← pow_add, ← pow_succ, show 4 + s + 2 + 1 = 7 + s by omega]
  have hlog_n := Real.log_lt_log (by positivity) hn_ub
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity), Real.log_pow, Real.log_pow] at hlog_n
  push_cast at hlog_n
  have hk_term : ((7 : ℝ) + (s : ℝ)) * Real.log (k : ℝ) ≤ 5 * (s : ℝ) * Real.log (k : ℝ) := by
    nlinarith only [hs_real, hlogk_pos]
  have hs_term : Real.log (8 * 10 ^ 10 : ℝ) + 5.5 * Real.log (s : ℝ) +
      (s : ℝ) * Real.log (60 * Real.log (s : ℝ)) < 27 * (s : ℝ) * Real.log (s : ℝ) := by
    nlinarith only [hlog810, h60_logs_le, hs_real, hlogs_ge, hlog2_gt]
  linarith only [hlog_n, hk_term, hs_term]

end GammaOneAndLemma31

section CaseKLeS

/-- If $k \le s$ (with $n \ge 4$, $k \ge 2$, $s \ge 2$) and $P_n^{(k)}$ factors over the first $s$
primes, then $p_{s-1} > \frac{1}{37} \log n$. -/
theorem nth_prime_gt_log_div_37_of_le {k n s : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) (hks : k ≤ s) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    (1 / 37 : ℝ) * Real.log (n : ℝ) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (s : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hks)
  have hlin_le : 10 * (s : ℝ) + 2 * (k : ℝ) ≤ 12 * (s : ℝ) := by
    linarith only [show (k : ℝ) ≤ (s : ℝ) by exact_mod_cast hks]
  have h12s_lt : 12 * (s : ℝ) < (s : ℝ) ^ 5 := by
    rcases eq_or_lt_of_le hs with rfl | hs3
    · norm_num
    · have hs3_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      have h12 : (12 : ℝ) < (s : ℝ) ^ 4 :=
        (by norm_num : (12 : ℝ) < 3 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hs3_r 4)
      calc 12 * (s : ℝ) < (s : ℝ) ^ 4 * (s : ℝ) := mul_lt_mul_of_pos_right h12 (by linarith)
        _ = (s : ℝ) ^ 5 := by ring
  have hlog_12s : Real.log (10 * (s : ℝ) + 2 * (k : ℝ)) < 5 * Real.log (s : ℝ) := by
    have h := Real.log_lt_log (by positivity) (hlin_le.trans_lt h12s_lt)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hlem := lemma_3_1 hk hn hs hprod
  have hlogn_lt : Real.log (n : ℝ) < 37 * (s : ℝ) * Real.log (s : ℝ) := by
    nlinarith only [hlem, hlogk_le, hlog_12s, hs_real, hlogs_pos]
  linarith only [hlogn_lt, mul_log_lt_nth_prime_sub_one hs]

private lemma log_lt_mul_log_of_lt {k n s : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) (hsk : s < k) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    Real.log (n : ℝ) < 37 * (s : ℝ) * Real.log (k : ℝ) := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogs_lt : Real.log (s : ℝ) < Real.log (k : ℝ) :=
    Real.log_lt_log (by linarith) (by exact_mod_cast hsk)
  have hlin_lt : 10 * (s : ℝ) + 2 * (k : ℝ) < 12 * (k : ℝ) := by
    linarith only [show (s : ℝ) < (k : ℝ) by exact_mod_cast hsk]
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have h12 : (12 : ℝ) < (k : ℝ) ^ 4 :=
    (by norm_num : (12 : ℝ) < 3 ^ 4).trans_le (pow_le_pow_left₀ (by norm_num) hk3 4)
  have h12k_lt : 12 * (k : ℝ) < (k : ℝ) ^ 5 := by
    calc 12 * (k : ℝ) < (k : ℝ) ^ 4 * (k : ℝ) := mul_lt_mul_of_pos_right h12 (by linarith)
      _ = (k : ℝ) ^ 5 := by ring
  have hlog_12k : Real.log (10 * (s : ℝ) + 2 * (k : ℝ)) < 5 * Real.log (k : ℝ) := by
    have h := Real.log_lt_log (by positivity) (hlin_lt.trans h12k_lt)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  nlinarith only [lemma_3_1 hk hn hs hprod, hlogs_lt, hlog_12k, hs_real, hlogk_pos]

end CaseKLeS

section Subsection32

/-- In Subsection 3.2 ($s < k$ and $n \ge \varphi^{k/2}$), one has $k < 2547 s \log s$ and
$\log k < 14 \log s$. -/
theorem k_lt_and_log_k_lt_of_goldenRatio_rpow_le {k n s : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) (hsk : s < k)
    (hn_ge : Real.goldenRatio ^ ((k : ℝ) / 2) ≤ (n : ℝ)) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    (k : ℝ) < 2547 * (s : ℝ) * Real.log (s : ℝ) ∧
      Real.log (k : ℝ) < 14 * Real.log (s : ℝ) := by
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have hlogn_ge : ((k : ℝ) / 2) * Real.log Real.goldenRatio ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos Real.goldenRatio_pos _) hn_ge
    rwa [Real.log_rpow Real.goldenRatio_pos] at h
  have hlogn_lt := log_lt_mul_log_of_lt hk hn hs hsk hprod
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hk_div : (k : ℝ) / Real.log (k : ℝ) < 154 * (s : ℝ) := by
    rw [div_lt_iff₀ hlogk_pos]
    nlinarith only [hlogn_ge, hlogn_lt, log_goldenRatio_gt, hlogk_pos, hs_real, hk_real]
  have hguz := lt_two_mul_log_of_div_log_lt (by linarith : 4 < 154 * (s : ℝ)) (by linarith) hk_div
  have hlog154 : Real.log (154 : ℝ) < (189 / 26 : ℝ) * Real.log 2 :=
    log_lt_mul_log_two 154 (189 / 26 : ℝ) 189 26 (by norm_num) (by decide) (by norm_num)
      (by norm_num)
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hk_lt : (k : ℝ) < 2547 * (s : ℝ) * Real.log (s : ℝ) := by
    have hlog_mul : Real.log (154 * (s : ℝ)) < (215 / 26 : ℝ) * Real.log (s : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      linarith only [hlog154, hlogs_ge]
    nlinarith only [hguz, hlog_mul, hs_real, hlogs_pos]
  have hlogk_lt : Real.log (k : ℝ) < 14 * Real.log (s : ℝ) := by
    have h2547 : (2547 : ℝ) < (s : ℝ) ^ 12 :=
      (by norm_num : (2547 : ℝ) < 2 ^ 12).trans_le (pow_le_pow_left₀ (by norm_num) hs_real 12)
    have hk_s14 : (k : ℝ) < (s : ℝ) ^ 14 := by
      calc (k : ℝ) < 2547 * (s : ℝ) * Real.log (s : ℝ) := hk_lt
        _ < ((s : ℝ) ^ 12 * (s : ℝ)) * (s : ℝ) :=
          mul_lt_mul (mul_lt_mul_of_pos_right h2547 (by linarith))
            (log_div_lt_self (by linarith)).le hlogs_pos (by positivity)
        _ = (s : ℝ) ^ 14 := by ring
    have h := Real.log_lt_log (by linarith) hk_s14
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  exact ⟨hk_lt, hlogk_lt⟩

/-- In Subsection 3.2 ($s < k$ and $n \ge \varphi^{k/2}$), one has
$p_{s-1} > \frac{1}{104} \log n$. -/
theorem nth_prime_gt_log_div_104_of_goldenRatio_rpow_le {k n s : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) (hsk : s < k)
    (hn_ge : Real.goldenRatio ^ ((k : ℝ) / 2) ≤ (n : ℝ)) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    (1 / 104 : ℝ) * Real.log (n : ℝ) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  obtain ⟨hk_lt, hlogk_lt⟩ :=
    k_lt_and_log_k_lt_of_goldenRatio_rpow_le hk hn hs hsk hn_ge hprod
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hlin_lt : 10 * (s : ℝ) + 2 * (k : ℝ) < (s : ℝ) ^ (7 * s) := by
    have h1 : 10 * (s : ℝ) + 2 * (k : ℝ) < 10 * (s : ℝ) + 5094 * (s : ℝ) * Real.log (s : ℝ) := by
      linarith only [hk_lt]
    rcases eq_or_lt_of_le hs with rfl | hs3
    · have hlog2_lt : Real.log (2 : ℝ) < 1 := by linarith only [Real.log_two_lt_d9]
      norm_num at h1 ⊢
      linarith only [h1, hlog2_lt]
    · have hs3_r : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs3
      have hlogs_lt := log_div_lt_self (by linarith only [hs_real] : 1 ≤ (s : ℝ))
      have h5104 : (5104 : ℝ) < (s : ℝ) ^ 10 :=
        (by norm_num : (5104 : ℝ) < 3 ^ 10).trans_le (pow_le_pow_left₀ (by norm_num) hs3_r 10)
      have h3 : 5104 * (s : ℝ) ^ 2 < (s : ℝ) ^ 12 := by
        calc 5104 * (s : ℝ) ^ 2 < (s : ℝ) ^ 10 * (s : ℝ) ^ 2 :=
              mul_lt_mul_of_pos_right h5104 (by positivity)
          _ = (s : ℝ) ^ 12 := by ring
      have h4 : (s : ℝ) ^ 12 ≤ (s : ℝ) ^ (7 * s) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith only [h1, hlogs_lt, h3, h4, hs_real]
  have hlog_lin : Real.log (10 * (s : ℝ) + 2 * (k : ℝ)) < 7 * (s : ℝ) * Real.log (s : ℝ) := by
    have h := Real.log_lt_log (by positivity) hlin_lt
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith only [h]
  have hlogn_lt : Real.log (n : ℝ) < 104 * (s : ℝ) * Real.log (s : ℝ) := by
    nlinarith only [lemma_3_1 hk hn hs hprod, hlogk_lt, hlog_lin, hs_real]
  linarith only [hlogn_lt, mul_log_lt_nth_prime_sub_one hs]

end Subsection32

section Subsection33

private lemma abs_kPellRoot_pow_sub_goldenRatio_pow_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    |Int.kPellRoot k ^ n - Real.goldenRatio ^ (2 * n)| ≤
      Real.goldenRatio ^ (2 * n) * (n : ℝ) / Real.goldenRatio ^ k := by
  set α := Int.kPellRoot k
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_ne : φ ≠ 0 := hφ_pos.ne'
  have hα_lt : α < φ ^ 2 := Int.kPellRoot_lt_goldenRatio_sq hk
  have hα_gt : φ ^ 2 * (1 - φ ^ (-(k : ℤ))) < α := goldenRatio_sq_mul_one_sub_lt_kPellRoot hk
  set x : ℝ := (φ ^ 2 - α) / φ ^ 2
  have hx_lt : x < φ ^ (-(k : ℤ)) := by rw [div_lt_iff₀ (pow_pos hφ_pos 2)]; linarith only [hα_gt]
  have hx_lt_one : x < 1 := hx_lt.trans (zpow_lt_one_of_neg₀ Real.one_lt_goldenRatio (by omega))
  have hα_eq : α = φ ^ 2 * (1 - x) := by dsimp [x]; field_simp [hφ_ne]; ring
  have hbern : 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
    have h := one_add_mul_le_pow (by linarith only [hx_lt_one] : -2 ≤ -x) n
    simpa [sub_eq_add_neg, mul_neg] using h
  have hα_ge : φ ^ (2 * n) * (1 - (n : ℝ) * x) ≤ α ^ n := by
    rw [hα_eq, mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_left hbern (pow_pos hφ_pos _).le
  have hα_pow_le : α ^ n ≤ φ ^ (2 * n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (Int.kPellRoot_pos hk).le hα_lt.le n
  rw [abs_of_nonpos (sub_nonpos.mpr hα_pow_le), neg_sub]
  calc φ ^ (2 * n) - α ^ n
      ≤ φ ^ (2 * n) * (n : ℝ) * x := by linarith only [hα_ge]
    _ ≤ φ ^ (2 * n) * (n : ℝ) * φ ^ (-(k : ℤ)) := by gcongr
    _ = φ ^ (2 * n) * (n : ℝ) / φ ^ k := by rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- In Subsection 3.3 ($n < \varphi^{k/2}$), Eq. (3.9):
$|\alpha(k)^n - \varphi^{2n}| < \varphi^{2n} / \varphi^{k/2 - 2}$. -/
theorem abs_kPellRoot_pow_sub_goldenRatio_pow_lt {k n : ℕ} (hk : 2 ≤ k)
    (hn : (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2)) :
    |Int.kPellRoot k ^ n - Real.goldenRatio ^ (2 * n)| <
      Real.goldenRatio ^ (2 * n) / Real.goldenRatio ^ ((k : ℝ) / 2 - 2) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hnum_lt : Real.goldenRatio ^ (2 * n) * (n : ℝ) / Real.goldenRatio ^ k <
      Real.goldenRatio ^ (2 * n) * Real.goldenRatio ^ ((k : ℝ) / 2) / Real.goldenRatio ^ k := by
    gcongr
  have hpow : Real.goldenRatio ^ (k : ℝ) =
      Real.goldenRatio ^ ((k : ℝ) / 2) * Real.goldenRatio ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_add hφ_pos]; congr 1; ring
  have hsplit : Real.goldenRatio ^ (2 * n) * Real.goldenRatio ^ ((k : ℝ) / 2) /
      Real.goldenRatio ^ k =
      Real.goldenRatio ^ (2 * n) / Real.goldenRatio ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast Real.goldenRatio k, hpow]
    field_simp [(Real.rpow_pos_of_pos hφ_pos _).ne']
  have htail : Real.goldenRatio ^ (2 * n) / Real.goldenRatio ^ ((k : ℝ) / 2) <
      Real.goldenRatio ^ (2 * n) / Real.goldenRatio ^ ((k : ℝ) / 2 - 2) :=
    div_lt_div_of_pos_left (pow_pos hφ_pos _) (Real.rpow_pos_of_pos hφ_pos _)
      (Real.rpow_lt_rpow_of_exponent_lt Real.one_lt_goldenRatio (by linarith))
  exact (abs_kPellRoot_pow_sub_goldenRatio_pow_le hk n).trans_lt
    ((hnum_lt.trans_eq hsplit).trans htail)

/-- In Subsection 3.3, Eq. (3.10): for all $k \ge 2$,
$|f_k(\alpha(k)) - \frac{5 - \sqrt{5}}{10}| < \frac{k}{\varphi^{k - 2}}$. -/
theorem abs_kPellBinetCoeff_sub_golden_lt {k : ℕ} (hk : 2 ≤ k) :
    |Int.kPellBinetCoeff k (Int.kPellRoot k) - (5 - Real.sqrt 5) / 10| <
      (k : ℝ) / Real.goldenRatio ^ (k - 2) := by
  set α := Int.kPellRoot k
  set φ := Real.goldenRatio
  have hα_pos : 0 < α := Int.kPellRoot_pos hk
  have hα_gt2 : 2 < α := Int.two_lt_kPellRoot hk
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_lt_α : φ < α := Real.goldenRatio_lt_two.trans hα_gt2
  have hf_pos : 0 < Int.kPellBinetCoeff k α := Int.kPellBinetCoeff_kPellRoot_pos hk
  have hf_lt : Int.kPellBinetCoeff k α < 1 / 2 := Int.kPellBinetCoeff_kPellRoot_lt hk
  set A : ℝ := (α + 1) - (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1)
  set B : ℝ := φ ^ 2 + 1
  have hA_eq : Int.kPellBinetCoeff k α = 1 / A := by
    have hden_ne : (k : ℝ) * (α ^ 2 - 3 * α + 1) + α ^ 2 - 1 ≠ 0 := by
      intro h0
      have h := Int.kPellBinetCoeff_eq_alt (F := ℝ) k α
      rw [h0, div_zero] at h
      linarith only [hf_pos, h]
    have hquad := Int.kPellRoot_zpow_one_sub_eq_quad hk
    have hA_num : A * (α - 1) = (k : ℝ) * (α ^ 2 - 3 * α + 1) + α ^ 2 - 1 := by
      dsimp [A]; rw [sub_mul, div_mul_cancel₀ _ (by linarith only [hα_gt2])]
      linear_combination -(k : ℝ) * hquad
    rw [Int.kPellBinetCoeff_eq_alt, ← hA_num]
    have hA_ne : A ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hA_num; exact hden_ne hA_num.symm
    field_simp [hA_ne, (by linarith only [hα_gt2] : α - 1 ≠ 0)]
  have hB_eq : (5 - Real.sqrt 5) / 10 = 1 / B := by
    have hB_val : B = (5 + Real.sqrt 5) / 2 := by dsimp [B]; rw [Real.goldenRatio_sq_eq]; ring
    rw [hB_val, eq_div_iff (by positivity)]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hA_gt2 : 2 < A := by
    have hA_pos : 0 < A := by
      by_contra! hle
      linarith only [hf_pos, hA_eq, div_nonpos_of_nonneg_of_nonpos zero_le_one hle]
    rw [hA_eq, one_div_lt hA_pos (by norm_num)] at hf_lt
    linarith only [hf_lt]
  have hB_gt3 : 3 < B := by
    dsimp [B]; rw [Real.goldenRatio_sq]; linarith only [Real.one_lt_goldenRatio]
  have hAB_gt6 : 6 < A * B := by nlinarith only [hA_gt2, hB_gt3]
  have hdiff : Int.kPellBinetCoeff k α - (5 - Real.sqrt 5) / 10 =
      ((φ ^ 2 - α) + (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1)) / (A * B) := by
    have hB_sub_A : B - A = (φ ^ 2 - α) + (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1) := by
      dsimp [A, B]; ring
    rw [hA_eq, hB_eq, ← hB_sub_A]
    field_simp [(by linarith only [hA_gt2] : A ≠ 0), (by linarith only [hB_gt3] : B ≠ 0)]
  have hnum_pos : 0 < (φ ^ 2 - α) + (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1) := by
    have h1 := sub_pos.mpr (Int.kPellRoot_lt_goldenRatio_sq hk)
    have h2 : 0 < (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1) :=
      div_pos (mul_pos (by positivity) (zpow_pos hα_pos _)) (by linarith only [hα_gt2])
    linarith only [h1, h2]
  have hnum_lt :
      (φ ^ 2 - α) + (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1) < (1 + (k : ℝ)) / φ ^ (k - 2) := by
    have h1 : φ ^ 2 - α < 1 / φ ^ (k - 2) := by
      have hgt := goldenRatio_sq_mul_one_sub_lt_kPellRoot hk
      have hrew : φ ^ 2 - φ ^ 2 * (1 - φ ^ (-(k : ℤ))) = 1 / φ ^ (k - 2) := by
        rw [mul_sub, mul_one, sub_sub_cancel, ← zpow_natCast φ 2, ← zpow_add₀ hφ_pos.ne',
          show ((2 : ℕ) : ℤ) + -(k : ℤ) = -((k - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
          one_div]
      linarith only [hgt, hrew]
    have h2 : α ^ (1 - (k : ℤ)) ≤ 1 / φ ^ (k - 2) := by
      have hpow_le : φ ^ (k - 2) ≤ α ^ (k - 1) :=
        (pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega : k - 2 ≤ k - 1)).trans
          (pow_le_pow_left₀ hφ_pos.le hφ_lt_α.le (k - 1))
      rw [show 1 - (k : ℤ) = -((k - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (pow_pos hφ_pos (k - 2)) hpow_le
    have h3 : (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1) ≤ (k : ℝ) / φ ^ (k - 2) :=
      (div_le_self (mul_nonneg (by positivity) (zpow_nonneg hα_pos.le _))
        (by linarith only [hα_gt2])).trans
        ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    linarith only [h1, h3, show 1 / φ ^ (k - 2) + (k : ℝ) / φ ^ (k - 2) =
      (1 + (k : ℝ)) / φ ^ (k - 2) by ring]
  rw [hdiff, abs_of_pos (div_pos hnum_pos (by linarith only [hAB_gt6]))]
  calc ((φ ^ 2 - α) + (k : ℝ) * α ^ (1 - (k : ℤ)) / (α - 1)) / (A * B)
      < ((1 + (k : ℝ)) / φ ^ (k - 2)) / (A * B) := div_lt_div_of_pos_right hnum_lt (by linarith)
    _ ≤ ((1 + (k : ℝ)) / φ ^ (k - 2)) / 6 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hAB_gt6.le
    _ < (k : ℝ) / φ ^ (k - 2) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      rw [div_div, div_lt_div_iff₀ (by positivity) (pow_pos hφ_pos _)]
      nlinarith only [hk2, pow_pos hφ_pos (k - 2)]

/-- Nonvanishing of $\Gamma_2 = \bigl(\prod_{i=0}^{s-1} p_i^{\beta_i}\bigr) \frac{10}{5 - \sqrt{5}}
\varphi^{-2n} - 1$ for all $s, n \in \mathbb{N}$ and $p, \beta : \mathrm{Fin}\,s \to \mathbb{N}$. -/
theorem kPell_gamma2_ne_zero {s : ℕ} (n : ℕ) (p β : Fin s → ℕ) :
    (∏ i : Fin s, (p i : ℝ) ^ β i) * ((10 : ℝ) / (5 - Real.sqrt 5)) *
      Real.goldenRatio ^ (-(2 * (n : ℤ))) - 1 ≠ 0 := by
  intro h0
  have heq : (∏ i : Fin s, (p i : ℝ) ^ β i) * ((10 : ℝ) / (5 - Real.sqrt 5)) *
      Real.goldenRatio ^ (-(2 * (n : ℤ))) = 1 := sub_eq_zero.mp h0
  have hsqrt5 : Real.sqrt 5 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h5_ne : (5 : ℝ) - Real.sqrt 5 ≠ 0 := sub_ne_zero.mpr hsqrt5.ne'
  have hzpow : Real.goldenRatio ^ (-(2 * (n : ℤ))) * Real.goldenRatio ^ (2 * n) = 1 := by
    rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ Real.goldenRatio_ne_zero)]
  have hrat : ((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n) =
      (((∏ i : Fin s, p i ^ β i : ℕ) : ℚ) : ℝ) := by
    push_cast
    calc ((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n)
        = ((∏ i : Fin s, (p i : ℝ) ^ β i) * ((10 : ℝ) / (5 - Real.sqrt 5)) *
            Real.goldenRatio ^ (-(2 * (n : ℤ)))) *
            (((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n)) := by rw [heq, one_mul]
      _ = (∏ i : Fin s, (p i : ℝ) ^ β i) *
            (Real.goldenRatio ^ (-(2 * (n : ℤ))) * Real.goldenRatio ^ (2 * n)) *
            (((10 : ℝ) / (5 - Real.sqrt 5)) * ((5 - Real.sqrt 5) / 10)) := by ring
      _ = ∏ i : Fin s, (p i : ℝ) ^ β i := by
        rw [hzpow, div_mul_div_cancel₀ h5_ne, div_self (by norm_num), mul_one, mul_one]
  exact (irrational_five_sub_sqrt_five_div_ten_mul_goldenRatio_pow n).ne_rat
    (∏ i : Fin s, p i ^ β i : ℕ) hrat

private lemma four_mul_k_mul_goldenRatio_sq_lt_seventeen_rpow {k : ℕ} (hk : 6 ≤ k) :
    4 * (k : ℝ) * Real.goldenRatio ^ 2 < 17 * Real.goldenRatio ^ ((k : ℝ) / 2) := by
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hsqrt5_gt : (2.236 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ_gt : (1.618 : ℝ) < φ := by dsimp [φ]; rw [Real.goldenRatio]; linarith only [hsqrt5_gt]
  have hbase6 : 4 * (6 : ℝ) * φ ^ 2 < 17 * φ ^ ((6 : ℝ) / 2) := by
    have h3 : φ ^ ((6 : ℝ) / 2) = φ ^ 2 * φ := by
      rw [show (6 : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast, pow_succ]
    rw [h3]
    nlinarith only [hφ_gt, pow_pos hφ_pos 2]
  have hbase7 : 4 * (7 : ℝ) * φ ^ 2 < 17 * φ ^ ((7 : ℝ) / 2) := by
    have hsq : (4 * (7 : ℝ) * φ ^ 2) ^ 2 < (17 * φ ^ ((7 : ℝ) / 2)) ^ 2 := by
      have hr : (φ ^ ((7 : ℝ) / 2)) ^ 2 = φ ^ 7 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hφ_pos.le,
          show (7 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hφ3 : 2.8 < φ ^ 3 :=
        lt_trans (by norm_num) (pow_lt_pow_left₀ hφ_gt (by norm_num) (by decide))
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, hr, show 2 * 2 = 4 by rfl,
        show φ ^ 7 = φ ^ 4 * φ ^ 3 by ring]
      nlinarith only [hφ3, pow_pos hφ_pos 4]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 6 := ⟨k - 6, by omega⟩
  clear hk
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m'
    · simpa using hbase6
    · simpa using hbase7
    · have ihm := ih m' (by omega)
      have hm_ge : (6 : ℝ) ≤ ((m' + 6 : ℕ) : ℝ) := by exact_mod_cast (by omega : 6 ≤ m' + 6)
      have hstep : ((m' + 2 + 6 : ℕ) : ℝ) ≤ (4 / 3 : ℝ) * ((m' + 6 : ℕ) : ℝ) := by
        push_cast; linarith only [hm_ge]
      have hrpow_add : φ ^ (((m' + 2 + 6 : ℕ) : ℝ) / 2) = φ ^ ((m' + 6 : ℕ) / 2 : ℝ) * φ := by
        rw [show ((m' + 2 + 6 : ℕ) : ℝ) / 2 = ((m' + 6 : ℕ) : ℝ) / 2 + 1 by push_cast; ring,
          Real.rpow_add hφ_pos, Real.rpow_one]
      rw [hrpow_add]
      calc 4 * ((m' + 2 + 6 : ℕ) : ℝ) * φ ^ 2
          ≤ (4 / 3 : ℝ) * (4 * ((m' + 6 : ℕ) : ℝ) * φ ^ 2) := by
            nlinarith only [hstep, pow_pos hφ_pos 2]
        _ < (4 / 3 : ℝ) * (17 * φ ^ ((m' + 6 : ℕ) / 2 : ℝ)) := by gcongr
        _ < φ * (17 * φ ^ ((m' + 6 : ℕ) / 2 : ℝ)) := by gcongr; linarith only [hφ_gt]
        _ = 17 * (φ ^ ((m' + 6 : ℕ) / 2 : ℝ) * φ) := by ring

private lemma abs_kPell_gamma2_decomp {k n s : ℕ} (hk : 2 ≤ k) {p β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) = ∏ i : Fin s, (p i : ℤ) ^ β i) :
    let c : ℝ := (5 - Real.sqrt 5) / 10
    let δ : ℝ := Int.kPellRoot k ^ n - Real.goldenRatio ^ (2 * n)
    let η : ℝ := Int.kPellBinetCoeff k (Int.kPellRoot k) - c
    |(∏ i : Fin s, (p i : ℝ) ^ β i) * ((10 : ℝ) / (5 - Real.sqrt 5)) *
        Real.goldenRatio ^ (-(2 * (n : ℤ))) - 1| ≤
      1 / (2 * c * Real.goldenRatio ^ (2 * n)) + |δ| / Real.goldenRatio ^ (2 * n) +
        |η| / c + |η| * |δ| / (c * Real.goldenRatio ^ (2 * n)) := by
  intro c δ η
  set α := Int.kPellRoot k
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hc_pos : 0 < c := by
    have hsqrt5 : Real.sqrt 5 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [c]; linarith only [hsqrt5]
  have hP_cast : (∏ i : Fin s, (p i : ℝ) ^ β i) = (kPellStdSeq k n : ℝ) := by
    exact_mod_cast hprod.symm
  have h10_eq : (10 : ℝ) / (5 - Real.sqrt 5) = c⁻¹ := by dsimp [c]; rw [inv_div]
  have hzpow : φ ^ (-(2 * (n : ℤ))) = (φ ^ (2 * n))⁻¹ := by
    rw [zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hdecomp :
      (kPellStdSeq k n : ℝ) * c⁻¹ * (φ ^ (2 * n))⁻¹ - 1 =
        ((kPellStdSeq k n : ℝ) - Int.kPellBinetCoeff k α * α ^ (n : ℤ)) / (c * φ ^ (2 * n)) +
          δ / φ ^ (2 * n) + η / c + η * δ / (c * φ ^ (2 * n)) := by
    have heq : (kPellStdSeq k n : ℝ) - c * φ ^ (2 * n) =
        ((kPellStdSeq k n : ℝ) - Int.kPellBinetCoeff k α * α ^ (n : ℤ)) +
          c * δ + φ ^ (2 * n) * η + η * δ := by dsimp [δ, η]; rw [zpow_natCast]; ring
    calc (kPellStdSeq k n : ℝ) * c⁻¹ * (φ ^ (2 * n))⁻¹ - 1
        = ((kPellStdSeq k n : ℝ) - c * φ ^ (2 * n)) / (c * φ ^ (2 * n)) := by
          field_simp [hc_pos.ne', (pow_ne_zero (2 * n) hφ_pos.ne')]
      _ = _ := by rw [heq]; field_simp [hc_pos.ne', (pow_ne_zero (2 * n) hφ_pos.ne')]
  rw [hP_cast, h10_eq, hzpow, hdecomp]
  have herr := (isKPellSequence_kPellStdSeq k).abs_sub_kPellBinetCoeff_mul_zpow_lt_half hk (n : ℤ)
  have htri :
      |((kPellStdSeq k n : ℝ) - Int.kPellBinetCoeff k α * α ^ (n : ℤ)) / (c * φ ^ (2 * n)) +
          δ / φ ^ (2 * n) + η / c + η * δ / (c * φ ^ (2 * n))| ≤
        |((kPellStdSeq k n : ℝ) - Int.kPellBinetCoeff k α * α ^ (n : ℤ)) /
            (c * φ ^ (2 * n))| +
          |δ / φ ^ (2 * n)| + |η / c| + |η * δ / (c * φ ^ (2 * n))| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have ht1 : |((kPellStdSeq k n : ℝ) - Int.kPellBinetCoeff k α * α ^ (n : ℤ)) /
      (c * φ ^ (2 * n))| ≤ 1 / (2 * c * φ ^ (2 * n)) := by
    rw [abs_div, abs_of_pos (mul_pos hc_pos (pow_pos hφ_pos _))]
    calc _ ≤ (1 / 2) / (c * φ ^ (2 * n)) := by gcongr
      _ = 1 / (2 * c * φ ^ (2 * n)) := by rw [div_div, mul_assoc]
  have ht2 : |δ / φ ^ (2 * n)| = |δ| / φ ^ (2 * n) := by
    rw [abs_div, abs_of_pos (pow_pos hφ_pos _)]
  have ht3 : |η / c| = |η| / c := by rw [abs_div, abs_of_pos hc_pos]
  have ht4 : |η * δ / (c * φ ^ (2 * n))| = |η| * |δ| / (c * φ ^ (2 * n)) := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hc_pos (pow_pos hφ_pos _))]
  linarith only [htri, ht1, ht2, ht3, ht4]

private lemma inv_c_lt_four : ((5 - Real.sqrt 5) / 10)⁻¹ < 4 := by
  rw [inv_div, ten_div_five_sub_sqrt_five_eq]
  linarith only [Real.goldenRatio_lt_two]

private lemma gamma2_t1_lt (n : ℕ) :
    1 / (2 * ((5 - Real.sqrt 5) / 10) * Real.goldenRatio ^ (2 * n)) <
      2 / Real.goldenRatio ^ (2 * n) := by
  have hsqrt5 : Real.sqrt 5 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [div_lt_div_iff₀ (mul_pos (by linarith only [hsqrt5]) (pow_pos Real.goldenRatio_pos _))
    (pow_pos Real.goldenRatio_pos _)]
  nlinarith only [hsqrt5, pow_pos Real.goldenRatio_pos (2 * n)]

/-- In Subsection 3.3 ($n < \varphi^{k/2}$), Eq. (3.14):
$|\Gamma_2| < 44 / \varphi^{\min(2n, k/2)}$. -/
theorem abs_kPell_gamma2_lt {k n s : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hn_lt : (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2))
    {p β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) = ∏ i : Fin s, (p i : ℤ) ^ β i) :
    |(∏ i : Fin s, (p i : ℝ) ^ β i) * ((10 : ℝ) / (5 - Real.sqrt 5)) *
        Real.goldenRatio ^ (-(2 * (n : ℤ))) - 1| <
      44 / Real.goldenRatio ^ (min (2 * (n : ℝ)) ((k : ℝ) / 2)) := by
  set φ := Real.goldenRatio
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hk6 : 6 ≤ k := by
    by_contra! hk5
    have hsqrt5_lt : Real.sqrt 5 < 2.24 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hφ_lt : φ < 1.62 := by dsimp [φ]; rw [Real.goldenRatio]; linarith only [hsqrt5_lt]
    have hsq : (φ ^ ((k : ℝ) / 2)) ^ 2 < 4 ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hφ_pos.le,
        show (k : ℝ) / 2 * ((2 : ℕ) : ℝ) = (k : ℝ) by ring, Real.rpow_natCast]
      exact (pow_le_pow_right₀ hφ_gt1.le (by omega : k ≤ 5)).trans_lt
        ((pow_lt_pow_left₀ hφ_lt hφ_pos.le (by decide)).trans (by norm_num))
    have hlt4 : φ ^ ((k : ℝ) / 2) < 4 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    exact (hn_lt.trans hlt4).not_ge (by exact_mod_cast hn)
  have hdecomp := abs_kPell_gamma2_decomp hk hprod
  set c : ℝ := (5 - Real.sqrt 5) / 10
  set δ : ℝ := Int.kPellRoot k ^ n - φ ^ (2 * n)
  set η : ℝ := Int.kPellBinetCoeff k (Int.kPellRoot k) - c
  have hc_pos : 0 < c := by
    have hsqrt5 : Real.sqrt 5 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [c]; linarith only [hsqrt5]
  have hc_inv : c⁻¹ < 4 := inv_c_lt_four
  have hδ_lt := abs_kPellRoot_pow_sub_goldenRatio_pow_lt hk hn_lt
  have hη_lt := abs_kPellBinetCoeff_sub_golden_lt hk
  have ht1 : 1 / (2 * c * φ ^ (2 * n)) < 2 / φ ^ (2 * n) := gamma2_t1_lt n
  have hφ_sq_lt : φ ^ 2 < 3 := by
    rw [Real.goldenRatio_sq_eq]
    have hsqrt5 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [hsqrt5]
  have ht2 : |δ| / φ ^ (2 * n) < 3 / φ ^ ((k : ℝ) / 2) := by
    have h1 := div_lt_div_of_pos_right hδ_lt (pow_pos hφ_pos (2 * n))
    have h2 : (φ ^ (2 * n) / φ ^ ((k : ℝ) / 2 - 2)) / φ ^ (2 * n) =
        φ ^ 2 / φ ^ ((k : ℝ) / 2) := by
      rw [show (k : ℝ) / 2 - 2 = (k : ℝ) / 2 - ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_sub hφ_pos, Real.rpow_natCast]
      field_simp [(pow_ne_zero _ hφ_pos.ne'), (Real.rpow_pos_of_pos hφ_pos _).ne']
    exact (h1.trans_eq h2).trans (div_lt_div_of_pos_right hφ_sq_lt (Real.rpow_pos_of_pos hφ_pos _))
  have ht3 : |η| / c < 17 / φ ^ ((k : ℝ) / 2) := by
    have h1 : |η| / c < 4 * (k : ℝ) * φ ^ 2 / φ ^ k := by
      calc |η| / c = |η| * c⁻¹ := div_eq_mul_inv _ _
        _ < ((k : ℝ) / φ ^ (k - 2)) * 4 :=
          mul_lt_mul'' hη_lt hc_inv (abs_nonneg _) (inv_pos.mpr hc_pos).le
        _ = 4 * (k : ℝ) * φ ^ 2 / φ ^ k := by
          rw [show φ ^ k = φ ^ (k - 2) * φ ^ 2 by rw [← pow_add, show k - 2 + 2 = k by omega]]
          field_simp [hφ_pos.ne']
    have h2 : 4 * (k : ℝ) * φ ^ 2 / φ ^ k < (17 * φ ^ ((k : ℝ) / 2)) / φ ^ k :=
      div_lt_div_of_pos_right (four_mul_k_mul_goldenRatio_sq_lt_seventeen_rpow hk6)
        (pow_pos hφ_pos _)
    have h3 : (17 * φ ^ ((k : ℝ) / 2)) / φ ^ k = 17 / φ ^ ((k : ℝ) / 2) := by
      have hsq : φ ^ k = φ ^ ((k : ℝ) / 2) * φ ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_natCast φ k, ← Real.rpow_add hφ_pos]; congr 1; ring
      rw [hsq, mul_div_mul_right _ _ (Real.rpow_pos_of_pos hφ_pos _).ne']
    exact h1.trans (h2.trans_eq h3)
  have ht4 : |η| * |δ| / (c * φ ^ (2 * n)) < 22 / φ ^ ((k : ℝ) / 2) := by
    have hφ_cube : (3 : ℝ) < φ ^ ((k : ℝ) / 2) := by
      have hsqrt5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hφ_gt : (3 / 2 : ℝ) < φ := by dsimp [φ]; rw [Real.goldenRatio]; linarith only [hsqrt5_gt]
      have hpow3 : (3 : ℝ) < φ ^ (3 : ℕ) :=
        (by norm_num : (3 : ℝ) < (3 / 2 : ℝ) ^ 3).trans
          (pow_lt_pow_left₀ hφ_gt (by norm_num) (by decide))
      rw [← Real.rpow_natCast φ 3, Nat.cast_ofNat] at hpow3
      have hk6_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      exact hpow3.trans_le (Real.rpow_le_rpow_of_exponent_le hφ_gt1.le (by linarith only [hk6_r]))
    have hprod_lt : |η| * |δ| / (c * φ ^ (2 * n)) <
        (51 / φ ^ ((k : ℝ) / 2)) / φ ^ ((k : ℝ) / 2) := by
      calc |η| * |δ| / (c * φ ^ (2 * n))
          = (|η| / c) * (|δ| / φ ^ (2 * n)) := by rw [mul_div_mul_comm]
        _ < (17 / φ ^ ((k : ℝ) / 2)) * (3 / φ ^ ((k : ℝ) / 2)) :=
          mul_lt_mul'' ht3 ht2 (by positivity) (by positivity)
        _ = (51 / φ ^ ((k : ℝ) / 2)) / φ ^ ((k : ℝ) / 2) := by ring
    have h51 : 51 / φ ^ ((k : ℝ) / 2) < 22 := by
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hφ_pos _)]
      linarith only [hφ_cube]
    exact hprod_lt.trans (div_lt_div_of_pos_right h51 (Real.rpow_pos_of_pos hφ_pos _))
  set M := min (2 * (n : ℝ)) ((k : ℝ) / 2)
  have hM_2n : φ ^ M ≤ φ ^ (2 * n) := by
    rw [← Real.rpow_natCast φ (2 * n)]; push_cast
    exact Real.rpow_le_rpow_of_exponent_le hφ_gt1.le (min_le_left _ _)
  have hM_k : φ ^ M ≤ φ ^ ((k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hφ_gt1.le (min_le_right _ _)
  have hM_pos : 0 < φ ^ M := Real.rpow_pos_of_pos hφ_pos _
  have hm1 : 2 / φ ^ (2 * n) ≤ 2 / φ ^ M := div_le_div_of_nonneg_left (by norm_num) hM_pos hM_2n
  have hmk : 42 / φ ^ ((k : ℝ) / 2) ≤ 42 / φ ^ M :=
    div_le_div_of_nonneg_left (by norm_num) hM_pos hM_k
  linarith only [hdecomp, ht1, ht2, ht3, ht4, hm1, hmk,
    show 3 / φ ^ ((k : ℝ) / 2) + 17 / φ ^ ((k : ℝ) / 2) + 22 / φ ^ ((k : ℝ) / 2) =
      42 / φ ^ ((k : ℝ) / 2) by ring,
    show 2 / φ ^ M + 42 / φ ^ M = 44 / φ ^ M by ring]

/-- Sharp $\Gamma_2$ bound for large $k$ ($k \ge 100$, $n \ge 4$, $n < \varphi^{k-2} / 4$):
$|\Gamma_2| < \frac{2n + 5k}{\varphi^{k-2}} + \frac{2}{\varphi^{2n}}$. -/
theorem abs_kPell_gamma2_lt_sharp {k n s : ℕ} (hk : 100 ≤ k) (hn : 4 ≤ n)
    (hn_lt : (n : ℝ) < Real.goldenRatio ^ (k - 2) / 4)
    {p β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) = ∏ i : Fin s, (p i : ℤ) ^ β i) :
    |(∏ i : Fin s, (p i : ℝ) ^ β i) * ((10 : ℝ) / (5 - Real.sqrt 5)) *
        Real.goldenRatio ^ (-(2 * (n : ℤ))) - 1| <
      (2 * (n : ℝ) + 5 * (k : ℝ)) / Real.goldenRatio ^ (k - 2) +
        2 / Real.goldenRatio ^ (2 * n) := by
  set φ := Real.goldenRatio
  have hk2 : 2 ≤ k := by omega
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
  have hdecomp := abs_kPell_gamma2_decomp hk2 hprod
  set c : ℝ := (5 - Real.sqrt 5) / 10
  set δ : ℝ := Int.kPellRoot k ^ n - φ ^ (2 * n)
  set η : ℝ := Int.kPellBinetCoeff k (Int.kPellRoot k) - c
  have hc_pos : 0 < c := by
    have hsqrt5 : Real.sqrt 5 < 5 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp [c]; linarith only [hsqrt5]
  have hc_inv : c⁻¹ < 4 := inv_c_lt_four
  have ht1 : 1 / (2 * c * φ ^ (2 * n)) < 2 / φ ^ (2 * n) := gamma2_t1_lt n
  have hδ_div_le : |δ| / φ ^ (2 * n) ≤ (n : ℝ) / φ ^ k := by
    rw [div_le_div_iff₀ (pow_pos hφ_pos _) (pow_pos hφ_pos _)]
    calc |δ| * φ ^ k ≤ (φ ^ (2 * n) * (n : ℝ) / φ ^ k) * φ ^ k := by
          gcongr; exact abs_kPellRoot_pow_sub_goldenRatio_pow_le hk2 n
      _ = (n : ℝ) * φ ^ (2 * n) := by rw [div_mul_cancel₀ _ (pow_ne_zero k hφ_pos.ne')]; ring
  have ht2 : |δ| / φ ^ (2 * n) ≤ (n : ℝ) / φ ^ (k - 2) :=
    hδ_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg n) (pow_pos hφ_pos _)
      (pow_le_pow_right₀ hφ_gt1.le (by omega)))
  have ht3 : |η| / c < 4 * (k : ℝ) / φ ^ (k - 2) := by
    calc |η| / c = |η| * c⁻¹ := div_eq_mul_inv _ _
      _ < ((k : ℝ) / φ ^ (k - 2)) * 4 := mul_lt_mul'' (abs_kPellBinetCoeff_sub_golden_lt hk2)
          hc_inv (abs_nonneg _) (inv_pos.mpr hc_pos).le
      _ = 4 * (k : ℝ) / φ ^ (k - 2) := by ring
  have hδ_small : |δ| / φ ^ (2 * n) < 1 / 4 :=
    ht2.trans_lt ((div_lt_iff₀ (pow_pos hφ_pos _)).mpr (by linarith only [hn_lt]))
  have ht4 : |η| * |δ| / (c * φ ^ (2 * n)) < (k : ℝ) / φ ^ (k - 2) := by
    rw [show |η| * |δ| / (c * φ ^ (2 * n)) = (|η| / c) * (|δ| / φ ^ (2 * n)) by
      rw [mul_div_mul_comm]]
    rcases eq_or_lt_of_le (abs_nonneg δ) with h0 | _
    · rw [← h0, zero_div, mul_zero]; positivity
    · exact (mul_lt_mul'' ht3 hδ_small (by positivity) (by positivity)).trans_eq (by ring)
  have hlt_n : ((n : ℝ) + 5 * (k : ℝ)) / φ ^ (k - 2) <
      (2 * (n : ℝ) + 5 * (k : ℝ)) / φ ^ (k - 2) := by
    gcongr; linarith only [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  linarith only [hdecomp, ht1, ht2, ht3, ht4, hlt_n,
    show (n : ℝ) / φ ^ (k - 2) + 4 * (k : ℝ) / φ ^ (k - 2) + (k : ℝ) / φ ^ (k - 2) =
      ((n : ℝ) + 5 * (k : ℝ)) / φ ^ (k - 2) by ring]

/-- In Subsection 3.3 ($n < \varphi^{k/2}$), Eq. (\ref{min}):
$\min(2n, k/2) < 2.3 \cdot 10^{11} s^{4.5} \log n \cdot (120 \log s)^s$. -/
theorem min_two_n_k_div_two_lt {k n s : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s)
    (hn_lt : (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2)) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    min (2 * (n : ℝ)) ((k : ℝ) / 2) <
      2.3 * 10 ^ 11 * (s : ℝ) ^ (4.5 : ℝ) * Real.log (n : ℝ) *
        (120 * Real.log (s : ℝ)) ^ s := by
  let p : Fin s → ℕ := fun i ↦ Nat.nth Nat.Prime i.1
  let P : ℕ := Nat.nth Nat.Prime (s - 1)
  have hp_pos : ∀ i : Fin s, 1 ≤ p i :=
    fun i ↦ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).pos
  have hp_le : ∀ i : Fin s, p i ≤ P := fun i ↦
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by have := i.2; omega)
  have hp2 : ∀ i : Fin s, 2 ≤ p i :=
    fun i ↦ (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i.1).two_le
  have hP : 2 ≤ P := (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (s - 1)).two_le
  have hβ : ∀ i : Fin s, (β i : ℝ) ≤ 2 * (n : ℝ) :=
    fun i ↦ (prime_exponent_lt hk hn hp2 hprod.symm i).le.trans (by linarith)
  have hmat := log_abs_goldenField_matveev_gt hs hn hP hp_pos hp_le hβ
  have hΓ₂_ne := kPell_gamma2_ne_zero n p β
  have hlog_upper :
      Real.log |(∏ i : Fin s, (p i : ℝ) ^ β i) * Real.goldenRatio ^ (-(2 * (n : ℤ))) *
          ((10 : ℝ) / (5 - Real.sqrt 5)) - 1| <
        Real.log 44 - min (2 * (n : ℝ)) ((k : ℝ) / 2) * Real.log Real.goldenRatio := by
    have hrew :
        |(∏ i : Fin s, (p i : ℝ) ^ β i) * Real.goldenRatio ^ (-(2 * (n : ℤ))) *
            ((10 : ℝ) / (5 - Real.sqrt 5)) - 1| =
          |(∏ i : Fin s, (p i : ℝ) ^ β i) * ((10 : ℝ) / (5 - Real.sqrt 5)) *
            Real.goldenRatio ^ (-(2 * (n : ℤ))) - 1| := by congr 1; ring
    rw [hrew]
    have h1 := Real.log_lt_log (abs_pos.mpr hΓ₂_ne) (abs_kPell_gamma2_lt hk hn hn_lt hprod)
    rw [Real.log_div (by norm_num) (Real.rpow_pos_of_pos Real.goldenRatio_pos _).ne',
      Real.log_rpow Real.goldenRatio_pos] at h1
    exact h1
  have hlogP_lt : Real.log (P : ℝ) < 2 * Real.log (s : ℝ) := by
    have h := Real.log_lt_log (by exact_mod_cast (by omega : 0 < P))
      (cast_nth_prime_sub_one_lt_sq hs)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have h60_pow : (60 : ℝ) ^ s * (Real.log (P : ℝ)) ^ s < (120 * Real.log (s : ℝ)) ^ s := by
    rw [← mul_pow, show (120 : ℝ) * Real.log (s : ℝ) = 60 * (2 * Real.log (s : ℝ)) by ring]
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hlogP_lt (by norm_num))
      (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ P))))
      (by omega)
  set N : ℝ := 1.1 * 10 ^ 11 * (s : ℝ) ^ (4.5 : ℝ) * Real.log (n : ℝ) *
    (120 * Real.log (s : ℝ)) ^ s
  have hlog2_gt := Real.log_two_gt_d9
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := two_mul_log_two_le_log hn
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge, hlog2_gt]
  have hN_gt : (10 ^ 14 : ℝ) ≤ N := by
    have h1 : (16 : ℝ) ≤ (s : ℝ) ^ (4.5 : ℝ) := sixteen_le_rpow_four_half hs
    have h2 : (1.38 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge, hlog2_gt]
    have h3 : (80 : ℝ) ^ 2 ≤ (120 * Real.log (s : ℝ)) ^ s :=
      (pow_le_pow_right₀ (by norm_num) hs).trans
        (pow_le_pow_left₀ (by norm_num) (by linarith only [hlogs_ge, hlog2_gt]) s)
    calc (10 ^ 14 : ℝ) ≤ 1.1 * 10 ^ 11 * 16 * 1.38 * 80 ^ 2 := by norm_num
      _ ≤ N := by dsimp [N]; gcongr
  have hN_lt : 1.1 * 10 ^ 11 * 60 ^ s * (s : ℝ) ^ (4.5 : ℝ) *
      (Real.log (P : ℝ)) ^ s * Real.log (n : ℝ) < N := by
    calc _ = 1.1 * 10 ^ 11 * (s : ℝ) ^ (4.5 : ℝ) * Real.log (n : ℝ) *
          (60 ^ s * (Real.log (P : ℝ)) ^ s) := by ring
      _ < N := mul_lt_mul_of_pos_left h60_pow (by positivity)
  have hlog44 : Real.log (44 : ℝ) < 5 := by
    have h := log_lt_mul_log_two 44 6 6 1 (by norm_num) one_pos (by norm_num) (by norm_num)
    linarith only [h, Real.log_two_lt_d9]
  have h1 : min (2 * (n : ℝ)) ((k : ℝ) / 2) * (481 / 1000 : ℝ) ≤
      min (2 * (n : ℝ)) ((k : ℝ) / 2) * Real.log Real.goldenRatio :=
    mul_le_mul_of_nonneg_left log_goldenRatio_gt.le (by positivity)
  have h2 : N + 5 < (2.3 / 1.1) * (481 / 1000 : ℝ) * N := by nlinarith only [hN_gt]
  have hlt_rhs : min (2 * (n : ℝ)) ((k : ℝ) / 2) * (481 / 1000 : ℝ) <
      ((2.3 / 1.1) * N) * (481 / 1000 : ℝ) := by
    linarith only [h1, hmat, hlog_upper, hN_lt, hlog44, h2]
  exact (_root_.lt_of_mul_lt_mul_right hlt_rhs (by norm_num : (0 : ℝ) ≤ 481 / 1000)).trans_eq
    (by dsimp [N]; ring)

/-- Case I of Subsection 3.3 ($\min(2n, k/2) = k/2$):
$k < 1.3 \cdot 10^{15} s^{6.5} (120 \log s)^s \log s$. -/
theorem k_lt_of_min_eq_k_div_two {k n s : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s)
    (hsk : s < k) (hn_lt : (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2))
    (hmin : min (2 * (n : ℝ)) ((k : ℝ) / 2) = (k : ℝ) / 2) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    (k : ℝ) < 1.3 * 10 ^ 15 * (s : ℝ) ^ (6.5 : ℝ) *
      (120 * Real.log (s : ℝ)) ^ s * Real.log (s : ℝ) := by
  have hmin_lt := min_two_n_k_div_two_lt hk hn hs hn_lt hprod
  rw [hmin] at hmin_lt
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by linarith)
  have hk_div : (k : ℝ) / Real.log (k : ℝ) <
      1.702 * 10 ^ 13 * (s : ℝ) ^ (5.5 : ℝ) * (120 * Real.log (s : ℝ)) ^ s := by
    rw [div_lt_iff₀ hlogk_pos]
    have hrpow_s : (s : ℝ) ^ (4.5 : ℝ) * (s : ℝ) = (s : ℝ) ^ (5.5 : ℝ) := by
      rw [show (5.5 : ℝ) = 4.5 + (1 : ℕ) by norm_num, Real.rpow_add_natCast (by positivity),
        pow_one]
    calc (k : ℝ)
        < 2 * (2.3 * 10 ^ 11 * (s : ℝ) ^ (4.5 : ℝ) * Real.log (n : ℝ) *
            (120 * Real.log (s : ℝ)) ^ s) := by linarith only [hmin_lt]
      _ < 2 * (2.3 * 10 ^ 11 * (s : ℝ) ^ (4.5 : ℝ) * (37 * (s : ℝ) * Real.log (k : ℝ)) *
            (120 * Real.log (s : ℝ)) ^ s) := by
          have := log_lt_mul_log_of_lt hk hn hs hsk hprod
          gcongr
      _ = 1.702 * 10 ^ 13 * ((s : ℝ) ^ (4.5 : ℝ) * (s : ℝ)) *
            (120 * Real.log (s : ℝ)) ^ s * Real.log (k : ℝ) := by ring
      _ = _ := by rw [hrpow_s]
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have hlog_c : Real.log (1.702 * 10 ^ 13 : ℝ) < 30.5 := by
    have h := log_lt_mul_log_two (1.702 * 10 ^ 13 : ℝ) 44 88 2
      (by positivity) (by decide) (by norm_num) (by norm_num)
    linarith only [h, Real.log_two_lt_d9]
  have hlogT : Real.log (1.702 * 10 ^ 13 : ℝ) + (5.5 : ℝ) * Real.log (s : ℝ) +
      (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) < 32.76 * (s : ℝ) * Real.log (s : ℝ) := by
    nlinarith only [hlog_c, log_120_mul_log_lt hs, hs_real, hlogs_ge, Real.log_two_gt_d9]
  have hstep := lt_two_mul_rpow_120_step (by linarith only [hk_real]) hs
    (by norm_num) (by norm_num) hk_div hlogT
  rw [show (5.5 : ℝ) + 1 = 6.5 by norm_num] at hstep
  have htail := mul_lt_mul_of_pos_right
    (by norm_num : 2 * (1.702 * 10 ^ 13 : ℝ) * 32.76 < 1.3 * 10 ^ 15)
    (by positivity : 0 < (s : ℝ) ^ (6.5 : ℝ) * (120 * Real.log (s : ℝ)) ^ s * Real.log (s : ℝ))
  linarith only [hstep, htail]

/-- Case I of Subsection 3.3 ($\min(2n, k/2) = k/2$), Eq. (\ref{ps2}):
$p_{s-1} > \frac{1}{35} \log \log n$. -/
theorem nth_prime_gt_log_log_div_35_of_case_I {k n s : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) (hsk : s < k)
    (hn_lt : (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2))
    (hmin : min (2 * (n : ℝ)) ((k : ℝ) / 2) = (k : ℝ) / 2) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    (1 / 35 : ℝ) * Real.log (Real.log (n : ℝ)) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  have hk_lt := k_lt_of_min_eq_k_div_two hk hn hs hsk hn_lt hmin hprod
  have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := two_mul_log_two_le_log hn
  have hlogn_lt_k : Real.log (n : ℝ) < (k : ℝ) := by
    have h := Real.log_lt_log (by positivity) hn_lt
    rw [Real.log_rpow Real.goldenRatio_pos] at h
    have hlogφ_lt : Real.log Real.goldenRatio < 2 := by
      have := Real.log_lt_log Real.goldenRatio_pos Real.goldenRatio_lt_two
      linarith only [this, hlog2_lt]
    nlinarith only [h, hlogφ_lt, Real.log_pos Real.one_lt_goldenRatio, hk_real]
  have hll_lt_logk : Real.log (Real.log (n : ℝ)) < Real.log (k : ℝ) :=
    Real.log_lt_log (by linarith only [hlogn_ge, hlog2_gt]) hlogn_lt_k
  have hlogs_pos : 0 < Real.log (s : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  have hlogk_exp : Real.log (k : ℝ) <
      Real.log (1.3 * 10 ^ 15 : ℝ) + 6.5 * Real.log (s : ℝ) +
        (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) + Real.log (Real.log (s : ℝ)) := by
    have h := Real.log_lt_log (by linarith) hk_lt
    rw [Real.log_mul (by positivity) hlogs_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_pow] at h
    linarith only [h]
  have hlog_c : Real.log (1.3 * 10 ^ 15 : ℝ) < (201 / 4 : ℝ) * Real.log 2 :=
    log_lt_mul_log_two (1.3 * 10 ^ 15 : ℝ) (201 / 4 : ℝ) 201 4
      (by positivity) (by decide) (by norm_num) (by norm_num)
  have hlogk_lt_35 : Real.log (k : ℝ) < 35 * (s : ℝ) * Real.log (s : ℝ) := by
    rcases eq_or_lt_of_le hs with rfl | hs3
    · have hexp_bound := Real.exp_bound (x := (9 / 25 : ℝ)) (by norm_num) (n := 4) (by decide)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hexp_bound
      norm_num [Nat.factorial] at hexp_bound
      have hexp_ub : Real.exp (9 / 25 : ℝ) < 1.434 := by linarith only [(abs_le.mp hexp_bound).2]
      have hexp_neg_lb : Real.log 2 < Real.exp (-(9 / 25 : ℝ)) := by
        rw [Real.exp_neg]
        linarith only [inv_strictAnti₀ (Real.exp_pos (9 / 25 : ℝ)) hexp_ub, hlog2_lt]
      have hlog_log2 := (Real.log_lt_iff_lt_exp (Real.log_pos one_lt_two)).mpr hexp_neg_lb
      rw [Real.log_mul (by norm_num) hlogs_pos.ne'] at hlogk_exp
      push_cast at hlogk_exp ⊢
      linarith only [hlogk_exp, hlog_c, log_120_tight, hlog_log2, hlog2_gt, hlog2_lt]
    · have hub := case_three_le_log_ub (a := 6.5) (M := 35) hs3 (by norm_num)
        (hlog_c.trans (by nlinarith only [Real.log_pos one_lt_two])) (by norm_num)
      linarith only [hlogk_exp, hub]
  linarith only [hll_lt_logk, hlogk_lt_35, mul_log_lt_nth_prime_sub_one hs]

/-- Case II of Subsection 3.3 ($\min(2n, k/2) = 2n$), Eq. (\ref{ps3}):
$p_{s-1} > \frac{1}{31} \log n$. -/
theorem nth_prime_gt_log_div_31_of_case_II {k n s : ℕ}
    (hk : 2 ≤ k) (hn : 4 ≤ n) (hs : 2 ≤ s) (hsk : s < k)
    (hn_lt : (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2))
    (hmin : min (2 * (n : ℝ)) ((k : ℝ) / 2) = 2 * (n : ℝ)) {β : Fin s → ℕ}
    (hprod : (kPellStdSeq k n : ℤ) =
      ∏ i : Fin s, (Nat.nth Nat.Prime i.1 : ℤ) ^ β i) :
    (1 / 31 : ℝ) * Real.log (n : ℝ) < (Nat.nth Nat.Prime (s - 1) : ℝ) := by
  have hmin_lt := min_two_n_k_div_two_lt hk hn hs hn_lt hprod
  rw [hmin] at hmin_lt
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [two_mul_log_two_le_log hn, hlog2_gt]
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have hlogs_pos : 0 < Real.log (s : ℝ) := by linarith only [hlogs_ge, hlog2_gt]
  have hn_div : (n : ℝ) / Real.log (n : ℝ) <
      1.15 * 10 ^ 11 * (s : ℝ) ^ (4.5 : ℝ) * (120 * Real.log (s : ℝ)) ^ s := by
    rw [div_lt_iff₀ hlogn_pos]; linarith only [hmin_lt]
  have hlog_c1 : Real.log (1.15 * 10 ^ 11 : ℝ) < 25.475 := by
    have h := log_lt_mul_log_two (1.15 * 10 ^ 11 : ℝ) (147 / 4 : ℝ) 147 4
      (by positivity) (by decide) (by norm_num) (by norm_num)
    linarith only [h, hlog2_lt]
  have hlogT : Real.log (1.15 * 10 ^ 11 : ℝ) + (4.5 : ℝ) * Real.log (s : ℝ) +
      (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) < 28.63 * (s : ℝ) * Real.log (s : ℝ) := by
    nlinarith only [hlog_c1, log_120_mul_log_lt hs, hs_real, hlogs_ge, hlog2_gt]
  have hstep := lt_two_mul_rpow_120_step (by exact_mod_cast (by omega : 1 < n)) hs
    (by norm_num) (by norm_num) hn_div hlogT
  rw [show (4.5 : ℝ) + 1 = 5.5 by norm_num] at hstep
  have hn_ub : (n : ℝ) < 6.6 * 10 ^ 12 * (s : ℝ) ^ (5.5 : ℝ) *
      (120 * Real.log (s : ℝ)) ^ s * Real.log (s : ℝ) := by
    have htail := mul_lt_mul_of_pos_right
      (by norm_num : 2 * (1.15 * 10 ^ 11 : ℝ) * 28.63 < 6.6 * 10 ^ 12)
      (by positivity : 0 < (s : ℝ) ^ (5.5 : ℝ) * (120 * Real.log (s : ℝ)) ^ s * Real.log (s : ℝ))
    linarith only [hstep, htail]
  have hlogn_exp : Real.log (n : ℝ) <
      Real.log (6.6 * 10 ^ 12 : ℝ) + 5.5 * Real.log (s : ℝ) +
        (s : ℝ) * Real.log (120 * Real.log (s : ℝ)) + Real.log (Real.log (s : ℝ)) := by
    have h := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hn_ub
    rw [Real.log_mul (by positivity) hlogs_pos.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
      Real.log_pow] at h
    linarith only [h]
  have hlog_c2 : Real.log (6.6 * 10 ^ 12 : ℝ) < (128 / 3 : ℝ) * Real.log 2 :=
    log_lt_mul_log_two (6.6 * 10 ^ 12 : ℝ) (128 / 3 : ℝ) 128 3
      (by positivity) (by decide) (by norm_num) (by norm_num)
  have hlogn_lt_31 : Real.log (n : ℝ) < 31 * (s : ℝ) * Real.log (s : ℝ) := by
    rcases eq_or_lt_of_le hs with rfl | hs3
    · have hlog_log2_neg : Real.log (Real.log 2) < 0 :=
        Real.log_neg (Real.log_pos one_lt_two) (by linarith only [hlog2_lt])
      rw [Real.log_mul (by norm_num) hlogs_pos.ne'] at hlogn_exp
      push_cast at hlogn_exp ⊢
      linarith only [hlogn_exp, hlog_c2, log_120_tight, hlog_log2_neg, Real.log_pos one_lt_two]
    · have hub := case_three_le_log_ub (a := 5.5) (M := 31) hs3 (by norm_num)
        (hlog_c2.trans (by nlinarith only [Real.log_pos one_lt_two])) (by norm_num)
      linarith only [hlogn_exp, hub]
  linarith only [hlogn_lt_31, mul_log_lt_nth_prime_sub_one hs]

end Subsection33

section ConditionalTheorem11

/-- Conditional form of Theorem 1.1: for all $k \ge 2$ and $n \ge 4$, if
$2 < \mathcal{P}(P_n^{(k)})$, then $\mathcal{P}(P_n^{(k)}) > \frac{1}{104} \log \log n$. -/
theorem theorem_1_1_of_two_lt_maxPrimeFacConv {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hp : 2 < maxPrimeFacConv (kPellStdSeq k n)) :
    (1 / 104 : ℝ) * Real.log (Real.log (n : ℝ)) <
      (maxPrimeFacConv (kPellStdSeq k n) : ℝ) := by
  set p := maxPrimeFacConv (kPellStdSeq k n)
  have hp_prime : p.Prime :=
    prime_maxPrimeFacConv (one_lt_natAbs_kPellStdSeq (by omega : 2 ≤ (n : ℤ)))
  set s := Nat.count Nat.Prime p + 1
  have hs : 2 ≤ s := by
    by_contra! hle1
    have h2 := Nat.nth_count hp_prime
    rw [show Nat.count Nat.Prime p = 0 by omega, Nat.nth_prime_zero_eq_two] at h2
    omega
  have hnth : Nat.nth Nat.Prime (s - 1) = p := by
    rw [show s - 1 = Nat.count Nat.Prime p by omega]; exact Nat.nth_count hp_prime
  obtain ⟨β, hprod⟩ := exists_prime_factorization_of_maxPrimeFacConv_le
    (by omega : 1 ≤ n) (by omega : 1 ≤ s) hnth.symm.le
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have hexp_ltn : Real.exp 1 < (n : ℝ) :=
      (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 < 4).trans_le (by exact_mod_cast hn)
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hexp_ltn
  have hll_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlogn_gt1
  have hll_lt : Real.log (Real.log (n : ℝ)) < Real.log (n : ℝ) := log_div_lt_self hlogn_gt1.le
  by_cases hks : k ≤ s
  · have h37 := nth_prime_gt_log_div_37_of_le hk hn hs hks hprod
    rw [hnth] at h37; linarith only [h37, hll_lt, hll_pos]
  · push Not at hks
    by_cases hge : Real.goldenRatio ^ ((k : ℝ) / 2) ≤ (n : ℝ)
    · have h104 := nth_prime_gt_log_div_104_of_goldenRatio_rpow_le hk hn hs hks hge hprod
      rw [hnth] at h104; linarith only [h104, hll_lt, hll_pos]
    · push Not at hge
      rcases le_total ((k : ℝ) / 2) (2 * (n : ℝ)) with hcase | hcase
      · have h35 := nth_prime_gt_log_log_div_35_of_case_I hk hn hs hks hge
          (min_eq_right hcase) hprod
        rw [hnth] at h35; linarith only [h35, hll_pos]
      · have h31 := nth_prime_gt_log_div_31_of_case_II hk hn hs hks hge
          (min_eq_left hcase) hprod
        rw [hnth] at h31; linarith only [h31, hll_lt, hll_pos]

end ConditionalTheorem11

end Papers.arxiv_2504_19052
