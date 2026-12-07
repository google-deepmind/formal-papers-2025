module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Tianjian Xu, "On Bilateral
   Multiple Sums and Rogers-Ramanujan Type Identities", arXiv:2510.17209 (v5),
   https://arxiv.org/abs/2510.17209v5, SIGMA 22 (2026), 038, DOI:
   https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038). Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.RamanujanPsi
public import PaperLib.Analysis.QCalculus.RamanujanPsi11

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Integer-Indexed $q$-Pochhammer Symbols and the Bilateral Euler Identity

This module formalizes the $q$-series preliminaries in Sections 1 and 2.1 of Chen and Xu
(*On Bilateral Multiple Sums and Rogers--Ramanujan Type Identities*, `arXiv:2510.17209v5`,
SIGMA 22 (2026), 038):

1. **Integer-indexed $q$-shifted factorials and pole-cleared reciprocals**: reuses canonical
   `QCalculus.qPochhammerZ` from `PaperLib.Analysis.QCalculus.RamanujanPsi` (extending
   `TauCeti.qPochhammer a q n` to negative indices via $(a; q)_{-n} = ((a q^{-n}; q)_n)^{-1}$),
   establishing nonvanishing and shift/quotient identities (`qPochhammerZ_ne_zero`,
   `qPochhammer_neg_shift_mul_qPochhammerZ`, `qPochhammerInf_div_qPochhammerZ`), together with
   the pole-cleared reciprocal `invQPochhammerZ a q k` representing $1 / (a; q)_k$ as
   $(a; q)_k^{-1}$ for $k \ge 0$ and $(a q^k; q)_{-k}$ for $k < 0$, its vanishing for $a = q$
   and $k < 0$, its agreement with `QCalculus.psi11Ratio 0 a q k`, and the infinite-product
   shift relation `invQPochhammerZ a q k = (a q^k; q)_\infty / (a; q)_\infty` for all
   $k \in \mathbb{Z}$.
2. **Ramanujan's ${}_1\psi_1$ summation**: both the pole-cleared `QCalculus.psi11Ratio` form
   (via `QCalculus.tsum_ramanujan_psi11`) and the two-sided nonvanishing
   `QCalculus.qPochhammerZ` quotient form on $\mathbb{C}$ (via `QCalculus.psi11_ramanujan`).
3. **Asymptotic limit and Jacobi triple product**:
   $\lim_{a \to \infty} (a; q)_n a^{-n} = (-1)^n q^{\binom{n}{2}}$ and the bilateral Jacobi
   triple product identity
   $(q, z, q/z; q)_\infty = \sum_{n \in \mathbb{Z}} (-1)^n q^{\binom{n}{2}} z^n$.
4. **Bilateral Euler summation and circle specializations**: the bilateral summation formula
   $\sum_{k \in \mathbb{Z}} \frac{(-z)^k q^{\binom{k}{2}}}{(b; q)_k} =
   \frac{(q, z, q/z; q)_\infty}{(b, b/z; q)_\infty}$ (proved without auxiliary $z$-pole
   exclusions in both pole-cleared `invQPochhammerZ` and guarded `QCalculus.qPochhammerZ`
   forms) together with its two contour-integral specializations at $(b, z) \mapsto (x q, x z)$
   and $(b, z) \mapsto (y q, y q / z)$.

## Main declarations

* `Papers.arxiv_2510_17209.qPochhammerZ_ne_zero`,
  `Papers.arxiv_2510_17209.qPochhammer_neg_shift_mul_qPochhammerZ`,
  `Papers.arxiv_2510_17209.invQPochhammerZ`,
  `Papers.arxiv_2510_17209.invQPochhammerZ_self_of_neg`,
  `Papers.arxiv_2510_17209.invQPochhammerZ_eq_psi11Ratio_zero`,
  `Papers.arxiv_2510_17209.invQPochhammerZ_eq_div_qPochhammerInf`,
  `Papers.arxiv_2510_17209.qPochhammerInf_div_qPochhammerZ`.
* `Papers.arxiv_2510_17209.ramanujan_psi11_sum`,
  `Papers.arxiv_2510_17209.ramanujan_psi11_sum_qPochhammerZ`.
* `Papers.arxiv_2510_17209.tendsto_qPochhammer_mul_inv_pow`,
  `Papers.arxiv_2510_17209.jacobi_triple_product`.
* `Papers.arxiv_2510_17209.bilateral_euler_sum`,
  `Papers.arxiv_2510_17209.bilateral_euler_sum_qPochhammerZ`,
  `Papers.arxiv_2510_17209.bilateral_euler_circle_one`,
  `Papers.arxiv_2510_17209.bilateral_euler_circle_two`.

## Source correspondence

Corresponds to `sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

* Section 1 (`\section{Introduction}`):
  - Displays for $(a; q)_n$, $(a; q)_{-n}$, and $(a; q)_\infty$: `QCalculus.qPochhammerZ`,
    `QCalculus.qPochhammerZ_natCast`, `QCalculus.qPochhammerZ_neg_natCast` (from
    `PaperLib.Analysis.QCalculus.RamanujanPsi`), `qPochhammerZ_ne_zero`,
    `qPochhammer_neg_shift_mul_qPochhammerZ`, `invQPochhammerZ`,
    `invQPochhammerZ_self_of_neg`.
  - Equation (1.5) (`\label{1psi1}`, Ramanujan's ${}_1\psi_1$ summation): `ramanujan_psi11_sum`,
    `ramanujan_psi11_sum_qPochhammerZ`.
* Section 2.1 (`\subsection{Some fundamental identities and the integral method}`):
  - Asymptotic limit $\lim_{a \to \infty} (a; q)_n a^{-n} = (-1)^n q^{\binom{n}{2}}$:
    `tendsto_qPochhammer_mul_inv_pow`.
  - Jacobi triple product display: `jacobi_triple_product`.
  - Equation (2.1): `bilateral_euler_sum`,
    `bilateral_euler_sum_qPochhammerZ`.
  - Equation (2.2): `bilateral_euler_circle_one`.
  - Equation (2.3): `bilateral_euler_circle_two`.
-/

public section

namespace Papers.arxiv_2510_17209

open Filter Topology Bornology TauCeti QCalculus

/-! ### 1. Integer-Indexed $q$-Pochhammer Symbols and Pole-Cleared Reciprocals -/

section QPochhammerZField

variable {K : Type*} [Field K]

private lemma qPochhammerZ_negSucc (a q : K) (n : ℕ) :
    qPochhammerZ a q (Int.negSucc n) =
      (qPochhammer (a * q ^ (Int.negSucc n)) q (n + 1))⁻¹ :=
  qPochhammerZ_neg_natCast a q (n + 1)

/-- Nonvanishing of `QCalculus.qPochhammerZ a q k` for all $k \in \mathbb{Z}$ whenever $q \ne 0$ and
$a q^m \ne 1$ for every $m \in \mathbb{Z}$. -/
theorem qPochhammerZ_ne_zero {a q : K} (hq0 : q ≠ 0) (ha : ∀ m : ℤ, a * q ^ m ≠ 1) (k : ℤ) :
    qPochhammerZ a q k ≠ 0 := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, qPochhammerZ_natCast, qPochhammer_ne_zero_iff]
    intro j _ hj
    exact ha j (by simpa [zpow_natCast] using hj)
  | negSucc n =>
    rw [qPochhammerZ_negSucc]
    refine inv_ne_zero ?_
    rw [qPochhammer_ne_zero_iff]
    intro j _ hj
    refine ha (Int.negSucc n + (j : ℤ)) ?_
    rwa [zpow_add₀ hq0, zpow_natCast, ← mul_assoc]

/-- Product of `qPochhammer (a * q ^ (-n)) q n` and `QCalculus.qPochhammerZ a q (-n)` equals `1`
whenever the denominator product is nonzero. -/
theorem qPochhammer_neg_shift_mul_qPochhammerZ {a q : K} {n : ℕ}
    (h : qPochhammer (a * q ^ (-(n : ℤ))) q n ≠ 0) :
    qPochhammer (a * q ^ (-(n : ℤ))) q n * qPochhammerZ a q (-(n : ℤ)) = 1 := by
  rw [qPochhammerZ_neg_natCast]
  exact mul_inv_cancel₀ h

/-- The pole-cleared reciprocal $q$-shifted factorial representing $1 / (a; q)_k$ for
$k \in \mathbb{Z}$ over a field `K`: for $k = n \ge 0$ it is $(a; q)_n^{-1}$, and for
$k = -n < 0$ it is the cleared product $(a q^{-n}; q)_n$. -/
@[expose] def invQPochhammerZ (a q : K) (k : ℤ) : K :=
  if 0 ≤ k then (qPochhammer a q k.toNat)⁻¹
  else qPochhammer (a * q ^ k) q (-k).toNat

/-- At $k = 0$, `invQPochhammerZ a q 0 = 1`. -/
@[simp, grind =]
theorem invQPochhammerZ_zero (a q : K) : invQPochhammerZ a q 0 = 1 := by
  dsimp only [invQPochhammerZ]
  simp

/-- For natural numbers $n : \mathbb{N}$, `invQPochhammerZ a q n = (qPochhammer a q n)⁻¹`. -/
@[simp, grind =]
theorem invQPochhammerZ_natCast (a q : K) (n : ℕ) :
    invQPochhammerZ a q (n : ℤ) = (qPochhammer a q n)⁻¹ := by
  dsimp only [invQPochhammerZ]
  simp

/-- For negative integers `Int.negSucc n = -(n + 1)`, `invQPochhammerZ a q (Int.negSucc n)`
evaluates to the finite product `qPochhammer (a * q ^ (Int.negSucc n)) q (n + 1)`. -/
@[simp, grind =]
theorem invQPochhammerZ_negSucc (a q : K) (n : ℕ) :
    invQPochhammerZ a q (Int.negSucc n) =
      qPochhammer (a * q ^ (Int.negSucc n)) q (n + 1) := by
  have hneg : ¬ (0 ≤ Int.negSucc n) := by omega
  have htoNat : (-Int.negSucc n).toNat = n + 1 := by omega
  dsimp only [invQPochhammerZ]
  rw [ite_eq_right hneg, htoNat]

/-- At $a = 0$, `invQPochhammerZ 0 q k = 1` for every $k \in \mathbb{Z}$. -/
@[simp]
theorem invQPochhammerZ_zero_left (q : K) (k : ℤ) : invQPochhammerZ 0 q k = 1 := by
  have hnat : ∀ n : ℕ, qPochhammer (0 : K) q n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => simp [qPochhammer_succ, ih]
  cases k with
  | ofNat n => simp [invQPochhammerZ_natCast, hnat]
  | negSucc n => simp [invQPochhammerZ_negSucc, hnat]

/-- For negative indices $k < 0$ and $q \ne 0$, the pole-cleared reciprocal
`invQPochhammerZ q q k` vanishes because $(q^{1 - n}; q)_n = 0$ for $n = -k \ge 1$. -/
theorem invQPochhammerZ_self_of_neg {q : K} (hq : q ≠ 0) {k : ℤ} (hk : k < 0) :
    invQPochhammerZ q q k = 0 := by
  cases k with
  | ofNat n =>
    exact absurd hk (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc n =>
    rw [invQPochhammerZ_negSucc, Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast]
    rcases n with _ | m
    · simp [hq]
    · have hmul : q * (q ^ (m + 2))⁻¹ = (q ^ (m + 1))⁻¹ := by
        rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
      rw [hmul]
      exact qPochhammer_inv_pow_eq_zero_of_lt hq (by omega : m + 1 < m + 2)

/-- Whenever $q \ne 0$, `invQPochhammerZ a q k` agrees with `QCalculus.psi11Ratio 0 a q k`. -/
theorem invQPochhammerZ_eq_psi11Ratio_zero {a q : K} (hq0 : q ≠ 0) (k : ℤ) :
    invQPochhammerZ a q k = psi11Ratio 0 a q k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, invQPochhammerZ_natCast, psi11Ratio_ofNat, qPochhammer_zero_left,
      one_div]
  | negSucc m =>
    rw [invQPochhammerZ_negSucc, show Int.negSucc m = -(m + 1 : ℤ) by omega,
      psi11Ratio_neg_add_one_inv hq0 m]
    simp only [zero_mul, sub_zero, Finset.prod_const_one, div_one]
    rw [qPochhammer_def, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hexp : -(m + 1 : ℤ) + (m + 1 - 1 - j : ℕ) = -((j + 1 : ℕ) : ℤ) := by omega
    rw [mul_assoc, ← zpow_natCast q (m + 1 - 1 - j), ← zpow_add₀ hq0, hexp, zpow_neg,
      zpow_natCast]

/-- Under two-sided pole avoidance $a q^m \ne 1$ ($m \in \mathbb{Z}$) with $q \ne 0$,
`invQPochhammerZ a q k` is the exact multiplicative inverse of `qPochhammerZ a q k`. -/
theorem invQPochhammerZ_eq_inv_qPochhammerZ {a q : K} (hq0 : q ≠ 0)
    (ha : ∀ m : ℤ, a * q ^ m ≠ 1) (k : ℤ) :
    invQPochhammerZ a q k = (qPochhammerZ a q k)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, invQPochhammerZ_natCast, qPochhammerZ_natCast]
    refine inv_mul_cancel₀ ?_
    rw [qPochhammer_ne_zero_iff]
    intro j _ hj
    exact ha j (by simpa [zpow_natCast] using hj)
  | negSucc n =>
    rw [invQPochhammerZ_negSucc, qPochhammerZ_negSucc]
    refine mul_inv_cancel₀ ?_
    rw [qPochhammer_ne_zero_iff]
    intro j _ hj
    exact ha (Int.negSucc n + j) (by rwa [zpow_add₀ hq0, zpow_natCast, ← mul_assoc])

/-- Under two-sided pole avoidance on $a$ and $b$ with $q \ne 0$, `QCalculus.psi11Ratio a b q k`
equals `qPochhammerZ a q k / qPochhammerZ b q k`. -/
theorem psi11Ratio_eq_qPochhammerZ_div {a b q : K} (hq0 : q ≠ 0)
    (ha : ∀ m : ℤ, a * q ^ m ≠ 1) (hb : ∀ m : ℤ, b * q ^ m ≠ 1) (k : ℤ) :
    psi11Ratio a b q k = qPochhammerZ a q k / qPochhammerZ b q k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, psi11Ratio_ofNat, qPochhammerZ_natCast, qPochhammerZ_natCast]
  | negSucc m =>
    have hqa_ne : qPochhammer (a * q ^ Int.negSucc m) q (m + 1) ≠ 0 := by
      rw [qPochhammer_ne_zero_iff]
      intro j _ hj
      exact ha (Int.negSucc m + j) (by rwa [zpow_add₀ hq0, zpow_natCast, ← mul_assoc])
    have hqb_ne : qPochhammer (b * q ^ Int.negSucc m) q (m + 1) ≠ 0 := by
      rw [qPochhammer_ne_zero_iff]
      intro j _ hj
      exact hb (Int.negSucc m + j) (by rwa [zpow_add₀ hq0, zpow_natCast, ← mul_assoc])
    have hprod : ∀ c : K,
        (∏ j ∈ Finset.range (m + 1), (1 - c * (q ^ (j + 1))⁻¹)) =
          qPochhammer (c * q ^ Int.negSucc m) q (m + 1) := fun c ↦ by
      symm
      rw [qPochhammer_def, ← Finset.prod_range_reflect]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hexp : Int.negSucc m + ((m + 1 - 1 - j : ℕ) : ℤ) = -((j + 1 : ℕ) : ℤ) := by omega
      rw [mul_assoc, ← zpow_natCast q (m + 1 - 1 - j), ← zpow_add₀ hq0, hexp, zpow_neg,
        zpow_natCast]
    rw [qPochhammerZ_negSucc, qPochhammerZ_negSucc,
      show Int.negSucc m = -(m + 1 : ℤ) by omega, psi11Ratio_neg_add_one_inv hq0 m,
      show (-(m + 1 : ℤ)) = Int.negSucc m by omega, hprod b, hprod a]
    field_simp [hqa_ne, hqb_ne]

end QPochhammerZField

section QPochhammerZNormed

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- Infinite-product representation of `invQPochhammerZ`: for $\lVert q \rVert < 1$, $q \ne 0$,
and $a q^m \ne 1$ for all $m \in \mathbb{N}$,
`invQPochhammerZ a q k = (a q^k; q)_\infty / (a; q)_\infty` for every $k \in \mathbb{Z}$. -/
theorem invQPochhammerZ_eq_div_qPochhammerInf {a q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : ∀ m : ℕ, a * q ^ m ≠ 1) (k : ℤ) :
    invQPochhammerZ a q k = qPochhammerInf (a * q ^ k) q / qPochhammerInf a q := by
  have hainf : qPochhammerInf a q ≠ 0 := qPochhammerInf_ne_zero hq ha
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, invQPochhammerZ_natCast, zpow_natCast]
    have hfac := qPochhammerInf_eq_qPochhammer_mul hq a n
    have hne : qPochhammer a q n ≠ 0 := by
      rw [qPochhammer_ne_zero_iff]
      intro j _ hj
      exact ha j hj
    rw [eq_div_iff hainf, hfac, inv_mul_cancel_left₀ hne]
  | negSucc n =>
    rw [invQPochhammerZ_negSucc, eq_div_iff hainf]
    have hfac := qPochhammerInf_eq_qPochhammer_mul hq (a * q ^ (Int.negSucc n)) (n + 1)
    have hpow : a * q ^ (Int.negSucc n) * q ^ (n + 1) = a := by
      rw [Int.negSucc_eq, zpow_neg, ← Nat.cast_succ, zpow_natCast, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hq0), mul_one]
    rw [hpow] at hfac
    exact hfac.symm

/-- Guarded integer shift law for $(a; q)_\infty / (a; q)_k$: for $\lVert q \rVert < 1$,
$q \ne 0$, and $a q^m \ne 1$ for all $m \in \mathbb{Z}$,
$(a; q)_\infty / (a; q)_k = (a q^k; q)_\infty$ for every $k \in \mathbb{Z}$ with
$(a; q)_k \ne 0$. -/
theorem qPochhammerInf_div_qPochhammerZ {a q : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (ha : ∀ m : ℤ, a * q ^ m ≠ 1) (k : ℤ) :
    qPochhammerInf a q / qPochhammerZ a q k = qPochhammerInf (a * q ^ k) q := by
  have ha_nat : ∀ m : ℕ, a * q ^ m ≠ 1 := fun m ↦ by simpa [zpow_natCast] using ha m
  have hainf : qPochhammerInf a q ≠ 0 := qPochhammerInf_ne_zero hq ha_nat
  have hinv := invQPochhammerZ_eq_div_qPochhammerInf hq hq0 ha_nat k
  rw [invQPochhammerZ_eq_inv_qPochhammerZ hq0 ha k] at hinv
  rw [div_eq_mul_inv, hinv, mul_div_cancel₀ _ hainf]

end QPochhammerZNormed

/-! ### 2. Ramanujan's ${}_1\psi_1$ Summation, Asymptotics, and Jacobi Triple Product -/

section RamanujanAndJTP

/-- Ramanujan's ${}_1\psi_1$ summation theorem on $\mathbb{C}$ in pole-cleared
`QCalculus.psi11Ratio` form: for $q \ne 0$, $\lVert q \rVert < 1$, $a \ne 0$,
$\lVert b / a \rVert < \lVert z \rVert < 1$, $(b; q)_\infty \ne 0$, and
$(q / a; q)_\infty \ne 0$,
$\sum_{n \in \mathbb{Z}} R_{a, b; q}(n)\, z^n =
\frac{(q, b / a, a z, q / (a z); q)_\infty}{(b, q / a, z, b / (a z); q)_\infty}$. -/
theorem ramanujan_psi11_sum {a b q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b / a‖ < ‖z‖) (hz1 : ‖z‖ < 1) (hb_inf : qPochhammerInf b q ≠ 0)
    (hqa_inf : qPochhammerInf (q / a) q ≠ 0) :
    (∑' n : ℤ, psi11Ratio a b q n * z ^ n) =
      (qPochhammerInf q q * qPochhammerInf (b / a) q *
        qPochhammerInf (a * z) q * qPochhammerInf (q / (a * z)) q) /
      (qPochhammerInf b q * qPochhammerInf (q / a) q *
        qPochhammerInf z q * qPochhammerInf (b / (a * z)) q) := by
  have hbz' : ‖b‖ < ‖a * z‖ := by
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    rw [norm_div, div_lt_iff₀ ha_pos] at hbz
    rwa [norm_mul, mul_comm]
  rw [tsum_ramanujan_psi11 hq0 hq1 ha0 hbz' hz1 hb_inf hqa_inf]
  ring

/-- Ramanujan's ${}_1\psi_1$ summation theorem on $\mathbb{C}$ written directly in terms of
`qPochhammerZ a q n / qPochhammerZ b q n` under two-sided pole avoidance on $a$ and $b$:
for $q \ne 0$, $\lVert q \rVert < 1$, $a \ne 0$, $\lVert b / a \rVert < \lVert z \rVert < 1$,
$a q^m \ne 1$ for all $m \in \mathbb{Z}$, and $b q^m \ne 1$ for all $m \in \mathbb{Z}$,
$\sum_{n \in \mathbb{Z}} \frac{(a; q)_n}{(b; q)_n} z^n =
\frac{(q, b / a, a z, q / (a z); q)_\infty}{(b, q / a, z, b / (a z); q)_\infty}$. -/
theorem ramanujan_psi11_sum_qPochhammerZ {a b q z : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (ha0 : a ≠ 0) (hbz : ‖b / a‖ < ‖z‖) (hz1 : ‖z‖ < 1)
    (ha : ∀ m : ℤ, a * q ^ m ≠ 1) (hb : ∀ m : ℤ, b * q ^ m ≠ 1) :
    (∑' n : ℤ, (qPochhammerZ a q n / qPochhammerZ b q n) * z ^ n) =
      (qPochhammerInf q q * qPochhammerInf (b / a) q *
        qPochhammerInf (a * z) q * qPochhammerInf (q / (a * z)) q) /
      (qPochhammerInf b q * qPochhammerInf (q / a) q *
        qPochhammerInf z q * qPochhammerInf (b / (a * z)) q) := by
  have hb_inf : qPochhammerInf b q ≠ 0 :=
    qPochhammerInf_ne_zero hq1 fun m ↦ by simpa [zpow_natCast] using hb m
  have hqa_inf : qPochhammerInf (q / a) q ≠ 0 := by
    refine qPochhammerInf_ne_zero hq1 fun m hm ↦ ?_
    refine ha (-(m + 1 : ℤ)) ?_
    have hpow : q / a * q ^ m = (a * q ^ (-(m + 1 : ℤ)))⁻¹ := by
      rw [show (-(m + 1 : ℤ)) = -1 - (m : ℤ) by omega, zpow_sub₀ hq0, zpow_neg_one, zpow_natCast]
      field_simp [hq0, ha0]
    rw [hpow, inv_eq_one] at hm
    exact hm
  rw [← psi11_eq_tsum, psi11_ramanujan hq0 hq1 ha0 hbz hz1 hb_inf hqa_inf]
  ring

/-- Polynomial-growth limit of the finite $q$-shifted factorial: for fixed $n \in \mathbb{N}$ and
$q \in \mathbb{C}$, $\lim_{a \to \infty} (a; q)_n a^{-n} = (-1)^n q^{\binom{n}{2}}$. -/
theorem tendsto_qPochhammer_mul_inv_pow (q : ℂ) (n : ℕ) :
    Tendsto (fun a : ℂ ↦ qPochhammer a q n * a⁻¹ ^ n)
      (cobounded ℂ) (nhds ((-1 : ℂ) ^ n * q ^ (n.choose 2))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Tendsto (fun a : ℂ ↦ (1 - a * q ^ n) * a⁻¹) (cobounded ℂ) (nhds (-q ^ n)) := by
      have hinv : Tendsto (fun a : ℂ ↦ a⁻¹) (cobounded ℂ) (nhds 0) := tendsto_inv₀_cobounded
      have hev : ∀ᶠ a : ℂ in cobounded ℂ,
          (1 - a * q ^ n) * a⁻¹ = a⁻¹ - q ^ n := by
        filter_upwards [eventually_ne_cobounded (0 : ℂ)] with a ha
        field_simp [ha]
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      simpa using hinv.sub_const (q ^ n)
    have hmul := ih.mul h1
    have hlim : (-1 : ℂ) ^ n * q ^ (n.choose 2) * (-q ^ n) =
        (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1).choose 2) := by
      have hch : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]
      rw [hch, pow_add, pow_succ]
      ring
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with a _
    rw [qPochhammer_succ, pow_succ]
    ring

/-- Jacobi triple product identity over a complete normed field `𝕜`: for $\lVert q \rVert < 1$
and $z \ne 0$,
$(q; q)_\infty (z; q)_\infty (q / z; q)_\infty =
\sum_{n \in \mathbb{Z}} (-1)^n q^{n(n-1)/2} z^n$. -/
theorem jacobi_triple_product {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q =
      ∑' n : ℤ, (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n :=
  (tsum_jacobi_triple_product hq hz).symm

end RamanujanAndJTP

/-! ### 3. Bilateral Euler Identity and Circle Specializations -/

section BilateralEuler

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

private lemma int_choose_two_ofNat (n : ℕ) :
    ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n.choose 2 : ℕ) : ℤ) := by
  rw [Nat.choose_two_right]; cases n <;> simp

private lemma choose_two_add_identity (k : ℤ) (m : ℕ) :
    k * (k - 1) / 2 + k * (m : ℤ) + ((m.choose 2 : ℕ) : ℤ) =
      (k + (m : ℤ)) * ((k + (m : ℤ)) - 1) / 2 := by
  have hm := int_choose_two_ofNat m
  obtain ⟨r, hr⟩ := (Int.even_mul_pred_self k).two_dvd
  obtain ⟨s, hs⟩ := (Int.even_mul_pred_self (m : ℤ)).two_dvd
  have h1 : k * (k - 1) / 2 = r := by omega
  have h2 : (m : ℤ) * ((m : ℤ) - 1) / 2 = s := by omega
  have h3 : (k + (m : ℤ)) * ((k + (m : ℤ)) - 1) = 2 * (r + s + k * (m : ℤ)) := by
    linear_combination hr + hs
  omega

private def shiftAddEquiv : ℤ × ℕ ≃ ℤ × ℕ where
  toFun p := (p.1 + (p.2 : ℤ), p.2)
  invFun p := (p.1 - (p.2 : ℤ), p.2)
  left_inv p := Prod.ext (by simp) rfl
  right_inv p := Prod.ext (by simp) rfl

private def bilateralEulerTerm (b q z : 𝕜) (p : ℤ × ℕ) : 𝕜 :=
  (-z) ^ p.1 * q ^ (p.1 * (p.1 - 1) / 2) *
    ((-1 : 𝕜) ^ p.2 * q ^ (p.2.choose 2) * (b * q ^ p.1) ^ p.2 / qPochhammer q q p.2)

omit [CompleteSpace 𝕜] in
private lemma bilateralEulerTerm_eq_shifted {b q z : 𝕜} (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (k : ℤ) (m : ℕ) :
    bilateralEulerTerm b q z (k, m) =
      ((-1 : 𝕜) ^ (k + (m : ℤ)) *
          q ^ ((k + (m : ℤ)) * ((k + (m : ℤ)) - 1) / 2) *
          z ^ (k + (m : ℤ))) *
        ((b / z) ^ m / qPochhammer q q m) := by
  dsimp only [bilateralEulerTerm]
  have hneg : (-z) ^ k * (-1 : 𝕜) ^ m = (-1 : 𝕜) ^ (k + (m : ℤ)) * z ^ k := by
    rw [neg_eq_neg_one_mul z, mul_zpow, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_natCast]
    ring
  have hbz : z ^ k * b ^ m = z ^ (k + (m : ℤ)) * (b / z) ^ m := by
    rw [zpow_add₀ hz0, zpow_natCast, div_pow]
    field_simp [pow_ne_zero m hz0]
  have hq_exp : q ^ (k * (k - 1) / 2) * q ^ (m.choose 2) * (q ^ k) ^ m =
      q ^ ((k + (m : ℤ)) * ((k + (m : ℤ)) - 1) / 2) := by
    rw [← zpow_natCast q (m.choose 2), ← zpow_natCast (q ^ k) m, ← zpow_mul,
      ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    congr 1
    linarith [choose_two_add_identity k m]
  calc (-z) ^ k * q ^ (k * (k - 1) / 2) *
        ((-1 : 𝕜) ^ m * q ^ m.choose 2 * (b * q ^ k) ^ m / qPochhammer q q m)
      = ((-z) ^ k * (-1 : 𝕜) ^ m) * (q ^ (k * (k - 1) / 2) * q ^ m.choose 2 * (q ^ k) ^ m) *
          b ^ m / qPochhammer q q m := by rw [mul_pow]; ring
    _ = (-1 : 𝕜) ^ (k + (m : ℤ)) * q ^ ((k + (m : ℤ)) * ((k + (m : ℤ)) - 1) / 2) *
          (z ^ k * b ^ m) / qPochhammer q q m := by rw [hneg, hq_exp]; ring
    _ = _ := by rw [hbz]; ring

omit [CompleteSpace 𝕜] in
private lemma norm_bilateralEulerTerm_eq {b q z : 𝕜} (hq0 : q ≠ 0) (hz0 : z ≠ 0) (p : ℤ × ℕ) :
    ‖bilateralEulerTerm b q z p‖ =
      (‖(-1 : 𝕜) ^ (shiftAddEquiv p).1 *
          q ^ ((shiftAddEquiv p).1 * ((shiftAddEquiv p).1 - 1) / 2) *
          z ^ (shiftAddEquiv p).1‖) *
      ‖(b / z) ^ (shiftAddEquiv p).2 / qPochhammer q q (shiftAddEquiv p).2‖ := by
  rcases p with ⟨k, m⟩
  rw [bilateralEulerTerm_eq_shifted hq0 hz0 k m, norm_mul]
  rfl

omit [CompleteSpace 𝕜] in
private lemma qPochhammer_norm_pos_and_le {q : 𝕜} (hq : ‖q‖ < 1) (m : ℕ) :
    0 < qPochhammer ‖q‖ ‖q‖ m ∧ qPochhammer ‖q‖ ‖q‖ m ≤ ‖qPochhammer q q m‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : ‖q‖ * ‖q‖ ^ m = ‖q‖ ^ (m + 1) := (pow_succ' ‖q‖ m).symm
    have hfac : 0 < 1 - ‖q‖ * ‖q‖ ^ m := by
      rw [hpow]
      exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero m))
    have hle : 1 - ‖q‖ * ‖q‖ ^ m ≤ ‖1 - q * q ^ m‖ := by
      rw [← norm_pow, ← norm_mul, ← norm_one (α := 𝕜)]
      exact norm_sub_norm_le (1 : 𝕜) (q * q ^ m)
    rw [qPochhammer_succ, qPochhammer_succ, norm_mul]
    exact ⟨mul_pos ih.1 hfac,
      mul_le_mul ih.2 hle hfac.le (norm_nonneg _)⟩

omit [CompleteSpace 𝕜] in
private lemma summable_norm_inv_qPochhammer_mul_pow {q w : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    Summable fun m : ℕ ↦ ‖w ^ m / qPochhammer q q m‖ := by
  have hreal : Summable fun m : ℕ ↦ ‖w‖ ^ m / qPochhammer ‖q‖ ‖q‖ m :=
    (hasSum_inv_qPochhammer_mul_pow (by simpa using hq) (by simpa using hw)).summable
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hreal
  rw [norm_div, norm_pow]
  obtain ⟨hpos, hle⟩ := qPochhammer_norm_pos_and_le hq m
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) m) hpos hle

private lemma bilateralEulerTerm_col {b q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (m : ℕ) :
    (∑' k : ℤ, bilateralEulerTerm b q z (k, m)) =
      (qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q) *
        ((b / z) ^ m / qPochhammer q q m) := by
  simp_rw [bilateralEulerTerm_eq_shifted hq0 hz0 _ m, tsum_mul_right]
  congr 1
  exact ((Equiv.addRight (m : ℤ)).tsum_eq
    (fun n : ℤ ↦ (-1 : 𝕜) ^ n * q ^ (n * (n - 1) / 2) * z ^ n)).trans
    (tsum_jacobi_triple_product hq hz0)

/-- Shifted infinite-product summation identity over a complete normed field `𝕜`: for
$\lVert q \rVert < 1$, $q \ne 0$, $z \ne 0$, and $\lVert b / z \rVert < 1$,
$\sum_{k \in \mathbb{Z}} (-z)^k q^{k(k-1)/2} (b q^k; q)_\infty =
\frac{(q, z, q/z; q)_\infty}{(b / z; q)_\infty}$. -/
theorem tsum_mul_qPochhammerInf_shift {b q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hbz : ‖b / z‖ < 1) :
    (∑' k : ℤ, (-z) ^ k * q ^ (k * (k - 1) / 2) * qPochhammerInf (b * q ^ k) q) =
      qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q /
        qPochhammerInf (b / z) q := by
  have hF_norm : Summable fun p : ℤ × ℕ ↦ ‖bilateralEulerTerm b q z p‖ := by
    have h1 := summable_norm_jacobi_triple_product hq hz0
    have h2 := summable_norm_inv_qPochhammer_mul_pow hq hbz
    have hprod := Summable.mul_of_nonneg h1 h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    exact (shiftAddEquiv.summable_iff.mpr hprod).congr fun p ↦
      (norm_bilateralEulerTerm_eq hq0 hz0 p).symm
  have hF : Summable (bilateralEulerTerm b q z) :=
    hF_norm.of_norm_bounded (fun _ ↦ le_rfl)
  have hrow : ∀ k : ℤ,
      (∑' m : ℕ, bilateralEulerTerm b q z (k, m)) =
        (-z) ^ k * q ^ (k * (k - 1) / 2) * qPochhammerInf (b * q ^ k) q := fun k ↦ by
    dsimp only [bilateralEulerTerm]
    rw [tsum_mul_left, tsum_euler_qPochhammerInf hq (b * q ^ k)]
  calc (∑' k : ℤ, (-z) ^ k * q ^ (k * (k - 1) / 2) * qPochhammerInf (b * q ^ k) q)
      = ∑' k : ℤ, ∑' m : ℕ, bilateralEulerTerm b q z (k, m) :=
          tsum_congr fun k ↦ (hrow k).symm
    _ = ∑' m : ℕ, ∑' k : ℤ, bilateralEulerTerm b q z (k, m) :=
          (Summable.tsum_comm (f := Function.curry (bilateralEulerTerm b q z)) hF).symm
    _ = ∑' m : ℕ, (qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q) *
          ((b / z) ^ m / qPochhammer q q m) :=
          tsum_congr (bilateralEulerTerm_col hq hq0 hz0)
    _ = (qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q) *
          ∑' m : ℕ, (b / z) ^ m / qPochhammer q q m := tsum_mul_left
    _ = (qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q) *
          (1 / qPochhammerInf (b / z) q) := by rw [tsum_inv_qPochhammer_mul_pow hq hbz]
    _ = _ := by ring

/-- Bilateral Euler summation formula over a complete normed field `𝕜` in pole-cleared
`invQPochhammerZ` form: for $\lVert q \rVert < 1$, $q \ne 0$, $z \ne 0$,
$\lVert b / z \rVert < 1$, and $b q^m \ne 1$ for all $m \in \mathbb{N}$,
$\sum_{k \in \mathbb{Z}} (-z)^k q^{k(k-1)/2} \cdot \mathrm{invQPochhammerZ}(b, q, k) =
\frac{(q, z, q/z; q)_\infty}{(b, b/z; q)_\infty}$. -/
theorem bilateral_euler_sum {b q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hbz : ‖b / z‖ < 1) (hb : ∀ m : ℕ, b * q ^ m ≠ 1) :
    (∑' k : ℤ, (-z) ^ k * q ^ (k * (k - 1) / 2) * invQPochhammerZ b q k) =
      (qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q) /
        (qPochhammerInf b q * qPochhammerInf (b / z) q) := by
  have hshift := tsum_mul_qPochhammerInf_shift hq hq0 hz0 hbz
  have hdiv := congrArg (· / qPochhammerInf b q) hshift
  rw [← tsum_div_const] at hdiv
  calc (∑' k : ℤ, (-z) ^ k * q ^ (k * (k - 1) / 2) * invQPochhammerZ b q k)
      = ∑' k : ℤ, (-z) ^ k * q ^ (k * (k - 1) / 2) * qPochhammerInf (b * q ^ k) q /
          qPochhammerInf b q := by
        refine tsum_congr fun k ↦ ?_
        rw [invQPochhammerZ_eq_div_qPochhammerInf hq hq0 hb k, mul_div_assoc']
    _ = _ := by rw [hdiv]; ring

/-- Bilateral Euler summation formula over a complete normed field `𝕜` written directly with
`/ qPochhammerZ b q k` under two-sided pole avoidance $b q^m \ne 1$ ($m \in \mathbb{Z}$), where
every denominator `qPochhammerZ b q k` is nonzero. -/
theorem bilateral_euler_sum_qPochhammerZ {b q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz0 : z ≠ 0)
    (hbz : ‖b / z‖ < 1) (hb : ∀ m : ℤ, b * q ^ m ≠ 1) :
    (∑' k : ℤ, (-z) ^ k * q ^ (k * (k - 1) / 2) / qPochhammerZ b q k) =
      (qPochhammerInf q q * qPochhammerInf z q * qPochhammerInf (q / z) q) /
        (qPochhammerInf b q * qPochhammerInf (b / z) q) := by
  have hb_nat : ∀ m : ℕ, b * q ^ m ≠ 1 := fun m ↦ by simpa [zpow_natCast] using hb m
  rw [← bilateral_euler_sum hq hq0 hz0 hbz hb_nat]
  refine tsum_congr fun k ↦ ?_
  rw [div_eq_mul_inv, invQPochhammerZ_eq_inv_qPochhammerZ hq0 hb k]

/-- First circle specialization of the bilateral Euler sum, setting $b \mapsto x q$ and
$z \mapsto x z$: for $\lVert q \rVert < 1$, $q \ne 0$, $x \ne 0$, $z \ne 0$,
$\lVert q / z \rVert < 1$, and $x q^{m+1} \ne 1$ for all $m \in \mathbb{N}$,
$\sum_{i \in \mathbb{Z}} (-x z)^i q^{i(i-1)/2} \cdot \mathrm{invQPochhammerZ}(x q, q, i) =
\frac{(q, x z, q / (x z); q)_\infty}{(x q, q / z; q)_\infty}$. -/
theorem bilateral_euler_circle_one {x q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hz0 : z ≠ 0) (hqz : ‖q / z‖ < 1) (hx : ∀ m : ℕ, x * q ^ (m + 1) ≠ 1) :
    (∑' i : ℤ, (-x * z) ^ i * q ^ (i * (i - 1) / 2) * invQPochhammerZ (x * q) q i) =
      (qPochhammerInf q q * qPochhammerInf (x * z) q * qPochhammerInf (q / (x * z)) q) /
        (qPochhammerInf (x * q) q * qPochhammerInf (q / z) q) := by
  have hxq_div : x * q / (x * z) = q / z := by field_simp [hx0, hz0]
  have h := bilateral_euler_sum (b := x * q) (q := q) (z := x * z) hq hq0
    (mul_ne_zero hx0 hz0) (by rwa [hxq_div])
    (fun m ↦ by
      have heq : x * q * q ^ m = x * q ^ (m + 1) := by rw [pow_succ']; ring
      rw [heq]; exact hx m)
  simpa [hxq_div, neg_mul] using h

/-- Second circle specialization of the bilateral Euler sum, setting $b \mapsto y q$ and
$z \mapsto y q / z$: for $\lVert q \rVert < 1$, $q \ne 0$, $y \ne 0$, $z \ne 0$,
$\lVert z \rVert < 1$, and $y q^{m+1} \ne 1$ for all $m \in \mathbb{N}$,
$\sum_{j \in \mathbb{Z}} (-y q / z)^j q^{j(j-1)/2} \cdot \mathrm{invQPochhammerZ}(y q, q, j) =
\frac{(q, y q / z, z / y; q)_\infty}{(y q, z; q)_\infty}$. -/
theorem bilateral_euler_circle_two {y q z : 𝕜} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hy0 : y ≠ 0)
    (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hy : ∀ m : ℕ, y * q ^ (m + 1) ≠ 1) :
    (∑' j : ℤ, (-(y * q / z)) ^ j * q ^ (j * (j - 1) / 2) * invQPochhammerZ (y * q) q j) =
      (qPochhammerInf q q * qPochhammerInf (y * q / z) q * qPochhammerInf (z / y) q) /
        (qPochhammerInf (y * q) q * qPochhammerInf z q) := by
  have hyq_div : y * q / (y * q / z) = z := by field_simp [hy0, hq0, hz0]
  have hq_div : q / (y * q / z) = z / y := by field_simp [hy0, hq0, hz0]
  have hyqz0 : y * q / z ≠ 0 := div_ne_zero (mul_ne_zero hy0 hq0) hz0
  have h := bilateral_euler_sum (b := y * q) (q := q) (z := y * q / z) hq hq0
    hyqz0 (by rwa [hyq_div])
    (fun m ↦ by
      have heq : y * q * q ^ m = y * q ^ (m + 1) := by rw [pow_succ']; ring
      rw [heq]; exact hy m)
  simpa [hyq_div, hq_div] using h

end BilateralEuler

end Papers.arxiv_2510_17209
