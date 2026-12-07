module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Resolvent Approach
   to Generalized Lambert Series and $q$-Series Identities", arXiv:2507.15160 (v2),
   https://arxiv.org/abs/2507.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15160.PartialTheta
public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.RamanujanPsi

import PaperLib.Analysis.QCalculus.QBinomial
import PaperLib.Analysis.QCalculus.QGauss
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# $q$-Series Preliminaries and Basic Hypergeometric Lambert Corollaries (Sections 2, 4–6)

This module formalizes the $q$-series preliminaries from Section 2 and the basic hypergeometric
Lambert corollaries from Sections 4–6 of Ronald Orozco López, *"A Resolvent Approach to
Generalized Lambert Series and $q$-Series Identities"* (`arXiv:2507.15160v2`), under standard
Lean axioms.

## Main declarations

* `qBinomial_eq_tsum`: Cauchy's $q$-binomial theorem.
* `qGauss_sum`: Heine's $q$-Gauss summation formula.
* `qPochhammer_eq_div_qPochhammerInf`, `qPochhammer_add_eq`, `qPochhammerInf_neg_pow_mul`:
  finite and infinite $q$-shifted factorial identities.
* `ramanujan_psi11`, `ramanujan_psi11_eq_tsum`: Ramanujan's ${}_1\psi_1$ bilateral summation
  formula.
* `genLambertSeries_cauchy`, `cauchy_genLambert`: Corollary 1 expressing the
  Cauchy generalized Lambert series in terms of ${}_2\phi_1$.
* `genLambertMehler_cauchy`, `cauchy_genLambertMehler`: Corollary 2
  expressing the Cauchy generalized Lambert–Mehler series as a ${}_2\phi_1$-series.
* `genLambertRogers_cauchy`, `cauchy_genLambertRogers`: Corollary 3
  expressing the Cauchy generalized Lambert–Rogers double series in terms of ${}_3\phi_2$.

## Source correspondence

* Section 2 (`main.tex:228–256`): Eq. (1) (`qBinomial_eq_tsum`), Eq. (2) (`qGauss_sum`),
  Eq. (3) (`qPochhammer_eq_div_qPochhammerInf`), Eq. (4) (`qPochhammer_add_eq`), Eq. (5)
  (`qPochhammerInf_neg_pow_mul`), and Eq. (8) (`ramanujan_psi11`, `ramanujan_psi11_eq_tsum`).
* Section 4 (`main.tex:479–503`): Corollary 1 (`genLambertSeries_cauchy`, `cauchy_genLambert`).
* Section 5 (`main.tex:559–588`): Corollary 2 (`genLambertMehler_cauchy`,
  `cauchy_genLambertMehler`).
* Section 6 (`main.tex:627–654`): Corollary 3 (`genLambertRogers_cauchy`,
  `cauchy_genLambertRogers`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15160

/-! ### Private $q$-Pochhammer ratio helpers -/

private lemma qPochhammerInf_ratio_shift (a : ℂ) {q u : ℂ} (hq : ‖q‖ < 1) (hu : ‖u‖ < 1)
    (hau : ∀ k : ℕ, a * u * q ^ k ≠ 1) (m : ℕ) :
    TauCeti.qPochhammerInf (a * (q ^ m * u)) q / TauCeti.qPochhammerInf (q ^ m * u) q =
      (TauCeti.qPochhammerInf (a * u) q / TauCeti.qPochhammerInf u q) *
        (TauCeti.qPochhammer u q m / TauCeti.qPochhammer (a * u) q m) := by
  have hu_inf : TauCeti.qPochhammerInf u q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hu
  have hau_inf : TauCeti.qPochhammerInf (a * u) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero hq hau
  have hfac_u := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq u m
  have hfac_au := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (a * u) m
  have hum : TauCeti.qPochhammer u q m ≠ 0 := left_ne_zero_of_mul (hfac_u ▸ hu_inf)
  have hu_tail : TauCeti.qPochhammerInf (u * q ^ m) q ≠ 0 :=
    right_ne_zero_of_mul (hfac_u ▸ hu_inf)
  have haum : TauCeti.qPochhammer (a * u) q m ≠ 0 := left_ne_zero_of_mul (hfac_au ▸ hau_inf)
  rw [show a * (q ^ m * u) = a * u * q ^ m by ring, show q ^ m * u = u * q ^ m by ring]
  rw [hfac_u, hfac_au]
  field_simp [hum, hu_tail, haum]

/-! ### Section 2: $q$-Series Preliminaries -/

/-- Cauchy's $q$-binomial theorem: for $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$,
$\frac{(a z; q)_\infty}{(z; q)_\infty} =
  \sum_{n=0}^{\infty} \frac{(a; q)_n}{(q; q)_n} z^n$. -/
theorem qBinomial_eq_tsum (a : ℂ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q =
      ∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n :=
  (QCalculus.tsum_qBinomial a hq hz).symm

/-- Heine's $q$-Gauss summation formula: for $\lVert q \rVert < 1$, $a \neq 0$, $b \neq 0$,
$\lVert c / (a b) \rVert < 1$, and $(c; q)_\infty \neq 0$,
${}_2\phi_1(a, b; c; q, c / (a b)) =
  \frac{(c / a; q)_\infty (c / b; q)_\infty}{(c; q)_\infty (c / (a b); q)_\infty}$. -/
theorem qGauss_sum {a b c q : ℂ} (hq : ‖q‖ < 1) (ha : a ≠ 0) (hb : b ≠ 0)
    (hcab : ‖c / (a * b)‖ < 1) (hc : TauCeti.qPochhammerInf c q ≠ 0) :
    QCalculus.phi21 a b c q (c / (a * b)) =
      TauCeti.qPochhammerInf (c / a) q * TauCeti.qPochhammerInf (c / b) q /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf (c / (a * b)) q) :=
  QCalculus.phi21_qGauss hq ha hb hcab hc

/-- Quotient representation of the finite $q$-shifted factorial: for $\lVert q \rVert < 1$ and
$(a q^n; q)_\infty \neq 0$,
$(a; q)_n = \frac{(a; q)_\infty}{(a q^n; q)_\infty}$. -/
theorem qPochhammer_eq_div_qPochhammerInf {a q : ℂ} {n : ℕ} (hq : ‖q‖ < 1)
    (haqn : TauCeti.qPochhammerInf (a * q ^ n) q ≠ 0) :
    TauCeti.qPochhammer a q n =
      TauCeti.qPochhammerInf a q / TauCeti.qPochhammerInf (a * q ^ n) q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n, mul_div_cancel_right₀ _ haqn]

/-- Addition identity for the finite $q$-shifted factorial:
$(a; q)_{n + k} = (a; q)_n (a q^n; q)_k$. -/
theorem qPochhammer_add_eq (a q : ℂ) (n k : ℕ) :
    TauCeti.qPochhammer a q (n + k) =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammer (a * q ^ n) q k :=
  TauCeti.qPochhammer_add a q n k

/-- Negative-power shift identity for the infinite $q$-shifted factorial: for $q \neq 0$,
$\lVert q \rVert < 1$, $a \neq 0$, and $n \in \mathbb{N}$,
$(q^{-n} a; q)_\infty = \frac{(-a)^n}{q^{\binom{n+1}{2}}} (q / a; q)_n (a; q)_\infty$. -/
theorem qPochhammerInf_neg_pow_mul {a q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha : a ≠ 0)
    (n : ℕ) :
    TauCeti.qPochhammerInf (q ^ (-(n : ℤ)) * a) q =
      ((-a) ^ n / q ^ ((n + 1).choose 2)) * TauCeti.qPochhammer (q / a) q n *
        TauCeti.qPochhammerInf a q := by
  rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq (q ^ (-(n : ℤ)) * a) n]
  have hmul : q ^ (-(n : ℤ)) * a * q ^ n = a := by
    calc q ^ (-(n : ℤ)) * a * q ^ n
        = a * (q ^ (-(n : ℤ)) * q ^ (n : ℤ)) := by rw [zpow_natCast]; ring
      _ = a * 1 := by rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
      _ = a := mul_one a
  have hinv : q ^ (-(n : ℤ)) * a = a * (q ^ n)⁻¹ := by
    rw [zpow_neg, zpow_natCast, mul_comm]
  rw [hmul, hinv, QCalculus.qPochhammer_mul_inv_pow_eq hq0 ha n]
  have hneg : (-a) ^ n = (-1 : ℂ) ^ n * a ^ n := by rw [← mul_pow, neg_one_mul]
  rw [hneg, div_eq_mul_inv]
  ring

/-- Ramanujan's ${}_1\psi_1$ bilateral summation formula: for $q \neq 0$, $\lVert q \rVert < 1$,
$a \neq 0$, $\lVert b / a \rVert < \lVert z \rVert < 1$, $(b; q)_\infty \neq 0$, and
$(q / a; q)_\infty \neq 0$,
${}_1\psi_1(a; b; q, z) =
  \frac{(a z; q)_\infty (b / a; q)_\infty (q / (a z); q)_\infty (q; q)_\infty}
    {(z; q)_\infty (b; q)_\infty (q / a; q)_\infty (b / (a z); q)_\infty}$. -/
theorem ramanujan_psi11 {a b q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b / a‖ < ‖z‖) (hz : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    QCalculus.psi11 a b q z =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b / a) q *
        TauCeti.qPochhammerInf (q / (a * z)) q * TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf b q *
          TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf (b / (a * z)) q) :=
  QCalculus.psi11_ramanujan hq0 hq ha0 hbz hz hb_inf hqa_inf

/-- Bilateral series form of Ramanujan's ${}_1\psi_1$ summation formula over $n \in \mathbb{Z}$. -/
theorem ramanujan_psi11_eq_tsum {a b q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (ha0 : a ≠ 0)
    (hbz : ‖b / a‖ < ‖z‖) (hz : ‖z‖ < 1) (hb_inf : TauCeti.qPochhammerInf b q ≠ 0)
    (hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0) :
    (∑' n : ℤ, QCalculus.qPochhammerZ a q n / QCalculus.qPochhammerZ b q n * z ^ n) =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b / a) q *
        TauCeti.qPochhammerInf (q / (a * z)) q * TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf b q *
          TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf (b / (a * z)) q) := by
  rw [← QCalculus.psi11_eq_tsum, ramanujan_psi11 hq0 hq ha0 hbz hz hb_inf hqa_inf]

/-! ### Section 4, Corollary 1: Cauchy formula and generalized Lambert series -/

/-- Corollary 1 (`genLambertSeries` form): evaluation of the generalized Lambert series with
Cauchy coefficients $\frac{(a; q)_n}{(q; q)_n}$ in terms of ${}_2\phi_1$. -/
theorem genLambertSeries_cauchy (a : ℂ) {x y z q : ℂ} (hy : ‖y‖ < ‖x‖) (hxz : ‖x * z‖ < 1)
    (hq : ‖q‖ < 1) (haxz : ∀ k : ℕ, a * (x * z) * q ^ k ≠ 1) :
    genLambertSeries (fun n ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n)
        x y z q =
      (TauCeti.qPochhammerInf (a * x * z) q / TauCeti.qPochhammerInf (x * z) q) *
        QCalculus.phi21 (x * z) q (a * x * z) q (y / x) := by
  have hgls := genLambertSeries_eq_tsum
    (fun n ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n)
    (fun w ↦ TauCeti.qPochhammerInf (a * w) q / TauCeti.qPochhammerInf w q)
    1 (fun _ hw ↦ QCalculus.hasSum_qBinomial a hq hw) hy hxz hq
  rw [hgls, QCalculus.phi21_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hratio := qPochhammerInf_ratio_shift a hq hxz haxz k
  have hqq : TauCeti.qPochhammer q q k ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  rw [show q ^ k * x * z = q ^ k * (x * z) by ring, hratio]
  rw [show a * (x * z) = a * x * z by ring]
  field_simp [hqq]

/-- Corollary 1: Cauchy's $q$-binomial generalized Lambert series identity:
$\sum_{n=0}^{\infty} \frac{(a; q)_n}{(q; q)_n} \frac{x^{n+1}}{x - q^n y} z^n =
  \frac{(a x z; q)_\infty}{(x z; q)_\infty}
    {}_2\phi_1(x z, q; a x z; q, y / x)$. -/
theorem cauchy_genLambert (a : ℂ) {x y z q : ℂ} (hy : ‖y‖ < ‖x‖) (hxz : ‖x * z‖ < 1)
    (hq : ‖q‖ < 1) (haxz : ∀ k : ℕ, a * (x * z) * q ^ k ≠ 1) :
    (∑' n : ℕ, (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        (x ^ (n + 1) / (x - q ^ n * y)) * z ^ n) =
      (TauCeti.qPochhammerInf (a * x * z) q / TauCeti.qPochhammerInf (x * z) q) *
        QCalculus.phi21 (x * z) q (a * x * z) q (y / x) :=
  genLambertSeries_cauchy a hy hxz hq haxz

/-! ### Section 5, Corollary 2: Cauchy formula and generalized Lambert–Mehler series -/

/-- Corollary 2 (`genLambertMehler` form): evaluation of the generalized Lambert–Mehler series
with Cauchy coefficients $\frac{(a; q)_n}{(q; q)_n}$ as a ${}_2\phi_1$-series. -/
theorem genLambertMehler_cauchy (a : ℂ) {x y z w t q : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖)
    (htxz : ‖t * x * z‖ < 1) (hq : ‖q‖ < 1)
    (hatxz : ∀ k : ℕ, a * (t * x * z) * q ^ k ≠ 1) :
    genLambertMehler (fun n ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n)
        x y z w t q =
      (TauCeti.qPochhammerInf (a * t * x * z) q / TauCeti.qPochhammerInf (t * x * z) q) *
        ∑' k : ℕ, (w / z) ^ k *
          (TauCeti.qPochhammer (t * x * z) q k / TauCeti.qPochhammer (a * t * x * z) q k) *
          QCalculus.phi21 (q ^ k * t * x * z) q (q ^ k * a * t * x * z) q (y / x) := by
  have hmeh := mehler_formula
    (fun n ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n)
    (fun u ↦ TauCeti.qPochhammerInf (a * u) q / TauCeti.qPochhammerInf u q)
    1 (fun _ hu ↦ QCalculus.hasSum_qBinomial a hq hu) hy hw htxz hq
  rw [hmeh, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [QCalculus.phi21_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  have hratio := qPochhammerInf_ratio_shift a hq htxz hatxz (k + l)
  have hqq : TauCeti.qPochhammer q q l ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq l
  rw [show q ^ (k + l) * t * x * z = q ^ (k + l) * (t * x * z) by ring, hratio]
  rw [show a * (t * x * z) = a * t * x * z by ring]
  rw [qPochhammer_add_eq (t * x * z) q k l, qPochhammer_add_eq (a * t * x * z) q k l]
  rw [show t * x * z * q ^ k = q ^ k * t * x * z by ring,
    show a * t * x * z * q ^ k = q ^ k * a * t * x * z by ring]
  field_simp [hqq]

/-- Corollary 2: Cauchy's $q$-binomial generalized Lambert–Mehler series identity:
$\sum_{n=0}^{\infty} \frac{(a; q)_n}{(q; q)_n} \frac{x^{n+1}}{x - q^n y}
    \frac{z^{n+1}}{z - q^n w} t^n =
  \frac{(a t x z; q)_\infty}{(t x z; q)_\infty} \sum_{k=0}^{\infty} \left(\frac{w}{z}\right)^k
    \frac{(t x z; q)_k}{(a t x z; q)_k}
    {}_2\phi_1(q^k t x z, q; q^k a t x z; q, y / x)$. -/
theorem cauchy_genLambertMehler (a : ℂ) {x y z w t q : ℂ} (hy : ‖y‖ < ‖x‖) (hw : ‖w‖ < ‖z‖)
    (htxz : ‖t * x * z‖ < 1) (hq : ‖q‖ < 1)
    (hatxz : ∀ k : ℕ, a * (t * x * z) * q ^ k ≠ 1) :
    (∑' n : ℕ, (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        (x ^ (n + 1) / (x - q ^ n * y)) * (z ^ (n + 1) / (z - q ^ n * w)) * t ^ n) =
      (TauCeti.qPochhammerInf (a * t * x * z) q / TauCeti.qPochhammerInf (t * x * z) q) *
        ∑' k : ℕ, (w / z) ^ k *
          (TauCeti.qPochhammer (t * x * z) q k / TauCeti.qPochhammer (a * t * x * z) q k) *
          QCalculus.phi21 (q ^ k * t * x * z) q (q ^ k * a * t * x * z) q (y / x) :=
  genLambertMehler_cauchy a hy hw htxz hq hatxz

/-! ### Section 6, Corollary 3: Cauchy formula and generalized Lambert–Rogers series -/

/-- Corollary 3 (`genLambertRogers` form): evaluation of the generalized Lambert–Rogers double
series with Cauchy coefficients $\frac{(a; q)_n}{(q; q)_n}$ and
$\frac{(b; q)_m}{(q; q)_m}$ in terms of ${}_3\phi_2$. -/
theorem genLambertRogers_cauchy (a b : ℂ) {x y t s q : ℂ} (hy : ‖y‖ < ‖x‖)
    (hxt : ‖x * t‖ < 1) (hsx : ‖s * x‖ < 1) (hq : ‖q‖ < 1)
    (hatx : ∀ k : ℕ, a * (t * x) * q ^ k ≠ 1) (hbsx : ∀ k : ℕ, b * (s * x) * q ^ k ≠ 1) :
    genLambertRogers (fun n ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n)
        (fun m ↦ TauCeti.qPochhammer b q m / TauCeti.qPochhammer q q m) x y t s q =
      (TauCeti.qPochhammerInf (a * t * x) q * TauCeti.qPochhammerInf (b * s * x) q) /
        (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q) *
        QCalculus.phi32 (t * x) (s * x) q (a * t * x) (b * s * x) q (y / x) := by
  have hrog := rogers_formula
    (fun n ↦ TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n)
    (fun m ↦ TauCeti.qPochhammer b q m / TauCeti.qPochhammer q q m)
    (fun u ↦ TauCeti.qPochhammerInf (a * u) q / TauCeti.qPochhammerInf u q)
    (fun v ↦ TauCeti.qPochhammerInf (b * v) q / TauCeti.qPochhammerInf v q)
    1 1 (fun _ hu ↦ QCalculus.hasSum_qBinomial a hq hu)
    (fun _ hv ↦ QCalculus.hasSum_qBinomial b hq hv) hy hxt hsx hq
  have htx : ‖t * x‖ < 1 := by rwa [mul_comm t x]
  rw [hrog, QCalculus.phi32_eq_tsum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hr1 := qPochhammerInf_ratio_shift a hq htx hatx k
  have hr2 := qPochhammerInf_ratio_shift b hq hsx hbsx k
  have hqq : TauCeti.qPochhammer q q k ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq k
  rw [show q ^ k * t * x = q ^ k * (t * x) by ring,
    show q ^ k * s * x = q ^ k * (s * x) by ring, hr1, hr2]
  rw [show a * (t * x) = a * t * x by ring, show b * (s * x) = b * s * x by ring]
  field_simp [hqq]

/-- Corollary 3: Cauchy's $q$-binomial generalized Lambert–Rogers double series identity:
$\sum_{n=0}^{\infty} \sum_{m=0}^{\infty} \frac{(a; q)_n}{(q; q)_n} \frac{(b; q)_m}{(q; q)_m}
    \frac{x^{n+m+1}}{x - q^{n+m} y} t^n s^m =
  \frac{(a t x; q)_\infty (b s x; q)_\infty}{(t x; q)_\infty (s x; q)_\infty}
    {}_3\phi_2(t x, s x, q; a t x, b s x; q, y / x)$. -/
theorem cauchy_genLambertRogers (a b : ℂ) {x y t s q : ℂ} (hy : ‖y‖ < ‖x‖)
    (hxt : ‖x * t‖ < 1) (hsx : ‖s * x‖ < 1) (hq : ‖q‖ < 1)
    (hatx : ∀ k : ℕ, a * (t * x) * q ^ k ≠ 1) (hbsx : ∀ k : ℕ, b * (s * x) * q ^ k ≠ 1) :
    (∑' n : ℕ, ∑' m : ℕ,
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
          (TauCeti.qPochhammer b q m / TauCeti.qPochhammer q q m) *
          (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) =
      (TauCeti.qPochhammerInf (a * t * x) q * TauCeti.qPochhammerInf (b * s * x) q) /
        (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q) *
        QCalculus.phi32 (t * x) (s * x) q (a * t * x) (b * s * x) q (y / x) :=
  genLambertRogers_cauchy a b hy hxt hsx hq hatx hbsx

end Papers.arxiv_2507_15160
