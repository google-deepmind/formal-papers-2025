# On the arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors:** Mohammed L. Nadji, Moussa Ahmia
* **Source:** [`arXiv:2506.07704v2`](https://arxiv.org/abs/2506.07704v2) (*UPB Scientific Bulletin, Series A: Applied Mathematics and Physics*, 2026)
* **License:** [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
* **Axiom footprint:** All theorems are proven under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Denominator base in Lemma 2.2 (Section 2)

* **Source location:** `arXiv:2506.07704v2`, Section 2, Lemma 2.2 (`4-regular_and_9-distinct.tex`).
* **Discrepancy:** The auxiliary product $a$ in Ramanujan's $5$-dissection $f_1 = f_{25}(a - q - q^2/a)$ is typeset with denominator base $q^{20}$,
  $$a := (q^{10}, q^{15}; q^{25})_\infty / (q^{10}, q^5; q^{20})_\infty,$$
  whereas the classical Rogers–Ramanujan product has denominator base $q^{25}$,
  $$a = (q^{10}, q^{15}; q^{25})_\infty / (q^5, q^{20}; q^{25})_\infty.$$
  With the printed base $q^{20}$, the $q^{10}$ coefficient of $f_{25}(a - q - q^2/a)$ equals $1$, whereas the $q^{10}$ coefficient of $f_1 = (q; q)_\infty$ is $0$.
* **Lean counterexample:** `Papers.arxiv_2506_07704.misprinted_lemma2_counterexample` in [`FiveDissection.lean`](Papers/arxiv_2506_07704/FiveDissection.lean).
* **Repaired formalization:** `Papers.arxiv_2506_07704.rogersRamanujanFiveInv` and `Papers.arxiv_2506_07704.eulerProd_one_five_dissection` in [`FiveDissection.lean`](Papers/arxiv_2506_07704/FiveDissection.lean), using the base-$q^{25}$ denominator $(q^5, q^{20}; q^{25})_\infty$.

## Source & Attribution

- **Title**: *On the arithmetic properties of partitions into parts simultaneously $4$-regular and $9$-distinct*
- **Author(s)**: Mohammed L. Nadji, Moussa Ahmia
- **Copyright**: Copyright © 2025–2026 Mohammed L. Nadji, Moussa Ahmia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07704v2 (`arXiv:2506.07704v2`); UPB Scientific Bulletin, Series A: Applied Mathematics and Physics, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, preliminary theta-function and $q$-product dissection lemmas, and main arithmetic congruence theorems (Sections 1–6) of `arXiv:2506.07704v2` in Lean 4, built directly on Mathlib's `Nat.Partition` and `PowerSeries` APIs and the repository's $q$-series modules (`PaperLib.NumberTheory.QSeries.{JacobiTripleProduct,RamanujanTheta,TwoDissection}`).

## Source-to-Module Map

| Source Location | Paper Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1, eq. (1) | $\ell$-regular $b_\ell(n)$, $t$-distinct $p_t(n)$, $\mathrm{RD}^{(\ell,t)}(n)$, $\sum_{n \ge 0} \mathrm{RD}^{(\ell,t)}(n) q^n = \frac{f_t f_\ell}{f_1 f_{\ell t}}$, and $\mathrm{RD}^{(4,9)}(6) = 9$ | [`Partitions.lean`](Papers/arxiv_2506_07704/Partitions.lean) | `eulerProd`, `regPartitions`, `numRegPartitions`, `distinctPartitions`, `numDistinctPartitions`, `regDistinctPartitions`, `rd`, `powerSeriesMk_rd_mul_eulerProd`, `powerSeriesMk_rd_eq`, `rd_four_nine_six` |
| Section 1, Lemma 1.1 | Seven preliminary congruences modulo $2, 3, 4, 6, 12$ for $\mathrm{RD}^{(4,9)}(4n+3)$, $\mathrm{RD}^{(4,9)}(6n+r)$ ($r \in \{2,3,4,5,7\}$), and $\mathrm{RD}^{(4,9)}(8n+5)$ | [`Dissections.lean`](Papers/arxiv_2506_07704/Dissections.lean) | `rd_four_nine_four_add_three_mod_three`, `rd_four_nine_six_add_two_mod_two`, `rd_four_nine_six_add_three_mod_three`, `rd_four_nine_six_add_four_mod_four`, `rd_four_nine_six_add_five_mod_six`, `rd_four_nine_six_add_seven_mod_twelve`, `rd_four_nine_eight_add_five_mod_six` |
| Section 2, eqs. (18.1)–(18.3) | Ramanujan's general theta function $f(a,b)$, triple product, $\psi(q)$, and $f(-q)$ | [`ThetaSeries.lean`](Papers/arxiv_2506_07704/ThetaSeries.lean) | `ramanujanF`, `ramanujanF_eq_tsum`, `ramanujanF_eq_tprod`, `ramanujanPsi_eq_ramanujanF`, `eulerProd_one_eq_ramanujanF`, `entry29_f_one_five_identity` |
| Section 2, Lemma 2.1 | $2$-dissections of $f_3^2 / f_1^2$ and $f_3^3 / f_1$ | [`TwoDissections.lean`](Papers/arxiv_2506_07704/TwoDissections.lean) | `eulerProd_three_sq_mul_inv_sq_two_dissection`, `eulerProd_three_cube_mul_inv_two_dissection` |
| Section 2, Lemma 2.2 | Ramanujan's $5$-dissection $f_1 = f_{25}(a - q - q^2 / a)$ | [`FiveDissection.lean`](Papers/arxiv_2506_07704/FiveDissection.lean) | `rogersRamanujanFiveInv`, `eulerProd_one_five_dissection`, `misprinted_lemma2_counterexample` |
| Section 2, Lemmas 2.3–2.5 | Cui–Gu prime $p$-dissections of $\psi(q)$ and $f_1$, and $f_{pm}^{p^{k-1}} \equiv f_m^{p^k} \pmod{p^k}$ | [`PrimeDissections.lean`](Papers/arxiv_2506_07704/PrimeDissections.lean) | `tri_not_modEq_prime`, `ramanujanPsi_prime_dissection`, `pmPrimeShift`, `pentagonalSeries_prime_dissection`, `eulerProd_prime_pow_modEq`, `eulerProd_prime_pow_zmod` |
| Section 2, Lemma 2.6 | Generating function dissections for $\mathrm{RD}^{(4,9)}(2n)$, $\mathrm{RD}^{(4,9)}(6n+2)$, $\mathrm{RD}^{(4,9)}(6n+4)$, and $\mathrm{RD}^{(4,9)}(6n+5)$ | [`ThreeDissections.lean`](Papers/arxiv_2506_07704/ThreeDissections.lean), [`Dissections.lean`](Papers/arxiv_2506_07704/Dissections.lean) | `ramanujanPsi_three_dissection_int`, `eulerProd_one_sq_mul_inv_two_three_dissection`, `eulerProd_two_mul_inv_one_sq_three_dissection`, `rd_four_nine_even_gf`, `rd_four_nine_six_add_two_gf`, `rd_four_nine_six_add_four_gf`, `rd_four_nine_six_add_five_gf` |
| Section 3, Theorem 3.1 | For any prime $p \equiv 3 \pmod{4}$, $\alpha \ge 0$, $n \ge 0$, $1 \le i \le p - 1$, $\mathrm{RD}^{(4,9)}(12p^{2\alpha+1}(pn+i) + p^{2\alpha+2} + 1) \equiv 0 \pmod{4}$ | [`CongruencesMod4And6.lean`](Papers/arxiv_2506_07704/CongruencesMod4And6.lean) | `rd_four_nine_mod_four_family` |
| Section 4, Theorem 4.1 | For all $\alpha \ge 0$, $n \ge 0$, $1 \le i \le 4$, $\mathrm{RD}^{(4,9)}(6 \cdot 5^{2\alpha+2} n + 6 \cdot 5^{2\alpha+1} i + 5^{2\alpha+2} + 1) \equiv 0 \pmod{6}$ | [`CongruencesMod4And6.lean`](Papers/arxiv_2506_07704/CongruencesMod4And6.lean) | `rd_four_nine_mod_six_family` |
| Section 5, Theorem 5.1 | For any prime $p \equiv 5 \pmod{6}$, $\alpha \ge 0$, $n \ge 0$, $1 \le i \le p - 1$, $\mathrm{RD}^{(4,9)}(6p^{2\alpha+1}(pn+i) + 3p^{2\alpha+2} + 1) \equiv 0 \pmod{12}$ | [`CongruencesMod12And24.lean`](Papers/arxiv_2506_07704/CongruencesMod12And24.lean) | `rd_four_nine_mod_twelve_family` |
| Section 6, Theorem 6.1 | For all $n \ge 0$, $\mathrm{RD}^{(4,9)}(24n+23) \equiv 0 \pmod{24}$, $\mathrm{RD}^{(4,9)}(48n+29) \equiv 0 \pmod{24}$, and $\mathrm{RD}^{(4,9)}(96n+89) \equiv 0 \pmod{24}$ | [`CongruencesMod12And24.lean`](Papers/arxiv_2506_07704/CongruencesMod12And24.lean) | `rd_four_nine_twenty_four_add_twenty_three_mod_twenty_four`, `rd_four_nine_forty_eight_add_twenty_nine_mod_twenty_four`, `rd_four_nine_ninety_six_add_eighty_nine_mod_twenty_four` |
