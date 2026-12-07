# Formalization of `arXiv:2503.12583`: $k$-Tuple $\ell$-Regular Partitions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bishnu Paudel, James A. Sellers, and Haiyang Wang, *Extending recent work of Nath, Saikia, and Sarma on $k$-tuple $\ell$-regular partitions*, INTEGERS 26 (2026), Article A4 (`arXiv:2503.12583`, source file `k_tuples_l_regular.tex`).

## Scope

Every compiled definition, $q$-series identity, intermediate lemma, theorem, and corollary in Sections 1–3, together with the proved $\alpha = 0$ corollary in Section 4 (`Closing Thoughts`), is formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or hypothesis placeholders.

In Section 4 (`Closing Thoughts`), the authors also record numerical computations suggesting further congruences modulo $32$ for $T_2(25n + r)$ and $T_2(49n + r)$, as well as $T_2(7n + 6) \equiv 0 \pmod{2^9}$ with finitely many exceptions, posed explicitly as open questions for future study rather than proved theorems; those speculative questions are not claimed as proved results.

## Formalization Notes

None.

All compiled definitions, lemmas, propositions, theorems, corollaries, and numbered equations in `k_tuples_l_regular.tex` (Bishnu Paudel, James A. Sellers, Haiyang Wang, *Extending recent work of Nath, Saikia, and Sarma on $k$-tuple $\ell$-regular partitions*, INTEGERS 26 (2026), Article A4, `arXiv:2503.12583`) are mathematically sound as stated and formalized unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Extending recent work of Nath, Saikia, and Sarma on $k$-tuple $\ell$-regular partitions*
- **Author(s)**: Bishnu Paudel, James A. Sellers, Haiyang Wang
- **Copyright**: Copyright © 2025 Bishnu Paudel, James A. Sellers, Haiyang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12583 (`arXiv:2503.12583v1`); INTEGERS 26 (2026), Article A4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [`Papers.arxiv_2503_12583`](Papers/arxiv_2503_12583/): root paper module re-exporting all three submodules.
- [`Papers.arxiv_2503_12583.Defs`](Papers/arxiv_2503_12583/Defs.lean): `RegularTuplePartition` ($k$-tuple $\ell$-regular partitions), canonical equivalence with `Combinatorics.ColoredPartition`, `regularTupleCount` ($T_{\ell,k}(n)$), `triRegularCount` ($T_\ell(n)$), formal generating series `fSeries`, `regularTupleSeries`, and `triRegularSeries`, generating function identities $\sum_{n \ge 0} T_{\ell,k}(n) q^n = f_\ell^k / f_1^k$ and $\sum_{n \ge 0} T_\ell(n) q^n = f_\ell^3 / f_1^3$, and concrete partition witnesses.
- [`Papers.arxiv_2503_12583.QSeriesLemmas`](Papers/arxiv_2503_12583/QSeriesLemmas.lean): Section 2 prerequisites — Euler's pentagonal series, Jacobi's cube identity, Euler's fifth-power identity (via `PaperLib.NumberTheory.QSeries.QuintupleSeries`), the signed pentagonal product $(-q; -q)_\infty = f_2^3 / (f_1 f_4)$, Gauss's identity $f_1^2 / f_2 = 1 + 2 \sum_{n \ge 1} (-1)^n q^{n^2}$ and its $q \mapsto q^2$ dilation, prime-power Freshman's Dream congruences, arithmetic-progression congruences $p^{\alpha - s + 1} \mid T_{\ell, p^\alpha m}(p^s n + r)$ and $p \mid T_{\ell, p}(p n + r)$, and the parity characterization of $T_2(n)$.
- [`Papers.arxiv_2503_12583.Congruences`](Papers/arxiv_2503_12583/Congruences.lean): Section 3 modulo-$8$ generating-function reductions, $p$-adic valuation parity for $x^2 + y^2$ ($p \equiv 3 \pmod 4$) and $x^2 + 2y^2$ ($p \equiv 5, 7 \pmod 8$), the main congruence families modulo $8$ and $24$ for primes $p \equiv 3, 5, 7 \pmod 8$, unconditional proofs of the Nath–Saikia–Sarma congruences modulo $24$ and $6$, confirmation and generalization of the Nath–Saikia–Sarma conjecture ($6 \mid T_2(9t^2 n + 9t^2 j / p + (57 t^2 - 1)/8)$), the $9 p^{2\alpha+1} n + (9 p^{2\alpha+2} - 1)/8$ corollary modulo $24$, the Section 4 $\alpha = 0$ congruence modulo $8$, and concrete divisibility witnesses.

## Supporting Library Contributions

- [`PaperLib.NumberTheory.QSeries.QuintupleSeries`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/QSeries/QuintupleSeries.lean): formal Watson quintuple product identity, Euler's fifth-power identity (`PowerSeries.pentagonalSeries_pow_five_eq_expand_two_sq_mul_quinticThetaSeries`), signed pentagonal and Gauss theta identities, and prime-power Freshman's Dream congruences for `PowerSeries.pentagonalSeries`.
