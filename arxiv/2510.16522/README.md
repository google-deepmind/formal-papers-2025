# On the Density of Kravitz Sets (`arXiv:2510.16522`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the density of Kravitz sets* by Vsevolod Lev, Máté Matolcsi, Péter Pál Pach, and Dániel Varga.

## Formalization Notes

Two minor statement discrepancies were noted in the `2025-10-18` preprint (`main.tex`) during formalization:

1. **Lower-bound sharpness conjecture at `p = 2` (`main.tex:217`)**:
   The text conjectures that the construction `A = {1, ..., ⌊(p + 1) / 4⌋}` achieves `M_{1,1,2}(p) = ⌊(p + 1) / 4⌋` *"for all values of p"*, without explicitly adding `p > 2` (as done two lines below at `main.tex:219`). Over `𝔽_2`, `2A = {0}` and `A = {0}` has `A + A - 2A = {0} ≠ 𝔽_2`, so `M_{1,1,2}(2) ≥ 1 > 0 = ⌊(2 + 1) / 4⌋`.
   - **Formal counterexample**: `Papers.arxiv_2510_16522.erratum_sharp_conjecture_p_two` (`Papers/arxiv_2510_16522/Basic.lean`).
   - **Formalized statement**: `Papers.arxiv_2510_16522.extremalLowerSetSharpConjecture` restricts to `2 < p`.

2. **Density of the periodic composite-modulus construction (`main.tex:341`)**:
   In Section 3, after constructing a set of size `(q + 1) / 4` in `ℤ_q` (`q ≡ 3 (mod 4)`), the text writes that for any `m` with `q ∣ m` *"the density `(q + 1) / 4` can be achieved in `ℤ_m`"*, omitting the factor `q` from the denominator (`(q + 1) / 4` is the cardinality in `ℤ_q`, whereas its density in `ℤ_q` and in `ℤ_m` is `(q + 1) / (4q)`). In particular, for `q = 7` and `m = 21`, `(7 + 1) / 4 = 2 > 1 ≥ δ(A)` for every subset `A ⊆ ℤ_21`.
   - **Formal counterexample**: `Papers.arxiv_2510_16522.erratum_composite_density_counterexample` (`Papers/arxiv_2510_16522/Combinatorial.lean`).
   - **Formalized statement**: `Papers.arxiv_2510_16522.exists_avoidSet_of_dvd` establishes `density A = ((q : ℝ) + 1) / (4 * q)`.

## Source & Attribution

- **Title**: *On the density of Kravitz sets*
- **Author(s)**: Vsevolod Lev, Máté Matolcsi, Péter Pál Pach, Dániel Varga
- **Copyright**: Copyright © 2025 Vsevolod Lev, Máté Matolcsi, Péter Pál Pach, Dániel Varga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.16522 (`arXiv:2510.16522v1`, 2025-10-18 preprint); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable definitions, conjectures, lemmas, and theorems in the source archive (`main.tex` and `LP_appendix.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_16522` on canonical `Mathlib` carriers (`ZMod n`, `Finset (ZMod n)`, pointwise Finset operations, `ZMod.cauchy_davenport`, and `AddChar.zmod`). Two minor statement discrepancies in `main.tex:217` and `main.tex:341` are documented with formal counterexamples and amended statements in `## Formalization Notes`.

The paper's informal/computational remarks—specifically the exhaustive verification of $M_{1,1,2}(p) = \lfloor (p+1)/4 \rfloor$ for $p \le 149$, the computer-discovered 23-element witness set for $p = 151, d = 2$ in Figure 1 giving $|A| \le 39$, and the unproved historical $d = 2$ LP remarks for $p = 3r \pm 1$—are outside the formal proof obligations, though the LP framework in `LinearProgram.lean` applies to arbitrary witness tuples and the conditional $3/11$ implication from $\Delta_{42,0}([0,461]) = 126$ is formalized in `Combinatorial.lean`.

## Module Structure

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_16522/Basic.lean` | Section 1 | `density`, `kravitzSumset`, `linearCombSumset`, `PontiverosConjecture`, 6-coefficient refutation (`sixCoeff_sumset_eq_univ`), `maxAvoidCard`, `asymptoticAvoidDensity`, `extremalLowerSet` ($1/4$ lower bound), `extremalLowerSetSharpConjecture` (plus `erratum_sharp_conjecture_p_two`), and direct + Cauchy–Davenport $1/3$ upper bounds |
| `Papers/arxiv_2510_16522/LinearProgram.lean` | Section 2 & Appendix (`LP_appendix.tex`) | `signedSet`, `atomicCount`, `atomicDensity`, `aggregateCount`, `aggregateDensity`, LP constraints `(1)`–`(5)`, exact $22 \times 53$ LP table and dual certificate for $X = \{0,2,3,4,7,8,9,10\}$, `appendix_card_le`, `unit_mem_kravitzSumset_of_coprime_six`, composite coprime-to-6 generalization (`kravitzSumset_eq_univ_of_coprime_six`), Theorem 1 (`main_lp`), `m_{1,1,2} ≤ 2/7`, and refutation of Conjecture 1 via Theorem 1 |
| `Papers/arxiv_2510_16522/Combinatorial.lean` | Section 3 | `localMaxMod`, translation invariance, averaging bound, subset characterization, `localMaxInt`, integer-to-modular bridge, proof that $\Delta_{6,0}([0,41]) = 12$, Theorem 1 (`main_combinatorial`), conditional $3/11$ bound (`density_le_three_elevenths_of_localMaxInt_42`), and periodic composite-modulus construction (`exists_avoidSet_of_dvd`, plus `erratum_composite_density_counterexample`) |
| `Papers/arxiv_2510_16522/Fourier.lean` | Section 4 | `autocorr`, convolution identity (`autocorr_eq_conv`), nonnegative Fourier weights (`fourierWeight`), positive-definite cosine expansion (`autocorr_eq_cosine_sum`), and extended LP coupling (`fourier_lp_constraint`) |

## Main Declarations

- `Papers.arxiv_2510_16522.PontiverosConjecture` and `not_pontiverosConjecture_sixCoeff`, `not_pontiverosConjecture_of_main`: Pontiveros's conjecture and both refutations (explicit 6-coefficient set and via Theorem 1).
- `Papers.arxiv_2510_16522.appendix_card_le`: for every $n \ge 1$ and $A \subseteq \mathbb{Z}_n$ avoiding $6 \in A + A - 2A$, $7|A| \le 2n$.
- `Papers.arxiv_2510_16522.kravitzSumset_eq_univ_of_coprime_six`, `kravitzSumset_eq_univ_of_coprime_six_real`: composite-modulus generalization of Theorem 1 ($|A| > \frac{2}{7}n \implies A + A - 2A = \mathbb{Z}_n$ whenever $\gcd(n, 6) = 1$).
- `Papers.arxiv_2510_16522.main_lp`, `main_lp_real`, `main_combinatorial_gt_41`, `main_combinatorial`, `main_combinatorial_real`: Theorem 1 ($|A| > \frac{2}{7}p \implies A + A - 2A = \mathbb{F}_p$ for prime $p > 3$).
- `Papers.arxiv_2510_16522.quarter_le_asymptoticAvoidDensity`, `asymptoticAvoidDensity_le_third`, `asymptoticAvoidDensity_le_two_sevenths`: asymptotic bounds $1/4 \le m_{1,1,2} \le 2/7 \le 1/3$.
- `Papers.arxiv_2510_16522.localMaxInt_six_Icc_41`: $\Delta_{6,0}([0, 41]) = 12$.
- `Papers.arxiv_2510_16522.exists_avoidSet_of_dvd`: composite-modulus periodic sets of density $(q+1)/(4q)$ avoiding $A + A - 2A = \mathbb{Z}_m$ whenever $q \mid m$ and $q \equiv 3 \pmod 4$.
- `Papers.arxiv_2510_16522.autocorr_eq_cosine_sum`, `fourier_lp_constraint`: positive-definite cosine expansion of $\delta(A \cap (A - x))$ and coupling to $\overline{a}_X(\{i, j\})$.

## Related formalizations

- [https://github.com/danielvarga/kravitz_sets](https://github.com/danielvarga/kravitz_sets) — Independent Lean 4 formalization referencing arXiv:2510.16522.
