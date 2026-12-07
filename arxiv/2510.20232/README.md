# Formalization of `arXiv:2510.20232`: *$\alpha$-Monogeneity of Pure Number Fields: Criterion and Density*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In Section 1 (`revised_IJNT_2.tex`, line 84), the display definition of $\mathcal{M}_n^+(T)$ writes $T^n - m$ in the polynomial variable where $T$ also denotes the parameter upper bound; consistent with the abstract (line 52), line 74, Theorem 1.2 (line 100), Theorem 3.6 (line 537), and Corollary 3.9 (line 606), the defining polynomial is $X^n - m \in \mathbb{Q}[X]$ (`oneSidedCount (alphaMonogenicParamSet n) T`).
- Corollary 1.3 cites external density-zero results for pure cubics ($n = 3$) and higher-degree pure fields ($n \ge 4$); here all three parts are proved directly under standard Lean axioms via power-basis index congruences modulo ramified primes, Chebotarev's density theorem, and the prime-avoidance sieve.

## Source & Attribution

- **Title**: *$\alpha$-monogeneity of pure number fields: criterion and density*
- **Author(s)**: Khai-Hoan Nguyen-Dang, Nguyen Thai Hung (Thai-Hung Nguyen)
- **Copyright**: Copyright © 2026 Khai-Hoan Nguyen-Dang, Nguyen Thai Hung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.20232v3 (`arXiv:2510.20232v3`); DOI: https://doi.org/10.1142/S1793042126501228; *International Journal of Number Theory*, 2026 (`revised_IJNT_2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2510.20232.lean` and `Papers/arxiv-2510.20232/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint by translating and formalizing its definitions, propositions, lemmas, theorems, corollaries, and proofs in Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every compiled mathematical definition, lemma, proposition, theorem, corollary, and concrete example in `revised_IJNT_2.tex` (`arXiv:2510.20232v3`) is formalized inside `namespace Papers.arxiv_2510_20232` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero conditional hypotheses:

- **Section 2 — Criterion for $\alpha$-Monogenic Pure Fields (`Criterion.lean`)**: Pure number fields (`IsPureGenerator`, `IsPureNumberField`) and $\alpha$-monogeneity (`IsAlphaMonogenic` on `NumberField.RingOfIntegers`), Dedekind's index criterion (`dedekind_index_criterion`, `dvd_index_iff_exists_two_le_and_dvd`), the sublattice discriminant-index identity (`sublattice_discr_eq_index_sq_mul_discr`, `discr_pure_eq_index_sq_mul_discr`), localization of index primes to divisors of $mn$ (`prime_dvd_mul_of_dvd_index_pure`), $p$-adic valuation reduction from $m^{p^r} - m$ to $m^p - m$ (`emultiplicity_pow_prime_pow_sub_of_not_dvd`, `emultiplicity_pow_prime_pow_sub_of_emultiplicity_eq_one`), the local-global criterion $\mathbb{Z}[\alpha] = \mathcal{O}_K \iff m \text{ square-free} \land \forall p \mid n,\ \nu_p(m^p - m) = 1$ (`isAlphaMonogenic_iff_squarefree_and_emultiplicity_eq_one`), the exact prime support of $[\mathcal{O}_K : \mathbb{Z}[\alpha]]$ (`prime_support_index_eq`), explicit small-degree congruence criteria for $n \in \{2, 3, 4, 5, 6\}$ (`isAlphaMonogenic_two_iff`..`isAlphaMonogenic_six_iff`), and concrete witnesses ($\mathbb{Q}(\sqrt{-2})$, $\mathbb{Q}(\sqrt[3]{3})$, $\mathbb{Q}(\sqrt[5]{6})$, $\mathbb{Q}(\sqrt{5})$, $\mathbb{Q}(\sqrt[3]{10})$, $\mathbb{Q}(\sqrt[3]{12})$).
- **Section 3 — Natural Density, Arithmetic Progressions, and Local Obstructions (`SquarefreeAP.lean`, `LocalObstruction.lean`, `Density.lean`)**: Two-sided and one-sided parameter counting functions and natural/relative densities, $O_q(X^{1/2})$ asymptotics for squarefree integers in reduced arithmetic progressions (Lemma 3.1), uniform refinement by a new $p^2$-coordinate (Lemma 3.2), Hensel lifting and Teichmüller $(p-1)$-torsion structure of Frobenius fixed points modulo $p^2$ and $p^k$ (Lemma 3.3), one-prime relative densities $1/(p+1)$ and $p/(p+1)$ (Proposition 3.4), $O_n(X^{1/2})$ irreducibility complement bound (Lemma 3.5), global density $\delta_n = \frac{6}{\pi^2}\prod_{p \mid n}\frac{p}{p+1}$, radical invariance, and $O_n(X^{1/2})$ interval counts (Theorem 3.6, Theorem 1.1, Corollary 3.9), degree-specific values and divisibility monotonicity (Example 3.7, Example 3.14), arithmetic-progression densities and automatic local-condition progressions modulo $\prod_{p \mid n} p^2$ (Corollary 3.10, Example 3.11, Corollary 3.12), independence of local obstruction patterns (Proposition 3.15), and mod-$p$ conditional relative densities (Proposition 3.16).
- **Section 1 — Comparison with Genuine Field Monogeneity (`SublatticeCongruence.lean`, `PrimeAvoidanceSieve.lean`, `MonogenicSieve.lean`, `Comparison.lean`)**: Proves Corollary 1.3 (1), (2), and (3) directly under standard Lean axioms: for $n = 2$ via explicit integral bases of quadratic fields (`isMonogenic_of_isPureGenerator_two`, `pureComparison_two`), and for all $n \ge 3$ by combining transition-matrix power-residue congruences modulo ramified primes $q \mid m$ (`exists_modEq_pow_of_isPureGenerator_of_isMonogenic`) with Kummer/cyclotomic Chebotarev prime sets (`TauCeti.NumberTheory.Chebotarev.Density.Chebotarev`) and the prime-avoidance sieve (`PaperLib.NumberTheory.Sieve.PrimeAvoidance`) to establish density zero of the exceptional squarefree parameter set (`hasRelOneSidedDensity_pureExceptionalSet_three_zero`, `hasRelOneSidedDensity_pureExceptionalSet_ge_four_zero`, `hasOneSidedDensity_squarefreeMonogenicParamSet`).
- **Sections 1 & 3 — Discriminant-Ordered Field Counts (`DiscriminantCount.lean`)**: Defines isomorphism classes of number fields modulo `RingEquiv` (`NumberFieldIsoClass`, with universe-polymorphic realizability `exists_algebraicNumberField_ringEquiv`) and proves $N_n(Y) = \delta_n X + O_n(X^{1/2})$ ($n$ odd) and $2\delta_n X + O_n(X^{1/2})$ ($n$ even) for $X = (Y / n^n)^{1/(n-1)}$ (Theorem 1.4, Theorem 3.13).

## Module Mapping

| Source Section (`revised_IJNT_2.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §1 (Theorem 1.2) & §2 (Theorems 2.3–2.4, Lemmas 2.5–2.6, Theorem 2.7, Corollaries 2.8–2.9) | Pure generators, $\alpha$-monogeneity, Dedekind's index criterion, discriminant-index formula, prime support, valuation reduction, main criterion, small degrees & witnesses | [`Criterion.lean`](Papers/arxiv_2510_20232/Criterion.lean) |
| §3 preliminaries & Lemma 3.1 | Two-sided/one-sided counts & natural/relative densities, Möbius sieve & $O_q(X^{1/2})$ squarefree AP asymptotics | [`SquarefreeAP.lean`](Papers/arxiv_2510_20232/SquarefreeAP.lean) |
| §3 (Lemmas 3.2–3.3, Proposition 3.4, Lemma 3.5) | New $p^2$-coordinate uniformity, Hensel/Teichmüller Frobenius fixed points, one-prime local densities, $O_n(X^{1/2})$ irreducibility density | [`LocalObstruction.lean`](Papers/arxiv_2510_20232/LocalObstruction.lean) |
| §1 (Theorem 1.1) & §3 (Theorem 3.6, Example 3.7, Remark 3.8, Corollaries 3.9–3.10, Example 3.11, Corollary 3.12, Example 3.14, Propositions 3.15–3.16) | Global density $\delta_n$, interval counts, arithmetic progressions, forcing progressions, local obstruction independence & mod-$p$ conditional densities | [`Density.lean`](Papers/arxiv_2510_20232/Density.lean) |
| §1 (Corollary 1.3 — index & congruence step) | Index coprimality $\gcd(I, |m|) = 1$, $I^2 \mid n^n$, and power-basis transition congruence $\pm I^{M-1} \equiv c_1^M \pmod q$ | [`SublatticeCongruence.lean`](Papers/arxiv_2510_20232/SublatticeCongruence.lean) |
| §1 (Corollary 1.3 — Kummer & sieve bridge) | Dirichlet-density to prime-avoidance density-zero bridge, prime-power obstruction reduction & Frobenius-Kummer congruences | [`PrimeAvoidanceSieve.lean`](Papers/arxiv_2510_20232/PrimeAvoidanceSieve.lean) |
| §1 (Corollary 1.3 — Chebotarev sieve) | Non-cyclotomic Kummer obstructions (odd prime, quadratic, quartic) and density zero of `monogenicObstructionParamSet n I` | [`MonogenicSieve.lean`](Papers/arxiv_2510_20232/MonogenicSieve.lean) |
| §1 (Corollary 1.3 (1)–(3)) | Degree-2 monogenicity vs. $m \not\equiv 1 \pmod 4$, relative density zero of `pureExceptionalSet n` ($n = 3$ and $n \ge 4$), and density $\delta_n$ of `squarefreeMonogenicParamSet n` | [`Comparison.lean`](Papers/arxiv_2510_20232/Comparison.lean) |
| §1 (Theorem 1.4) & §3 (Theorem 3.13) | Number field isomorphism classes (`NumberFieldIsoClass`) and discriminant-ordered asymptotics $N_n(Y)$ for odd and even $n$ | [`DiscriminantCount.lean`](Papers/arxiv_2510_20232/DiscriminantCount.lean) |
| Umbrella re-export | Re-exports all nine modules inside `namespace Papers.arxiv_2510_20232` | [`Papers/arxiv-2510.20232.lean`](Papers/arxiv_2510_20232/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2510_20232'
lake exe axioms --module 'Papers.arxiv_2510_20232'
```
