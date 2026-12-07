# Discrete Boltzmann Distributions via Multisets and Their Coefficients (`arXiv:2507.05719`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Bart Jacobs, *Discrete Boltzmann distributions via multisets and their coefficients* (`arXiv:2507.05719v1`, submitted 2025-07-08, `boltzmann-coefficients.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None of the main theorems collapse or fail across their intended domain; all formalizable results hold cleanly. Two minor statement discrepancies in Proposition 2 (`boltzmann-coefficients.tex`, `arXiv:2507.05719v1`, 2025-07-08) require explicit index bounds, and two channel constructions in Subsection 8.2 require totalization on boundary/out-of-support inputs, as documented below.

### Statement Adjustments and Channel Totalizations

1. **Lower bound `K ≥ 1` and coordinate index bound `n < K` in Proposition 2 (`boltzmann-coefficients.tex:2077–2104`)**
   - **Location**: `boltzmann-coefficients.tex`, lines 2077–2104 (Proposition 2, `arXiv:2507.05719v1`, 2025-07-08).
   - **Note**: Proposition 2 begins with "let $N \geq 1$ and $K \geq 0$ with $0 \leq i \leq (N - 1) \cdot K$", whereas Definition 5 (line 1742) requires $N, K \geq 1$ so that $\mathrm{BoN}[N, K](i)$ normalizes over $K$ particles (`flrn` is undefined on the empty multiset of size $0$, division by $K = 0$ occurs in Equation (17), and $K - 1$ appears in the $N$-nomial formula of Proposition 2, item 1). In item 2 (lines 2096–2097), the projection $\pi_n \colon \mathbf{N}^K \to \mathbf{N}$ is quantified over "any $0 \leq n < N$" instead of $0 \leq n < K$: sequences in $\mathbf{N}^K$ have length $K$, so for $K < N$ an index $n \in \{K, \dots, N - 1\}$ is out of range for $\mathbf{N}^K$ (and when $K = 0$, $\mathbf{N}^0$ has no $n$-th coordinate at all).
   - **Lean verification**: The explicit counterexample (`Papers.arxiv_2507_05719.boltzmannNumAltProp_counterexample_k_zero_and_out_of_range` in [`Papers/arxiv_2507_05719/BoltzmannDist.lean`](Papers/arxiv_2507_05719/BoltzmannDist.lean)) proves that at $N = 2, K = 0, i = 0$ every multiset has zero counts (so the Equation (17) numerator sum vanishes at every level and cannot be normalized to a distribution summing to $1$), `Fin 0` is empty, and at $N = 3, K = 2$ the coordinate $n = 2$ satisfies $n < N$ yet $\neg(n < K)$. The amended statements (`Papers.arxiv_2507_05719.boltzmannNum_apply_eq_nnomial_div` and `Papers.arxiv_2507_05719.boltzmannNum_eq_map_proj_uniform`) require `1 ≤ K` and `k : Fin K`.

2. **Totalization of `upgradeChannel` and `shiftChannel` on boundary states (`Papers/arxiv_2507_05719/ShiftChannel.lean`)**
   - **Location**: Subsection 8.2 (`boltzmann-coefficients.tex`).
   - **Note**: In the upgrade step of the shift Markov chain, the denominator $K - \chi(N - 1)$ vanishes if all $K$ particles occupy the top energy level $N - 1$. In the formalization, `upgradeChannel` and `shiftChannel` totalize on boundary states where no particle can be upgraded (or downgraded) by remaining at the current state, yielding total channels `Sym (Fin N) K → PMF (Sym (Fin N) K)`. On every intermediate state obtained by downgrading a particle from level $j > 0$, at least one particle lies strictly below $N - 1$, so `shiftChannel_detailed_balance` and `shiftChannel_stationary` are unaffected.

3. **Totalization of Bayesian inversion `flrnDagger` off the support of `boltzmannNum` (`Papers/arxiv_2507_05719/BayesianShift.lean`)**
   - **Location**: Subsection 8.2 (`boltzmann-coefficients.tex`).
   - **Note**: For $0 \leq j < N$, the displayed denominator $\sum_{\psi \in \mathcal{M}[K,i](\mathbf{N})} \mathrm{coef}(\psi) \cdot \psi(j)$ in $\mathrm{Flrn}^\dagger(j)$ vanishes when $j$ lies outside the support of `boltzmannNum hN hK hi` (for example when $j > i$ or $i - j > (N - 1) \cdot (K - 1)$). In the formalization, `flrnDagger` falls back to `boltzmannMlt hN hi` off `(boltzmannNum hN hK hi).support`, keeping `flrnDagger` a total channel `Fin N → PMF (Sym (Fin N) K)` while preserving `(boltzmannNum hN hK hi).bind (flrnDagger hN hK hi) = boltzmannMlt hN hi`.

### Minor Typographical Notes (Statements Unaffected)

For traceability, the compiled source also contains minor printed slips that do not invalidate any theorem statement:

- Line 582 (Section 2): the binomial denominator is printed as $(n - i)! \cdot i$ instead of $(n - i)! \cdot i!$.
- Line 1140 (Lemma 4, item 2): the displayed equivalence writes $\mathrm{Rev}_{K}(\varphi)$ instead of $\mathrm{Rev}_{N-1}(\varphi)$.
- Lines 1518 and 1527 (Example 1): the text writes $\mathcal{M}[3](\mathbf{4})$ instead of $\mathcal{M}[4](\mathbf{4})$ (since $K = 4$ and $i = 3$), and the table header writes `0, ..., 4` instead of `0, ..., 3`.
- Line 1660 (Lemma 5, item 1 proof): writes $\mathrm{rev}_{K}$ once in place of $\mathrm{rev}_{N-1}$.
- Line 1850 (Example 2): the expanded distribution includes an extraneous $+ \frac{0}{4 \cdot 20}|4\rangle$ term outside $\mathbf{4} = \{0, 1, 2, 3\}$.
- Lines 2300 and 2336 (Theorem 2, item 1 proof): writes $0 \leq i \leq n$ in the $K = 1$ base case and $\sum_{1 \leq i < n} \left(\!\binom{K+1}{i}\!\right)$ in the inductive step rather than $0 \leq i < n$.
- Line 2360 (Theorem 2, item 2 proof): writes $(i - 1)!$ in the factorial expansion without separating the $i = 0$ boundary case (Theorem 2 holds verbatim at $i = 0$ as well).
- Lines 2413 and 2429 (Definition 6 display and Example 3): line 2413 writes $C_N(K - 1, E - j)/C_N(K, E)$ where $N = E + 1$, and line 2429 writes "Boltzmann-on-integers".
- Lines 2553, 2560, and 2653 (Proposition 3 proof): lowercase $e$ is occasionally printed for $E$, and line 2619 uses $(E - 2)!$ assuming $E \geq 2$ in the proof (the stated variance formula holds for all $E \geq 1$ and $K \geq 2$, proved in `Papers.arxiv_2507_05719.boltzmannEne_var`).
- Lines 2785–2787 and 2806 (Subsection 8.1): print index $i$ in place of $j$ inside $\sum_{0 \leq j \leq E}$; also $b = -\ln(s)$ implicitly requires $s > 0$.
- Line 3183 (Subsection 8.3): requires $\mathbf{1} \leq \psi$ for multichoose multiset coefficients and $\mathrm{pl}[K](\psi)$, whereas the Vandermonde identity and $\mathrm{Flrn}_*(\mathrm{pl}[K](\psi)) = \mathrm{Flrn}(\psi)$ hold for any $\psi$ of size $L \geq 1$.
- Lines 3250–3302 (Subsection 8.3): shifts notation from $\psi \in \mathcal{M}[K](X)$ and $C_N(K, i)$ in the Vandermonde display to $\psi \in \mathcal{M}[L](X)$ and $C_N(L, i)$ in the nomial distribution display.
- Line 3357 (Subsection 8.3): the summation subscript for $\mathrm{BoMM}[N, \psi](i)$ prints $\mathrm{sum}(\varphi_1) + \cdots + \mathrm{sum}(\varphi_L) = E$ instead of $= i$.

## Source & Attribution

- **Title**: Discrete Boltzmann distributions via multisets and their coefficients
- **Author**: Bart Jacobs
- **Copyright**: Copyright © 2025 Bart Jacobs (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: [arXiv:2507.05719](https://arxiv.org/abs/2507.05719) (`arXiv:2507.05719v1`, 2025-07-08; arXiv math.PR)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source material and adapted work are provided as-is and without warranties of any kind, to the extent provided in Section 5 of CC BY 4.0 ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (including all `.lean` modules under `Papers/arxiv_2507_05719/`, [`Papers/arxiv_2507_05719.lean`](Papers/arxiv_2507_05719/), this `README.md`) is an AI-generated adaptation that translates the mathematical definitions, examples, propositions, theorems, and proofs of `boltzmann-coefficients.tex` into Lean 4. No endorsement by or affiliation with the original author or copyright holder is implied.

## Formalization Scope and Module Structure

- **Umbrella module**: [`Papers/arxiv_2507_05719.lean`](Papers/arxiv_2507_05719/) (`Papers.arxiv_2507_05719`, all declarations in `namespace Papers.arxiv_2507_05719`).
- **Axioms and completeness**: Every declaration across all twelve modules is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry`s. All formalizable compiled definitions, lemmas, propositions, theorems, concrete physics/urn examples, and Appendix A (Table BD-1) calculations before `\end{document}` are covered on canonical `PMF`, `Sym`, `Nat.multichoose`, `Multiset.countPerms`, `PMF.uniformFintype`, and `InformationTheory.pmfShannonEntropyReal` carriers; the purely visual bar-chart illustrations in Figures 1–3 are outside the scope of formal proof.

| Module | Source section (`boltzmann-coefficients.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`Multichoose.lean`](Papers/arxiv_2507_05719/Multichoose.lean) | Section 2 (Lemma 1) | `multichoose_eq_factorial_div`, `multichoose_pos`, `mul_multichoose_comm`, `multichoose_succ_mul`, `sum_range_multichoose_eq`, `sum_range_multichoose_mul`, `sum_range_multichoose_mul_sq`, `sum_range_multichoose_mul_sq_of_two_le` |
| [`NnomialSeq.lean`](Papers/arxiv_2507_05719/NnomialSeq.lean) | Section 3 (Definition 1, Lemma 2, Remark 1) | `seqSum`, `seqsWithSum`, `nnomial`, `nnomial_two_left`, `nnomial_succ`, `card_seqsWithSum_proj_eq`, `nnomial_three_four_examples`, `nnomial_four_three_examples`, `sum_nnomial_eq_pow`, `nnomial_add_eq_sum_antidiagonal`, `nnomial_add`, `nnomialRec`, `nnomialRec_eq_nnomial` |
| [`NnomialMultiset.lean`](Papers/arxiv_2507_05719/NnomialMultiset.lean) | Section 4 (Definition 2, Lemmas 3–4, Proposition 1, Theorem 1) | `multisetSum`, `multisetsWithSum`, `acc`, `multisetCoef`, `card_sym_eq_multichoose_card`, `card_acc_fiber`, `sum_multisetCoef`, `sum_pow_eq_sum_sym`, `revertSym`, `multisetCoef_revertSym`, `multisetSum_revertSym`, `nnomial_eq_sum_multisetCoef`, `nnomial_rev`, `sum_pow_eq_sum_nnomial_mul_pow`, `sum_multisetCoef_mul_count` |
| [`BoltzmannDist.lean`](Papers/arxiv_2507_05719/BoltzmannDist.lean) | Sections 5–6 (Definitions 3–5, Examples 1–2, Lemmas 5–6, Proposition 2) | `flrn`, `flrn_map`, `channelComp`, `uniformPMF`, `multisetCoefPMF`, `pmfMean`, `pmfVar`, `boltzmannMlt`, `boltzmannMlt_rev`, `boltzmannMlt_eq_map_acc_uniform`, `boltzmannMlt_eisberg_example`, `boltzmannNum`, `boltzmannNum_apply`, `boltzmannNum_rev`, `boltzmannNum_mean`, `boltzmannNum_apply_eq_nnomial_div`, `boltzmannNum_eq_map_proj_uniform`, `boltzmannNum_eisberg_example`, `boltzmannNumAltProp_counterexample_k_zero_and_out_of_range` |
| [`BelowThreshold.lean`](Papers/arxiv_2507_05719/BelowThreshold.lean) | Section 7 (Theorem 2) | `sum_range_nnomial_eq_multichoose`, `mul_sum_range_nnomial_eq`, `sum_range_nnomial_eq_div`, `nnomial_eq_multichoose`, `nnomial_eq_multichoose_of_lt`, `nnomial_four_four_three`, `nnomial_nine_six_eight` |
| [`BoltzmannEnergy.lean`](Papers/arxiv_2507_05719/BoltzmannEnergy.lean) | Section 7 (Definition 6, Example 3, Proposition 3) | `boltzmannEne`, `boltzmannEne_apply`, `boltzmannEne_eisberg_example`, `boltzmannEne_two_eq_uniform`, `boltzmannEne_mean`, `boltzmannEne_second_moment`, `boltzmannEne_var` |
| [`BoltzmannApprox.lean`](Papers/arxiv_2507_05719/BoltzmannApprox.lean) | Subsection 8.1, Appendix A | `boltzmannEne_succ_ratio`, `tendsto_boltzmannEne_ratio`, `exp_neg_log_eq_ratio`, `geomApproxPMF`, `discIterApproxPMF`, `discExpApproxPMF`, `geomApproxPMF_mean_of_poly_eq_zero`, `exists_pos_root_maxEntropyPoly`, `pmfShannonEntropyReal_le_geomApproxPMF`, `pmfShannonEntropyReal_lt_geomApproxPMF_of_ne`, `exists_maxEntropy_geomApproxPMF`, `boltzmannEne_ne_geomApproxPMF`, `boltzmannEne_lt_maxEntropy`, `integral_exp_pdf`, `boltzmannEne_tipler_example`, `card_multisetsWithSum_nine_six_eight`, `boltzmannMlt_tipler_example` |
| [`ShiftChannel.lean`](Papers/arxiv_2507_05719/ShiftChannel.lean) | Subsection 8.2 (downgrade/upgrade and shift channel) | `downgradeSym`, `upgradeSym`, `multisetCoef_downgradeSym_mul_count`, `multisetCoef_upgradeSym_mul_count`, `upgradeChannel`, `shiftChannel`, `shiftChannel_apply`, `multisetSum_eq_of_mem_support_shiftChannel` |
| [`MarkovChain.lean`](Papers/arxiv_2507_05719/MarkovChain.lean) | Subsection 8.2 (detailed balance and stationarity) | `shiftChannel_detailed_balance`, `shiftChannel_stationary` |
| [`BayesianShift.lean`](Papers/arxiv_2507_05719/BayesianShift.lean) | Subsection 8.2 (Bayesian inversion, shift on numbers, equilibrium/entropy mismatch, opening example) | `mem_support_boltzmannNum_iff`, `flrnDagger`, `boltzmannNum_mul_flrnDagger`, `bind_flrnDagger_boltzmannNum`, `shiftNumChannel`, `shiftNumChannel_stationary`, `boltzmannEne_stationary_and_lt_maxEntropy`, `boltzmannEne_25_5_stationary_and_lt_maxEntropy`, `shiftExampleInit`, `shiftChannel_example` |
| [`MultisetVandermonde.lean`](Papers/arxiv_2507_05719/MultisetVandermonde.lean) | Subsection 8.3 (multiset coefficients, Vandermonde, draw PMFs) | `multisetChoose`, `multisetMultichoose`, `multisetNomial`, `sum_multisetChoose_eq_choose`, `sum_multisetMultichoose_eq_multichoose`, `sum_multisetNomial_eq_nnomial`, `hypergeometricPMF`, `polyaPMF`, `nomialPMF`, `nomialCardPMF` |
| [`MultivariateNomial.lean`](Papers/arxiv_2507_05719/MultivariateNomial.lean) | Subsection 8.3 (frequentist-learning pushforwards, urn example, Boltzmann-on-multiple-multisets) | `flrn_bind_hypergeometric`, `flrn_bind_polya`, `flrn_bind_nomial`, `nomialPMF_two_eq_hypergeometric`, `nomialCardPMF_eq_hypergeometric_of_card_two`, `nomialExampleUrn`, `support_nomialPMF_example`, `nomialPMF_example`, `boltzmannMultiMlt` |

- **Formalization notes**: Two minor index-bound discrepancies in Proposition 2 (`K ≥ 1` and `n < K` instead of `K ≥ 0` and `n < N`) and channel totalization notes for Subsection 8.2; see `## Formalization Notes`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2507_05719
lake exe axioms --module Papers.arxiv_2507_05719
```
