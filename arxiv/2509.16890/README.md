# Counting $2\times 2$ Matrices with Fixed Determinant and Bounded Coefficients (`arXiv:2509.16890`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Counting $2\times 2$ matrices with fixed determinant and bounded coefficients*
- **Author(s)**: Kavita Dhanda, Alan Haynes, Silmi Prasala
- **Copyright**: Copyright © 2026 Kavita Dhanda, Alan Haynes, Silmi Prasala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.16890 (`arXiv:2509.16890v1`); DOI: https://doi.org/10.1017/s0305004126101881; *Mathematical Proceedings of the Cambridge Philosophical Society*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization covers every compiled mathematical definition, lemma, and theorem of Dhanda, Haynes, and Prasala (`DetsV1.5.tex`, `arXiv:2509.16890`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Matrix Determinant Counting & Inclusion-Exclusion (`Section 1` & `Section 2`)**:
   Formalizes the general norm-bounded count $S_{k,\|\cdot\|}(n, X)$ and the elementwise supremum-norm count $S_{k,\|\cdot\|_\infty}(n, X)$ on canonical `Matrix (Fin k) (Fin k) ℤ` carriers, sign symmetries $n \mapsto -n$, the inclusion-exclusion identity $S(n, X) = 2 S_{\mathrm{leq}}(n, X) - S_{\mathrm{eq}}(n, X)$, and the diagonal bound $S_{\mathrm{eq}}(n, X) \le 12 \sigma_0(n) X$.
2. **Uniform Asymptotic Formula (`Theorem 1`) & Afifurrahman's Theorem**:
   Proves the divisor stratification $S_{\mathrm{leq}}(n, X) = \sum_{d \mid n} S_d$, modular residue splitting $S_d = M_d + E_d$, truncation error bound $\sum_{d \mid n} E_d \ll_\varepsilon n X^\varepsilon$, and main-term asymptotic evaluation to obtain
   $$S_{2,\|\cdot\|_\infty}(n, X) = \frac{96\sigma_{-1}(n)}{\pi^2} X^2 + O_\varepsilon\bigl(\sigma_0(n) X \log X + n X^\varepsilon\bigr)$$
   in both explicit uniform and `Asymptotics.IsBigO` (`=O[⊤]`) forms, and deduces Afifurrahman's uniform asymptotic formula $O_\delta(X^\delta \max\{X^{5/3}, n\})$ as a corollary.
3. **Prime and Prime-Square Threshold Asymptotics at $X = n^{1/2}$ (`Lemma 3`, & `Theorem 2`)**:
   Proves modular rational approximation modulo $n \in \{p, p^2\}$ via Dirichlet's pigeonhole principle, analyzes the quotient map $T : \Omega \to \mathbb{Z}/n\mathbb{Z}$ on primitive lattice points $\Omega$, evaluates $|\Omega| = \frac{12}{\pi^2} n + O(n^{1/2} \log n)$, proves
   $$S_{2,\|\cdot\|_\infty}(p, p^{1/2}) = 4\left(\frac{12}{\pi^2} - 1\right) p + O(p^{1/2} \log p) \quad\text{and}\quad S_{2,\|\cdot\|_\infty}(p^2, p) = 4\left(\frac{12}{\pi^2} - 1\right) p^2 + O(p \log p)$$
   in both explicit uniform and `Asymptotics.IsBigO` forms, and proves the threshold coefficient separation $4\left(\frac{12}{\pi^2} - 1\right) \ne \frac{96}{\pi^2}$.

## Module Structure & Source Correspondence

All declarations live inside `namespace Papers.arxiv_2509_16890` and are re-exported by `Papers/arxiv_2509_16890.lean`.

| Module | Source Reference (`DetsV1.5.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2509_16890/Defs.lean` | `\label{sec.Intro}`, line 203 | `detNormSet`, `detNormCount`, `detSupSet`, `detSupFinset`, `detSupCount`, `detLeqFinset`, `detLeqCount`, `detEqFinset`, `detEqCount`, `detSupCount_two_nat_eq_add_sub`, `detEqCount_le` |
| `Papers/arxiv_2509_16890/ArithmeticSums.lean` | Notation & Section 2 | `totientRatioSum`, `abs_totientRatioSum_sub_le`, `coprimeIccFinset`, `coprimeIccCount`, `abs_coprimeIccCount_sub_le`, `sum_Icc_two_pow_card_primeFactors_le`, `summable_card_divisors_div_rpow` |
| `Papers/arxiv_2509_16890/DivisorStratification.lean` | `\label{eqn.S_dSum0}`, lines 137–184 | `detDivisorFinset`, `detDivisorCount`, `detLeqCount_eq_sum_divisors`, `qdFinset`, `aeFinset`, `innerMainFinset`, `innerTruncFinset`, `innerErrFinset`, `detDivisorCount_eq_sum_innerTrunc`, `card_innerMainFinset_eq_two_mul` |
| `Papers/arxiv_2509_16890/TruncationError.lean` | Lines 185–188, 199–202 | `exists_pos_sum_innerErr_le` |
| `Papers/arxiv_2509_16890/ModularMainTerm.lean` | `\label{eqn.S_dSum3}`, lines 189–198 | `exists_pos_abs_detLeqCount_sub_le` |
| `Papers/arxiv_2509_16890/UniformAsymptotics.lean` | `\label{thm.Main0}`, `\label{thm.Afif}` | `exists_pos_abs_detSupCount_two_sub_le`, `detSupCount_two_isBigO`, `exists_pos_abs_detSupCount_two_sub_le_afifurrahman`, `detSupCount_two_isBigO_afifurrahman` |
| `Papers/arxiv_2509_16890/ModularLatticeQuotient.lean` | `\label{lem.p-adic1}`, lines 221–228 | `exists_coprime_zmod_mul_inv_eq`, `primeThresholdOmega`, `primeThresholdMap`, `surjOn_primeThresholdMap`, `primeThresholdMap_eq_iff_of_ne`, `card_fiber_primeThresholdMap_mem_pair`, `card_primeThresholdOmega_sub_detPairs` |
| `Papers/arxiv_2509_16890/PrimePowerThreshold.lean` | `\label{thm.Main1}`, lines 229–235 | `abs_detSupCount_sqrt_sub_four_mul_detPairs_le`, `abs_card_primeThresholdOmega_sub_le`, `abs_detSupCount_sqrt_sub_main_le`, `abs_detSupCount_prime_sqrt_sub_le`, `abs_detSupCount_prime_sq_sub_le`, `detSupCount_prime_sqrt_isBigO`, `detSupCount_prime_sq_isBigO`, `primeThreshold_coeff_lt_uniform_coeff`, `primeThreshold_coeff_ne_uniform_coeff` |
