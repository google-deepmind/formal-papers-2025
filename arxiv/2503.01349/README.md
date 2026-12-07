# Hecke's Inverse Cotangent Numbers (`arXiv:2503.01349`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Kurt Girstmair, *"Hecke's inverse cotangent numbers"*, `arXiv:2503.01349`.

## Source & Attribution

- **Title**: *Hecke's inverse cotangent numbers*
- **Author(s)**: Kurt Girstmair
- **Copyright**: Copyright © 2026 Kurt Girstmair (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.01349 (`arXiv:2503.01349v1`); DOI: https://doi.org/10.1007/s00605-026-02178-2; Monatshefte für Mathematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

Every mathematical definition, proposition, corollary, theorem, remark specialization, and explicit numerical example in `arXiv:2503.01349` (Sections 1–6) is formalized in `namespace Papers.arxiv_2503_01349` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

Two minor sign/prefactor adjustments in prime-modulus specialization remarks are documented with concrete counterexamples in [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2503_01349/`)

- [`InverseCotangent.lean`](Papers/arxiv_2503_01349/InverseCotangent.lean): Sections 1 and 2 (Part 1) — higher-order cotangent numbers $\mathrm{ct}_k^{(r)}$ (`cotangentNum`), Hecke's Möbius–Dirichlet reciprocal series coefficients $d_k^{(r)}$ (`heckeD`), inverse cotangent numbers $\widehat{\mathrm{ct}}_k^{(r)}$ (`invCotangentNum`), Proposition 1 (`sum_cotangentNum_mul_invCotangentNum`, `sum_units_cot_mul_invCot`), and the matrix inverse relation $\mathrm{Ct}^{(r)} \cdot \widehat{\mathrm{Ct}}^{(r)} = I$ (`cotangentMatrix_mul_invCotangentMatrix`).
- [`CyclotomicGalois.lean`](Papers/arxiv_2503_01349/CyclotomicGalois.lean): Section 2 (Part 2) — membership in the $n$-th cyclotomic field $\mathbb{Q}(\zeta_n)$ (`cycField`), Galois conjugation $\sigma_k(\mathrm{ct}_j^{(r)}) = \mathrm{ct}_{kj}^{(r)}$ and $\sigma_k(\widehat{\mathrm{ct}}_j^{(r)}) = \widehat{\mathrm{ct}}_{jk^*}^{(r)}$ (`galAut_cotangentNum`, `galAut_invCotangentNum`), $\mathbb{Q}$-linear independence over the half-system $\mathcal{R} = \{k : 1 \le k \le n/2, (k, n) = 1\}$ (`linearIndependent_cotangentNum`, `linearIndependent_invCotangentNum`), and Proposition 2 (labeled `p1.1` in `main.tex`; `adjoin_invCotangentNum_eq`, proving $\mathbb{Q}(\widehat{\mathrm{ct}}_j^{(r)}) = \mathbb{Q}(\zeta_n)$ for odd $r$ and $\mathbb{Q}(\zeta_n + \zeta_n^{-1})$ for even $r$).
- [`BernoulliExpansion.lean`](Papers/arxiv_2503_01349/BernoulliExpansion.lean): Section 3 (Part 1) — square-free cyclotomic expansion coefficients $\widetilde{B}_j^{(r)}$ (`bernoulliTildeCoeff`), Proposition 3 (labeled `p2` in `main.tex`; `cotangentNum_one_eq_sum_bernoulliTildeCoeff`), Corollary 1 (`cotangentNum_one_eq_sum_sinRoot`, `cotangentNum_one_eq_sum_cosRoot`), and prime-modulus specializations (`bernoulliTildeCoeff_prime_odd`, `bernoulliTildeCoeff_prime_even`).
- [`BernoulliMatrixFactorization.lean`](Papers/arxiv_2503_01349/BernoulliMatrixFactorization.lean): Section 3 (Part 2) — Galois-transported expansions for general coprime $k$ (`cotangentNum_eq_sum_sinRoot`, `cotangentNum_eq_sum_cosRoot`), the rational Bernoulli matrix $\widetilde{B}^{(r)}$ (`bernoulliMatrix`), root matrices $S$ and $C$ (`sinRootMatrix`, `cosRootMatrix`), Proposition 4 (labeled `p3` in `main.tex`; `cotangentMatrix_eq_sinRootMatrix_mul_transpose`, `cotangentMatrix_eq_cosRootMatrix_mul_transpose`), and invertibility of $\widetilde{B}^{(r)}$ (`isUnit_bernoulliMatrix`).
- [`InverseRootMatrices.lean`](Papers/arxiv_2503_01349/InverseRootMatrices.lean): Section 3 (Part 3) — congruence divisor counts $\lambda(k)$ (`divCongrCount`), parity shift $\rho_n$ (`rhoParity`), inverse basis elements $\widehat{s}_k$ and $\widehat{c}_k$ (`invSinRoot`, `invCosRoot`), and explicit matrix inversion $S \cdot S^{-1} = I$ and $C \cdot C^{-1} = I$ (`sinRootMatrix_mul_invSinRootMatrix`, `invSinRootMatrix_eq_inv`, `cosRootMatrix_mul_invCosRootMatrix`, `invCosRootMatrix_eq_inv`).
- [`TheoremOne.lean`](Papers/arxiv_2503_01349/TheoremOne.lean): Section 3 (Part 4) — matrix inverse factorizations $\widehat{\mathrm{Ct}}^{(r)} = (\widehat{B}^{(r)})^T S^{-1}$ and $(\widehat{B}^{(r)})^T C^{-1}$ (`invCotangentMatrix_eq_transpose_mul_invSinRootMatrix`, `invCotangentMatrix_eq_transpose_mul_invCosRootMatrix`), Theorem 1 (`invCotangentNum_one_eq_sum_invSinRoot`, `invCotangentNum_one_eq_sum_invCosRoot`, `invCotangentNum_one_eq_sum_sinRoot_expanded`, `invCotangentNum_one_eq_sum_cosRoot_expanded`), Galois transport to general coprime $k$, and prime-modulus formulas `invSinRoot_prime` and `invCosRoot_prime`.
- [`Examples.lean`](Papers/arxiv_2503_01349/Examples.lean): Section 4 — explicit rational expansions of $\widehat{\mathrm{ct}}_1^{(r)}$ in the basis $s_m^* = i \sin(\pi m / n)$ and $c_m^* = \cos(\pi m / n)$ (`sinStar`, `cosStar`) for all $n \in \{11, 13, 14, 15\}$ and $1 \le r \le 4$, including the complete six-term formula for $n = 13, r = 4$ (`invCotangentNum_13_4`) and unique extraction of the $c_1^*$ coefficient (`invCotangentNum_13_4_cosStar_one_coeff`) via $\mathbb{Q}$-linear independence (`linearIndependent_cosStar_13`).
- [`SeriesValues.lean`](Papers/arxiv_2503_01349/SeriesValues.lean): Section 5 — Proposition 5 (labeled `p4` in `main.tex`) evaluating the conditionally convergent $r = 1$ sine series (`tendsto_sum_Icc_coprime_moebius_mul_sin_div`) and the absolutely convergent $r \ge 2$ Möbius sine/cosine series (`tsum_coprime_moebius_mul_sin_div_pow_eq`, `tsum_coprime_moebius_mul_cos_div_pow_eq`) in terms of $\widehat{B}_{1,1}^{(r)}$, together with the explicit evaluation for $n = 35, r = 3$ (`invBernoulliMatrix_35_3_entry_one_one`, `tsum_coprime_moebius_mul_sin_div_cube_35`).
- [`CharacterCoordinates.lean`](Papers/arxiv_2503_01349/CharacterCoordinates.lean): Section 6 (Part 1) — Gauss sums $\tau(\chi_f)$ (`charGaussSum`), Leopoldt character coordinates $y(\chi \mid a)$ (`charCoord`), $\mathbb{Q}$-dimension of Galois spans via character support (`finrank_span_galAut_eq_card_charCoord_ne_zero`), parity character set $\mathcal{X}^{(r)}$ (`parityChars`), and character-coordinate diagonalization of $\mathrm{Ct}^{(r)}$ and $\widehat{\mathrm{Ct}}^{(r)}$ (`invCotangentMatrix_eq_unitary_conj_gammaMatrix_inv`, `gammaHatMatrix_eq_conj_gammaMatrix_inv`, `charCoord_invCotangentNum_one_eq`).
- [`SpectralTheoremTwo.lean`](Papers/arxiv_2503_01349/SpectralTheoremTwo.lean): Section 6 (Part 2) — generalized Bernoulli numbers $B_{\chi_f}^{(r)}$ (`charGeneralizedBernoulli`), character coordinate formula for $\mathrm{ct}_1^{(r)}$ (`charCoord_cotangentNum_one`), nonvanishing of $B_{\chi_f}^{(r)}$ and Euler factors (`charGeneralizedBernoulli_ne_zero`, `eulerFactor_ne_zero`), Theorem 2 (`invCotangentNum_one_eq_sum_parityChars`, explicit for all $n \ge 3$ without square-freeness), and Remark 1 prime-modulus specialization (`invCotangentNum_one_prime_odd`).
- [`CharacterExample.lean`](Papers/arxiv_2503_01349/CharacterExample.lean): Section 6 Example — explicit instantiation of Theorem 2 at $n = 15, r = 3$ over the four odd Dirichlet characters modulo $15$ (`invCotangentNum_15_3_eq_charSum`), evaluation of each character's Gauss sum and generalized Bernoulli number, reduction to seven sine terms (`invCotangentNum_15_3_eq_sin`), and verification of the $\mathbb{Q}$-linear dependence via $\sin(2\pi/5) = \sin(\pi/15) + \sin(4\pi/15)$ (`sin_two_pi_div_five_eq_add`, `not_linearIndependent_example_15_3_sin`).

### Supporting Domain Modules (`PaperLib/`)

- `PaperLib.Analysis.SpecialFunctions.CotangentDeriv`: derivative polynomials of the cotangent function, iterated partial-fraction / $q$-expansion identities for $\cot^{(r-1)}(\pi x)$, and symmetric partial-sum convergence of $\sum_{m \equiv k \pmod n} 1/m$.
- `PaperLib.NumberTheory.LSeries.MoebiusDirichlet`: Dirichlet character orthogonality for Möbius congruence sums, nonvanishing of $L(1, \chi)$ for odd characters, conditional $s = 1$ convergence (`ZMod.tendsto_symmetric_Icc_moebius_congruence_div`, `ZMod.tendsto_sum_Icc_coprime_mul_div_of_odd_parity`), and absolute $r \ge 2$ Euler-product / $L$-series reciprocity.

## Formalization Notes

This section records two minor sign/prefactor discrepancies encountered when formalizing prime-modulus specialization remarks in Kurt Girstmair, *"Hecke's inverse cotangent numbers"* (`arXiv:2503.01349`, `DOI: 10.1007/s00605-026-02178-2`), together with the corresponding Lean 4 repairs and concrete counterexamples under the paper's standing assumptions. All main propositions, corollaries, theorems, and numerical tables in Sections 1–6 hold as stated.

### 1. Section 3 Remark (`main.tex`, lines 598–602): Even-Weight Prime Specialization of $\widetilde{B}_j^{(r)}$

- **Source statement (`arXiv:2503.01349`, Section 3, Remark after Theorem 1)**: For an odd prime $n = p \ge 3$, $1 \le j \le p - 1$, and even $r \ge 2$, the remark specializes the divisor sum for $\widetilde{B}_{j k^*}^{(r)}$ in Proposition 3 (Section 3, immediately following eq. `(3.4)` in `main.tex`) to
  $$(-1)^r \frac{2^r p^{r-1}}{r}\bigl(B^{(r)}(j k^* / p) + B^{(r)}(1)\bigr)$$
  (where $j k^*$ denotes the canonical representative in $\{1, \dots, p - 1\}$).
- **Discrepancy**: In the Proposition 3 divisor sum (`main.tex`, lines 407–410), each divisor $d \mid p$ contributes with weight $\mu(d)$. For $d = 1$ we have $\mu(1) = +1$ and $k = m$ (with $m = j k^* \bmod p$), while for $d = p$ (present when $r$ is even since $\widetilde{n} = p$) we have $k = p$ and $\mu(p) = -1$, yielding $-B^{(r)}(1)$ rather than $+B^{(r)}(1)$.
- **Formalized repair and counterexample (`Papers/arxiv_2503_01349/BernoulliExpansion.lean`)**:
  - Repaired specialization: `bernoulliTildeCoeff_prime_even` proves for every prime $p \ge 3$, even $r \ge 1$, and $1 \le j \le p - 1$ that
    $$\widetilde{B}_j^{(r)} = (-1)^r \frac{2^r p^{r-1}}{r}\bigl(B_r(j / p) - B_r(1)\bigr).$$
  - Concrete counterexample: `bernoulliTildeCoeff_prime_even_paper_counterexample` instantiates $p = 3$, $r = 2$, $j = k = 1$ (satisfying $p$ prime, $p \ge 3$, $r \ge 2$ even, and $1 \le j \le p - 1$), showing $\widetilde{B}_1^{(2)} = -4/3$ whereas the $+B_2(1)$ expression evaluates to $2/3$, and confirming $\mathrm{ct}_1^{(2)} = \widetilde{B}_1^{(2)} c_1 = 4/3 \ne (2/3) c_1 = -2/3$.

### 2. Section 6 Remark 1 (`main.tex`, lines 854–857): Odd-Weight Prime Specialization of Theorem 2

- **Source statement (`arXiv:2503.01349`, Section 6, Remark 1 after Theorem 2)**: Specializing Theorem 2 (Section 6) to an odd prime $n = p \ge 3$ and an odd integer $r \ge 1$, Remark 1 writes
  $$\widehat{\mathrm{ct}}_1^{(r)} = -\frac{2^{2-r}}{(p - 1) p} \sum_{\chi \in \mathcal{X}^{(r)}} \frac{\tau(\chi_f)}{B_{\chi_f}^{(r)}}.$$
- **Discrepancy**: Theorem 2 has prefactor $(-1)^r \frac{2^{2-r} r}{\varphi(n) n^r}$ multiplied by $f_\chi^{r-1}$. For prime $n = p$ and $\chi \in \mathcal{X}^{(r)}$ ($r$ odd), every odd character modulo $p$ has conductor $f_\chi = p$, $\varphi(p) = p - 1$, $(-1)^r = -1$, and $p^{r-1} / p^r = 1 / p$, leaving the numerator factor $r$ from Theorem 2 intact:
  $$\widehat{\mathrm{ct}}_1^{(r)} = -\frac{2^{2-r} r}{(p - 1) p} \sum_{\chi \in \mathcal{X}^{(r)}} \frac{\tau(\chi_f)}{B_{\chi_f}^{(r)}}.$$
  The two formulas agree when $r = 1$ and differ by the factor $r$ for every odd $r \ge 3$.
- **Formalized repair and counterexample (`Papers/arxiv_2503_01349/SpectralTheoremTwo.lean`)**:
  - Repaired specialization: `invCotangentNum_one_prime_odd` proves the exact identity with the factor $r$ for all primes $p \ge 3$ and odd $r$.
  - General non-equality for $r \ge 3$: `invCotangentNum_one_prime_odd_ne_paper_formula` proves (using $\widehat{\mathrm{ct}}_1^{(r)} \ne 0$ from `linearIndependent_invCotangentNum`) that the unscaled formula without $r$ never equals $\widehat{\mathrm{ct}}_1^{(r)}$ for any prime $p \ge 3$ and odd $r \ge 3$.
  - Concrete counterexample: `invCotangentNum_one_prime_odd_paper_counterexample` witnesses $p = 5$, $r = 3$ under all standing hypotheses ($5$ prime, $3 \le 5$, $3$ odd).
