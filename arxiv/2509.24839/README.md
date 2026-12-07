# Formalization of Kriepke & Kyureghyan (`arXiv:2509.24839v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: *"There are siblings of $\chi$ which are permutations for $n$ even"*
- **Authors**: Björn Kriepke, Gohar Kyureghyan
- **Source**: `arXiv:2509.24839v1` (`2025-09-29` snapshot in `siblings_chi_n_even.tex`)
- **Top-level module**: `Papers.arxiv_2509_24839` (`Papers/arxiv-2509.24839.lean`)

## Formalization Notes

Five statement discrepancies in `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`) were identified and verified during formalization; see [Formalization Notes](#formalization-notes) for full details, Lean counterexamples, and amended statements:

1. **CRT exponent for $n = 2^s \cdot m$ (Section 2, lines 446–453)**: The exponents on the $(1 + X)$ and $q(X)$ factors of $X^n + X^{n/2}$ are $2^{s-1}$, not $2^s$.
2. **Divisibility antichain condition in Theorem 3 & Remark 1 (Section 3, lines 486–503)**: $\xi(\psi([F]))$ consists of the divisibility-minimal elements of $\{2\mathrm{ord}(g) : g \mid F \text{ irreducible}\}$, not all $2\mathrm{ord}(g)$ when one order divides another (e.g., $F = 1 + X^3$ gives $\xi(\psi([F])) = \{2\}$, not $\{2, 6\}$).
3. **Omitted $F(0) = 1$ ($f \in G$) hypothesis in Corollary 2 (Section 3, lines 506–511)**: For $F(X) = X$ ($\deg X = 1$), $\psi([X]) = \gamma_2$ has $\xi(\psi([X])) = \{1\} \not\subseteq \{2\}$.
4. **Exclusion of $n \equiv 0 \pmod 6$ in Theorem 4 (Section 4, lines 706–716)**: $\kappa$ is not a permutation when $6 \mid n$, so $\deg(\kappa^{-1}) = n/2 + 1$ applies only to $n \equiv 2, 4 \pmod 6$.
5. **Lower bound $n \ge 5$ vs $n \ge 6$ in Open Problem 1 (Section 4, lines 725–727)**: At $n = 5$, $2^{5-2} - 2^{5-5} = 7$ is odd whereas $\delta(\kappa_5) = 8$.

All notes below refer to `siblings_chi_n_even.tex` (`arXiv:2509.24839v1`, `2025-09-29` source snapshot).

### 1. CRT Decomposition Exponent for $n = 2^s \cdot m$ (Section 2, lines 446–453)

- **Source statement**: For even $n = 2^s \cdot m$ with $m$ odd and $s \ge 1$, writing $X^m + 1 = (1 + X)q(X)$, the source writes
  $$\mathcal{R}_n = \mathbb{F}_2[X]/(X^n + X^{n/2}) \cong \mathbb{F}_2[X]/(X^{n/2}) \times \mathbb{F}_2[X]/((1 + X)^{2^s}) \times \mathbb{F}_2[X]/(q(X)^{2^s})$$
  and the corresponding unit-group decomposition with exponent $2^s$ on the last two factors.
- **Mathematical analysis**: Since $n/2 = 2^{s-1} \cdot m$ and $\mathrm{char}(\mathbb{F}_2) = 2$,
  $$X^n + X^{n/2} = X^{n/2}(X^{2^{s-1} m} + 1) = X^{n/2}(X^m + 1)^{2^{s-1}} = X^{n/2}(1 + X)^{2^{s-1}}q(X)^{2^{s-1}}.$$
  Because $\gcd(X, X^m + 1) = 1$ and $\gcd(1 + X, q(X)) = 1$, the exponents on $(1 + X)$ and $q(X)$ are $2^{s-1}$, not $2^s$. Using $2^s$ doubles the $\mathbb{F}_2$-dimension of the $(X^m + 1)$-primary component from $2^{s-1} m = n/2$ to $2^s m = n$. Even at $n = 2$ ($s = 1, m = 1$, $q(X) = 1$), $\mathcal{R}_2 = \mathbb{F}_2[X]/(X^2 + X) \cong \mathbb{F}_2 \times \mathbb{F}_2$ has $\dim_{\mathbb{F}_2} \mathcal{R}_2 = 2$ ($|\mathcal{R}_2| = 4$) and $|\mathcal{R}_2^\times| = 1$, whereas $\mathbb{F}_2[X]/(X^1) \times \mathbb{F}_2[X]/((1 + X)^2) \times \mathbb{F}_2[X]/(1^2)$ has $\mathbb{F}_2$-dimension $1 + 2 + 0 = 3$ ($8$ elements) and $1 \times 2 \times 1 = 2$ units (`[1]` and `[X]` in $\mathbb{F}_2[X]/((1 + X)^2)$).
- **Formalized counterexamples & repair** (`Papers/arxiv-2509.24839/MonoidIso.lean`):
  - `source_crt_ring_counterexample_at_two`: proves there is no ring isomorphism $\mathcal{R}_2 \simeq+* \mathbb{F}_2[X]/(X^1) \times \mathbb{F}_2[X]/((1 + X)^2) \times \mathbb{F}_2[X]/(1^2)$.
  - `source_crt_units_counterexample_at_two`: proves there is no group isomorphism $\mathcal{R}_2^\times \simeq* (\mathbb{F}_2[X]/(X^1))^\times \times (\mathbb{F}_2[X]/((1 + X)^2))^\times \times (\mathbb{F}_2[X]/(1^2))^\times$.
  - `crtRingEquivOfEven` & `crtUnitsMulEquivOfEven`: prove the exact 3-factor ring and unit-group decompositions $\mathcal{R}_{2^s m} \simeq+* \mathbb{F}_2[X]/(X^{n/2}) \times \mathbb{F}_2[X]/((1 + X)^{2^{s-1}}) \times \mathbb{F}_2[X]/(q(X)^{2^{s-1}})$ and $\mathcal{R}_{2^s m}^\times \simeq* (\mathbb{F}_2[X]/(X^{n/2}))^\times \times (\mathbb{F}_2[X]/((1 + X)^{2^{s-1}}))^\times \times (\mathbb{F}_2[X]/(q(X)^{2^{s-1}}))^\times$ where $X^m + 1 = (1 + X)q(X)$.

### 2. Divisibility Antichain Condition in Theorem 3 & Remark 1 (Section 3, lines 486–503)

- **Source statement**: Theorem 3 states $\xi(\psi([F])) = \{2\mathrm{ord}(g) : g \text{ irreducible divisor of } F\}$ for $F \in \mathbb{F}_2[X]$ with $F(0) = 1$, and Remark 1 asserts that for any finite set of even numbers $\{2c_1, \dots, 2c_k\}$ with $c_i$ odd, there exists $F$ with $\xi(\psi([F])) = \{2c_1, \dots, 2c_k\}$.
- **Mathematical analysis**: By definition, $\xi(f)$ is the **minimal** generating set of $\{n \ge 1 : n \notin \mathrm{inv}(f)\}$ under divisibility, hence is always a divisibility antichain (`isDivAntichain_xiMinSet`). Whenever $F$ has two irreducible factors $g_1, g_2$ with $\mathrm{ord}(g_1) \mid \mathrm{ord}(g_2)$ strictly, $2\mathrm{ord}(g_2)$ is a proper multiple of $2\mathrm{ord}(g_1)$ and is redundant in $\xi(\psi([F]))$. Concretely, for $F = 1 + X^3 = (1 + X)(1 + X + X^2)$, the irreducible factors have orders $1$ and $3$, so $\{2\mathrm{ord}(g) : g \mid F\} = \{2, 6\}$, whereas $\xi(\psi([1 + X^3])) = \{2\}$. Likewise, $\{2, 6\}$ is not a divisibility antichain and cannot equal $\xi(f)$ for any family $f$.
- **Formalized counterexamples & repair** (`Papers/arxiv-2509.24839/XiDetermination.lean`):
  - `theorem3_antichain_counterexample`: proves $\xi(\psi([1 + X^3])) = \{2\} \ne \{2, 6\}$.
  - `remark1_counterexample_two_six`: proves $\forall f,\; \xi(f) \ne \{2, 6\}$.
  - `xiMinSet_evalGammas_eq`: proves $\xi(\psi([F])) = \mathrm{minimalDivElements}\{2\mathrm{ord}(g) : g \mid F \text{ irreducible}\}$.
  - `xiMinSet_evalGammas_eq_of_antichain`: proves $\xi(\psi([F])) = \{2\mathrm{ord}(g) : g \mid F \text{ irreducible}\}$ under the exact antichain hypothesis on $\{2\mathrm{ord}(g)\}$.
  - `exists_evalGammas_xiMinSet_of_antichain`: proves Remark 1 under the exact hypothesis that the target set $\{2c_1, \dots, 2c_k\}$ ($c_i$ odd) is a divisibility antichain.

### 3. Omitted $F(0) = 1$ ($f \in G$) Hypothesis in Corollary 2 (Section 3, lines 506–511)

- **Source statement**: Corollary 2 states that if $F = g_1^{e_1} \cdots g_k^{e_k} \in \mathbb{F}_2[X]$ with $g_i$ irreducible of degree $d_i$, then $\xi(\psi([F])) \subseteq \{2\ell : \ell \mid 2^{d_i} - 1 \text{ for some } i\}$, omitting the assumption $F(0) = 1$ ($f \in G$) from Theorem 3.
- **Mathematical analysis**: When $F(0) = 0$, the irreducible factor $g_i = X$ ($d_i = 1$) divides $F$. For $F(X) = X$, $\psi([X]) = \gamma_2$ satisfies $\gamma_2(0) = \gamma_2(\mathbf{1}) = 0$ on $\mathbb{F}_2^n$ for every $n \ge 1$, so $\gamma_2$ is never a permutation and $\xi(\psi([X])) = \{1\}$, whereas $\{2\ell : \ell \mid 2^1 - 1\} = \{2\}$.
- **Formalized counterexample & repair** (`Papers/arxiv-2509.24839/XiDetermination.lean`):
  - `corollary2_counterexample_X`: proves `Irreducible X`, `X.natDegree = 1`, $\xi(\psi([X])) = \{1\}$, and $\{1\} \not\subseteq \{2\}$.
  - `xiMinSet_evalGammas_subset_two_mul_dvd`: proves Corollary 2 under the hypothesis $F(0) = 1$.

### 4. Inclusion of $n \equiv 0 \pmod 6$ in Theorem 4's Degree Table for $\kappa^{-1}$ (Section 4, lines 706–716)

- **Source statement**: Theorem 4 lists $\deg(\kappa^{-1}) = n/2 + 1$ for $n \equiv 0, 2, 4 \pmod 6$ ($n \ge 4$).
- **Mathematical analysis**: By Lemma 8 (`bijective_kappa_iff`), $\kappa : \mathbb{F}_2^n \to \mathbb{F}_2^n$ is a permutation if and only if $6 \nmid n$. When $6 \mid n$ (i.e. $n \equiv 0 \pmod 6$), $\kappa$ is not bijective, so $\kappa^{-1}$ is undefined.
- **Formalized counterexample & repair** (`Papers/arxiv-2509.24839/Kappa.lean`):
  - `not_bijective_kappa_six`: proves $\neg \mathrm{Bijective}(\kappa_6)$.
  - `theorem4_kappa`: proves $\deg(\kappa_n) = 3$ for all $n \ge 4$, and for $n \ge 4$ with $6 \nmid n$ provides the explicit inverse $\kappa_n^{-1}$ and proves $\deg(\kappa_n^{-1}) = n/2 + 1$ for $n \equiv 2, 4 \pmod 6$, $(n+1)/2$ for $n \equiv 1, 3 \pmod 6$, and $(n-1)/2$ for $n \equiv 5 \pmod 6$.

### 5. Lower Bound $n \ge 5$ vs $n \ge 6$ in Open Problem 1 (Section 4, lines 725–727)

- **Source statement**: Open Problem 1 conjectures that for all $n \ge 5$, the differential uniformity of $\kappa$ on $\mathbb{F}_2^n$ is $2^{n-2} - 2^{n-5}$.
- **Mathematical analysis**: At $n = 5$, the conjectured expression evaluates to $2^{5-2} - 2^{5-5} = 8 - 1 = 7$, which is odd. However, over $\mathbb{F}_2$, the solutions to $\kappa(x + a) + \kappa(x) = b$ for any $a \ne 0$ pair up via the fixed-point-free involution $x \mapsto x + a$, so every nonzero differential count and hence the differential uniformity is always even (`BooleanFunction.even_differentialUniformity`). Exhaustive evaluation on $\mathbb{F}_2^5$ shows $\delta(\kappa_5) = 8$, attained at $a = b = (1, 0, 0, 0, 0)$.
- **Formalized counterexamples & repair** (`Papers/arxiv-2509.24839/Kappa.lean`):
  - `not_openProblem1_at_five` & `not_openProblem1`: prove $\delta(\kappa_5) \ne 2^{5-2} - 2^{5-5}$ and refute the universally quantified $n \ge 5$ claim.
  - `differentialUniformity_kappa_five_eq_eight`: proves $\delta(\kappa_5) = 8$.
  - `differentialCount_kappa_five_witness`: proves $\delta_{\kappa_5}(a, a) = 8$ for $a = (1, 0, 0, 0, 0) \ne 0$.
  - `RepairedOpenProblem1`: formulates the repaired conjecture for all $n \ge 6$.

## Source & Attribution

- **Title**: *"There are siblings of $\chi$ which are permutations for $n$ even"*
- **Authors**: Björn Kriepke, Gohar Kyureghyan
- **Copyright**: Copyright © 2025 Björn Kriepke and Gohar Kyureghyan (retained under the Creative Commons Attribution 4.0 International License)
- **Source**: https://arxiv.org/abs/2509.24839 (`arXiv:2509.24839v1`, 2025-09-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2509.24839.lean`, `Papers/arxiv-2509.24839/*.lean`, and `Papers/arxiv-2509.24839/README.md`) is an AI-generated formalization adapted from `arXiv:2509.24839v1` (2025-09-29), translating mathematical definitions, statements, and proofs into Lean 4 and documenting verified statement discrepancies in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository contains a complete, `sorry`-free Lean 4 formalization of Kriepke and Kyureghyan (`arXiv:2509.24839v1`), investigating shift-invariant vectorial Boolean functions on $\mathbb{F}_2^n$ built from the quadratic-and-higher-degree building blocks $\gamma_k(x)_i = x_{i+k}\prod_{j=1}^{\lfloor k/2 \rfloor}(1 + x_{i+2j-1})$ (so $\chi = \gamma_0 + \gamma_2$). Using the isomorphism between the composition monoid $G_n = \gamma_0 + \mathrm{span}\{\gamma_{2k} : k \ge 1\}$ and the multiplicative submonoid $\mathcal{M}_n \subsetneq \mathcal{R}_n = \mathbb{F}_2[X]/(X^n + X^{n/2})$, the paper characterizes when polynomial combinations $\psi([F]) = \sum_k a_k \gamma_{2k}$ induce permutations for even block lengths $n$, describes the minimal generating set $\xi(f)$ of non-invertible block lengths, constructs infinite families of even-$n$ permutations of arbitrarily high algebraic degree, and analyzes the degree-$3$ sibling $\kappa = \gamma_0 + \gamma_2 + \gamma_4$.

## Module Structure

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| `PaperLib/Combinatorics/BooleanFunction/Vectorial.lean` | Preliminaries | `BooleanFunction.algebraicDegree`, `vecAlgebraicDegree`, `differentialCount`, `differentialUniformity`, parity of differential uniformity over $\mathbb{F}_2$ |
| `Papers/arxiv-2509.24839/Defs.lean` | Sections 1–2 | `shiftLeft`, `gamma`, `chi`, `gamma_comp_sum`, `evalGammas` ($\psi$), `GammaSubspace`, `GSet`, `GMonoid`, `RQuot`, `MSubmonoid` |
| `Papers/arxiv-2509.24839/LinearRep.lean` | Section 2 | Lemmas 1–5 (`gamma_two_mul_eq_*`, `gamma_linearIndependent_of_even`, `vecAlgebraicDegree_gamma_of_even`, `finrank_gammaSubspace_of_even`), Example 1, odd-$n$ basis and degree formulas, $\mathbb{F}_2$-linear isomorphisms `psiLinearEquiv` ($\psi$) and `phiLinearEquiv` ($\phi$) |
| `Papers/arxiv-2509.24839/MonoidIso.lean` | Section 2 | Theorem 1 (`gMonoidMulEquivMSubmonoid`, `bijective_mem_gammaSubspace_iff_mem_gSet`), Theorem 2 (`bijective_evalGammas_iff`, `bijective_sum_gamma_iff`), Corollary 1 (`bijective_gSet_iff_odd_card_of_pow_two`), odd-$n$ inverse formula (`inv_evalGammas_eq_of_odd`, `bijective_chi_iff_odd`), repaired CRT decomposition (`crtRingEquivOfEven`, `crtUnitsMulEquivOfEven`) |
| `Papers/arxiv-2509.24839/GlobalPermutations.lean` | Section 3 | Shift-invariant maps (`caGlobal`, `exists_caGlobal_eq_of_shiftInvariant`), Lemma 7 (`bijective_caGlobal_of_dvd`, `bijective_evalGammas_of_dvd`), minimal generating set `xiMinSet` ($\xi(f)$), polynomial order `polyOrder` ($\mathrm{ord}(F)$) |
| `Papers/arxiv-2509.24839/XiDetermination.lean` | Section 3 | Theorem 3 (`xiMinSet_evalGammas_eq`, `infinite_polyInvSet`), Remark 1 (`exists_evalGammas_xiMinSet_of_antichain`), Corollary 2 (`xiMinSet_evalGammas_subset_two_mul_dvd`), counterexamples (`theorem3_antichain_counterexample`, `remark1_counterexample_two_six`, `corollary2_counterexample_X`) |
| `Papers/arxiv-2509.24839/GlobalFamilies.lean` | Section 3 | Corollary 3 (`bijective_evalGammas_two_pow_mul_iff`), perturbation family `bijective_add_mul_X_mul_X_pow_add_one` ($F(X) + G(X)X(X^m + 1)$), Example 2 (`tau = \gamma_0 + \gamma_2 + \gamma_6`, `tauPrime = \gamma_0 + \gamma_6 + \gamma_{24}`, `bijective_tau_iff`, `bijective_tauPrime_two_pow_mul_11`, `vecAlgebraicDegree_tauPrime_two_pow_mul_11`, `tauPrime_ne_tau_two_pow_mul_11`), multi-element antichain witness `xiMinSet_antichain_witness_six_fourteen` |
| `Papers/arxiv-2509.24839/Kappa.lean` | Section 4 | `kappa` ($\gamma_0 + \gamma_2 + \gamma_4$), Lemma 8 (`xiMinSet_kappa`, `bijective_kappa_iff`), complementing landscape (`kappa_flip_iff_complementingLandscape`), `polyP3k`, Lemma 9 (`quotMk_odd_kappa_inv`, `quotMk_odd_kappa_inv_mod_one`, `natDegree_odd_kappa_inv_lt`, `invFun_kappa_of_odd`, `invFun_kappa_five`), Lemma 10, general even-$n$ palindrome pattern & Table 1 (`invFun_kappa_of_even`, `kappa_inv_even_mod_two_palindrome`, `kappa_inv_even_mod_four_palindrome`, `table1_n8`–`table1_n16`), Theorem 4 (`vecAlgebraicDegree_kappa`, `theorem4_kappa`), Open Problem 1 disproof at $n = 5$ and repair (`not_openProblem1_at_five`, `not_openProblem1`, `differentialUniformity_kappa_five_eq_eight`, `RepairedOpenProblem1`) |
