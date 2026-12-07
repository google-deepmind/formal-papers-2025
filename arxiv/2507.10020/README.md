# Formalization of *Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sabi Biswas and Nipen Saikia, *Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020v1`).

## Formalization Notes

Formalization notes for Sabi Biswas and Nipen Saikia, *Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type Identities* (`arXiv:2507.10020v1`), comparing compiled statements in `Rogers-Ramanujan-identities.tex` against the Lean 4 formalization.

All counterexamples below compile in `Papers/arxiv_2507_10020/Errata.lean` under standard Lean axioms and satisfy all standing assumptions of `arXiv:2507.10020v1`.

### 1. Section 4, Eq. (4.24) (lines 437–439): Denominator misprint $\ell_6^3$ for $\ell_{18}^3$

- **Printed statement**:
  $$\sum_{n=0}^{\infty} t(n)q^n = \frac{\ell_6^3\ell_9^6\ell_{12}}{\ell_3^7\ell_6^3}+2q\frac{\ell_6^2\ell_9^3\ell_{12}}{\ell_3^6}+4q^2\frac{\ell_6\ell_{12}\ell_{18}^3}{\ell_3^5}.$$
- **Note**: Substituting Eq. (2.5) into Eq. (4.23) leaves $\ell_{18}^3$ in the denominator of the first term rather than $\ell_6^3$.
- **Counterexample (`Errata.lean`)**: `erratum_eq_11_counterexample` refutes the printed equality, reducing the first-term comparison to $\ell_6^3 \neq \ell_{18}^3$ at the $q^6$ coefficient ($-3 \neq 0$).
- **Amended formalization (`DissectionsHT.lean`)**: `tSeries_eq_three_dissect` proves the exact $3$-dissection with $\ell_{18}^3$ in the first denominator, from which `dissect_three_zero_tSeries_congr_two`, `dissect_three_one_tSeries_congr_four`, and `dissect_three_two_tSeries_congr_eight` follow.

### 2. Section 4, Theorem 4.4(i) and Eqs. (4.28), (4.29), (4.30), (4.25) (lines 452–477)

- **Printed statements**:
  - Eq. (4.28): $\sum_{n=0}^{\infty} m(2n+1)q^n \equiv \frac{\ell_4^2\ell_6^4}{\ell_2^2\ell_{12}^2} \pmod{2}$, which reduces modulo $2$ to $\ell_4 \pmod{2}$.
  - Eq. (4.29): $\sum_{n=0}^{\infty} m(8n+1)q^n \equiv \ell_1 \pmod{2}$.
  - Eq. (4.30): $\sum_{n=0}^{\infty} m(8pn + (p^2+2)/3)q^n \equiv (-1)^{(\pm p - 1)/6}\ell_p \pmod{2}$ for primes $p \ge 5$.
  - Eq. (4.25): $m(8p^2 n + 8pj + (p^2+2)/3) \equiv 0 \pmod{2}$ for all $\alpha \ge 0$, primes $p \ge 5$, and $1 \le j \le p - 1$.
- **Note**: Using the $2$-dissection of $M(q) = \ell_6^2 / (\ell_1 \ell_3)$ via $\psi(q)\psi(q^3)$, the true modulo-$2$ odd dissection is $\sum_{n=0}^{\infty} m(2n+1)q^n \equiv \frac{\ell_6^3}{\ell_2} \pmod{2}$, giving $\sum_{n=0}^{\infty} m(8n+1)q^n \equiv \ell_4 \pmod{2}$ rather than $\ell_1 \pmod{2}$ (a missing factor of $4$ in the $q$-exponent) and hence $\sum_{n=0}^{\infty} m(32n+1)q^n \equiv \ell_1 \pmod{2}$ at step $32$. Consequently, Eqs. (4.28), (4.29), (4.30), and (4.25) do not hold as printed.
- **Counterexamples (`Errata.lean`)**:
  - `erratum_eq_15_counterexample` refutes Eq. (4.28) at $n = 4$ ($m(9) \equiv 0 \pmod{2}$ whereas $[q^4]\ell_4 = -1$).
  - `erratum_eq_m1_counterexample` refutes Eq. (4.29) at $n = 1$ ($m(9) \equiv 0 \pmod{2}$ whereas $[q^1]\ell_1 = -1$).
  - `erratum_eq_m2_counterexample` refutes Eq. (4.30) at $p = 5$, $n = 0$ for both signs $\sigma \in \mathbb{Z}^\times$ ($m(9) \equiv 0 \pmod{2}$ whereas $[q^0](\sigma \ell_5) = \sigma$).
  - `erratum_eq_12_counterexample` refutes Eq. (4.25) at $p = 11$, $j = 5$, $n = 0$ ($m(481) = m(32 \cdot 15 + 1) \equiv -1 \not\equiv 0 \pmod{2}$).
- **Amended formalization (`DissectionsM.lean`, `CongruencesMRS.lean`)**:
  - `dissect_two_one_mSeries_congr_two` ($\equiv \ell_6^3/\ell_2 \pmod 2$), `dissect_eight_one_mSeries_congr_two` ($\equiv \ell_4 \pmod 2$), and `dissect_thirtyTwo_one_mSeries_congr_two` ($\equiv \ell_1 \pmod 2$).
  - `theorem_4_4_i_diag_repaired` proves $\sum_{n=0}^{\infty} m(32 p^{2\alpha} n + (4p^{2\alpha}-1)/3) q^n \equiv \ell_1 \pmod{2}$ for all $\alpha \ge 0$ and primes $p \ge 5$.
  - `theorem_4_4_i_off_repaired` proves $m(32 p^{2\alpha+2} n + 32 p^{2\alpha+1} j + (4p^{2\alpha+2}-1)/3) \equiv 0 \pmod{2}$ for all $\alpha \ge 0$, primes $p \ge 5$, $1 \le j \le p - 1$, and $n \in \mathbb{N}$.

### 3. Section 4, Theorem 4.7(i) Eqs. (4.52) and (4.53) (lines 577–583 and 611–612): Constant-term factor $3$ for $5$

- **Printed statements**: For $\alpha \ge 0$, primes $p \ge 5$ with $\left(\frac{-1}{p}\right) = -1$, and $1 \le j \le p - 1$,
  - Eq. (4.52): $\sum_{n=0}^{\infty} s(24 p^{2\alpha} n + 3 p^{2\alpha}) q^n \equiv 4\ell_1\ell_4 \pmod{8}$,
  - Eq. (4.53): $s(24 p^{2\alpha+2} n + 24 p^{2\alpha+1} j + 3 p^{2\alpha+2}) \equiv 0 \pmod{8}$.
- **Note**: Line 612 in the source paper's proof correctly extracts the even terms of Eq. (4.49) to get $\sum_{n=0}^{\infty} s(24n+5) q^n \equiv 4\ell_1\ell_4 \pmod{8}$, so the coefficient in the statement should be $5 p^{2\alpha}$ (and $5 p^{2\alpha+2}$) rather than $3 p^{2\alpha}$ (and $3 p^{2\alpha+2}$). Meanwhile `dissect_six_three_sSeries_congr_four` (Eq. (4.51)) gives $\sum_{m=0}^{\infty} s(6m+3)q^m \equiv 2\psi(q^4) \pmod{4}$ (so $\sum_{n=0}^{\infty} s(24n+3)q^n \equiv 2\psi(q) \pmod{4}$), and `dissect_six_three_sSeries_congr_eight` gives $\sum_{m=0}^{\infty} s(6m+3)q^m \equiv 2\psi(q^4)\varphi(-q^3) \pmod{8}$ (yielding, for example, $s(3) \equiv 2 \pmod{8}$, $s(75) \equiv 6 \pmod{8}$, and $s(891) \equiv 4 \pmod{8}$).
- **Counterexamples (`Errata.lean`)**:
  - `erratum_eq_39_counterexample` refutes Eq. (4.52) at $\alpha = 0$, $p = 7$, $n = 0$ ($s(3) \equiv 2 \pmod{4}$, whereas $[q^0](4\ell_1\ell_4) = 4$).
  - `erratum_eq_40_counterexample` refutes Eq. (4.53) at $\alpha = 0$, $p = 11$, $j = 2$, $n = 0$ ($s(891) = s(6 \cdot 148 + 3) \equiv 4 \not\equiv 0 \pmod{8}$).
- **Amended formalization (`CongruencesMRS.lean`)**: `theorem_4_7_i_diag_repaired` and `theorem_4_7_i_off_repaired` prove the congruence family with $5 p^{2\alpha}$ and $5 p^{2\alpha+2}$.

## Source & Attribution

- **Title**: *Some New Congruences and Partition-Theoretic Interpretations for the Coefficients of Some Rogers-Ramanujan Type Identities*
- **Author(s)**: Sabi Biswas, Nipen Saikia
- **Copyright**: Copyright © 2025 Sabi Biswas, Nipen Saikia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10020v1 (`arXiv:2507.10020v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers.arxiv_2507_10020` live strictly inside `namespace Papers.arxiv_2507_10020` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) only, with zero additional axioms, zero conjectures, and zero `sorry`s.

- **Definitions & Preliminary Identities**: Formalizes Ramanujan's general theta series $f(c, d)$ (`thetaF`), specializations $\varphi(q)$ and $\psi(q)$, $q$-Pochhammer products $\ell_m = (q^m; q^m)_\infty$ (`ell`), the binomial congruences Eqs. (2.6)–(2.7), the Cui–Gu $p$-dissections of $\psi(q)$ (Eq. (2.1)) and $\ell_1$ (Eq. (2.2)), and the exact $3$-dissections Eqs. (2.3), (2.4), and (2.5). The generating series $G_k(q), H(q), T(q), M(q), R(q), S(q)$ are defined via their infinite product forms from the paper's introduction (Eqs. (1.8)–(1.13)), and the simplified $\ell_m$-quotient identities Eqs. (3.6), (4.1), (4.23), and (3.1) are derived inside Lean.
- **Partition-Theoretic Interpretations**: Formalizes the overpartition interpretation of $g_k(n)$ (for all $k \ne 0$ and $n \in \mathbb{N}$) and the $2$-colour restricted-partition interpretation of $h(n)$ (for all $n \in \mathbb{N}$).
- **Congruences & Formalization notes**: Proves all infinite families and individual congruences modulo powers of $2$ for $g_2(n)$, $h(n)$, $t(n)$, $m(n)$, $r(n)$, and $s(n)$. Three statement discrepancies in Section 4 of the preprint (Eq. (4.24), Eqs. (4.28)/(4.29)/(4.30)/(4.25), and Eqs. (4.52)–(4.53)) fail under the paper's literal printed wording; compiling Lean 4 counterexamples to those printed forms and amended theorems are included (see `## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2507_10020.lean` | Public umbrella re-exporting all paper modules |
| `Papers/arxiv_2507_10020/Defs.lean` | `ell`, `thetaF`, generating series $G_k, H, T, M, R, S$, `SeriesCongMod` API |
| `Papers/arxiv_2507_10020/Partitions.lean` | Overpartition interpretation of $g_k(n)$ and $2$-colour partition interpretation of $h(n)$ |
| `Papers/arxiv_2507_10020/Dissections.lean` | Binomial congruences Eqs. (2.6)–(2.7), $\ell_1^{-2}$ dissection, Eqs. (3.7)–(3.8), (4.13), (4.16) |
| `Papers/arxiv_2507_10020/CuiGuDissections.lean` | Cui–Gu $p$-dissections Eqs. (2.1) and (2.2), pivot `cuiGuPivot`, non-congruence lemmas |
| `Papers/arxiv_2507_10020/LemmaTwoThree.lean` | Exact $3$-dissections Eqs. (2.4) and (2.3) |
| `Papers/arxiv_2507_10020/LemmaTwoThreeC18.lean` | Exact $3$-dissection Eq. (2.5) via $2 \times 2$ matrix factorization |
| `Papers/arxiv_2507_10020/DissectionsHT.lean` | $3$-dissections Eqs. (4.14), (4.15) for $H(q)$ and repaired Eq. (4.24) for $T(q)$ |
| `Papers/arxiv_2507_10020/CuiGuInduction.lean` | Legendre non-residue divisibility and $\alpha$-inductive congruence engines |
| `Papers/arxiv_2507_10020/DissectionsM.lean` | $\psi(q)\psi(q^3)$ product identity and dissections for $M(q)$ (repaired Eqs. (4.28), (4.29), (4.31)) |
| `Papers/arxiv_2507_10020/DissectionsR.lean` | $\psi(q)\psi(-q^3)$ product identity and dissections Eqs. (4.38)–(4.40) for $R(q)$ |
| `Papers/arxiv_2507_10020/DissectionsS.lean` | Dissections Eqs. (4.45), (4.46), (4.47)–(4.51), (4.60) for $S(q)$ |
| `Papers/arxiv_2507_10020/CongruencesGHT.lean` | Infinite congruence families for $g_2(n)$, $h(n)$, and $t(n)$ |
| `Papers/arxiv_2507_10020/CongruencesMRS.lean` | Congruences and infinite families for $m(n)$, $r(n)$, and $s(n)$ (with repaired parts) |
| `Papers/arxiv_2507_10020/Errata.lean` | Compiling counterexamples to literal Eqs. (4.24), (4.28), (4.29), (4.30), (4.25), (4.52), (4.53) |
