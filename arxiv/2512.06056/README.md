# Diophantine Analysis of a Digital Anomaly (`arXiv:2512.06056v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Samer Seraj, *"Diophantine Analysis of a Digital Anomaly"* (`arXiv:2512.06056v1`, `2.5.tex`).

## Source & Attribution

- **Title**: *Diophantine Analysis of a Digital Anomaly*
- **Author(s)**: Samer Seraj
- **Copyright**: Copyright © 2025 Samer Seraj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06056 (`arXiv:2512.06056v1`); arXiv math.HO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

A *digital anomaly* is a quadruple $(x, y, B, k)$ of positive integers with $B \ge 2$ such that $x$ has $k$ digits in base $B$ and dividing $x$ by $y$ gives quotient $y$ with fractional part formed by the base-$B$ digits of $x$:
$$\frac{x}{y} = y + \frac{x}{B^k} \quad \bigl(\text{equivalently } x B^k = y^2 B^k + x y\bigr), \qquad B^{k-1} \le x < B^k.$$

All definitions, intermediate lemmas, parametrizations, infinite families, Baker–Wüstholz bounds, finiteness theorems, examples, and open conjectures in `arXiv:2512.06056v1` are formalized inside `namespace Papers.arxiv_2512_06056`. Three repairable source discrepancies (in Lemma 4.1, the proof of Theorem 4.3, and the proof of Theorem 4.5) are formally witnessed by standard-Lean-axioms counterexamples and repaired; see [Formalization Notes](#formalization-notes).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `TauCeti.AbcConjecture` (`TauCeti.NumberTheory.AbcConjecture`) — passed as an explicit hypothesis to `Papers.arxiv_2512_06056.finite_digitalAnomalies_of_k_ge_three_of_abc` (Theorem 4.5).
  - `Papers.arxiv_2512_06056.ConjectureKTwo` (`Papers.arxiv_2512_06056.Defs`) — open `Prop` predicate formalizing Conjecture 4.6 for $k = 2$.

## Module & Source Correspondence

| Source (`2.5.tex`, `arXiv:2512.06056v1`) | Lean Module | Key Declarations (`Papers.arxiv_2512_06056.*`) |
| :--- | :--- | :--- |
| Section 1: Definition of digital anomaly, $y < x$, $y \nmid x$, $y \ge 2$, $(5, 2, 10, 1)$ | [Defs.lean](Papers/arxiv_2512_06056/Defs.lean) | `IsDigitalAnomaly`, `isDigitalAnomaly_iff_nat`, `y_lt_x`, `not_dvd`, `two_le_y`, `example_five_two_ten` |
| Section 2, Lemma 2.1: Equivalence to Pythagorean triple $(x + 2 B^k y, 2 B^{2k}, x + 2 B^{2k})$ | [Parametrization.lean](Papers/arxiv_2512_06056/Parametrization.lean) | `eq_iff_pythagoreanTriple` |
| Section 2, Lemmas 2.2–2.6: Parity-agnostic parametrization of Pythagorean triples with even second component | [Parametrization.lean](Papers/arxiv_2512_06056/Parametrization.lean) | `classic_pythagorean_param`, `classic_pythagorean_converse`, `scaled_pythagorean_param_lt_padicValNat`, `flipped_pythagorean_param`, `flipped_pythagorean_converse`, `even_second_pythagorean_param`, `even_second_pythagorean_converse` |
| Section 2, Theorem 2.7: Unique $(t, m, n)$ parametrization of all digital anomalies | [Parametrization.lean](Papers/arxiv_2512_06056/Parametrization.lean) | `IsAnomalyParam`, `isAnomalyParam_iff_exists_sq`, `IsDigitalAnomaly.existsUnique_param`, `isDigitalAnomaly_of_param` |
| Section 2, Corollary 2.8: Bounds $B^k < \frac{mn}{(m-n)^2} \le B^{k+1}$ and $k = \lceil \log_B(\frac{mn}{(m-n)^2}) \rceil - 1$ | [Parametrization.lean](Papers/arxiv_2512_06056/Parametrization.lean) | `base_pow_bounds_of_param`, `k_eq_ceil_logb_sub_one` |
| Section 3, Theorem 3.1 & Example 3.2: Complete classification of coprime digital anomalies $(s^2 + 1, s, (s^2 + 1)s, 1)$ ($s \ge 2$) | [InfiniteFamilies.lean](Papers/arxiv_2512_06056/InfiniteFamilies.lean) | `coprime_digitalAnomaly_iff`, `coprime_digitalAnomaly_injective`, `example_coprime_s_two`, `example_coprime_s_three` |
| Section 3, Theorem 3.3 & Example 3.4: Infinite families $((s^2 + d)d^2, sd, (s^2 + d)s, 1)$ with $\gcd(x, y) = d$ for every $d > 1$ | [InfiniteFamilies.lean](Papers/arxiv_2512_06056/InfiniteFamilies.lean) | `gcd_family_isDigitalAnomaly`, `gcd_family_gcd_eq`, `gcd_family_injective`, `gcd_family_infinite`, `example_gcd_two` |
| Section 4, Lemma 4.1 (repaired) & Lemma 4.2: General and prime-logarithm Baker–Wüstholz lower bounds | [BakerBounds.lean](Papers/arxiv_2512_06056/BakerBounds.lean) | `baker_wustholz_general_lower_bound`, `baker_wustholz_general_nonvacuous`, `erratum_baker_missing_nonzero`, `special_baker_lower_bound` |
| Section 4, Theorem 4.3: Finiteness of digital anomalies for each fixed base $B \ge 2$ | [FiniteClasses.lean](Papers/arxiv_2512_06056/FiniteClasses.lean) | `finite_digitalAnomalies_of_base`, `erratum_even_base_log_half_zero` |
| Section 4, Theorem 4.5: Conditional finiteness for each fixed $k \ge 3$ assuming `TauCeti.AbcConjecture` | [FiniteClasses.lean](Papers/arxiv_2512_06056/FiniteClasses.lean) | `finite_digitalAnomalies_of_k_ge_three_of_abc`, `erratum_mn_not_dvd_base_pow` |
| Section 4, Conjecture 4.6 & $k = 2$ examples $(18, 4, 6, 2)$, $(1323, 36, 42, 2)$ | [Defs.lean](Papers/arxiv_2512_06056/Defs.lean) | `ConjectureKTwo`, `conjectureKTwo_iff`, `example_kTwo_six`, `example_kTwo_fortyTwo` |

## Formalization Notes

### 1. Missing Non-Vanishing Condition and Constant Parenthesization in Lemma 4.1

- **Source location**: `2.5.tex`, Lemma 4.1 (`\label{lem:Baker-Wustholz}`, lines 415–423, `arXiv:2512.06056v1`).
- **Discrepancy**:
  1. Lemma 4.1 omits the non-vanishing hypothesis $\Lambda \neq 0$ required by Baker and Wüstholz (1993, p. 20). Under all hypotheses stated in Lemma 4.1 (algebraic $\alpha_i \notin \{0, 1\}$, $c \neq 0$, $A_i \ge e$, $C \ge e$), choosing $u = 2$, $(\alpha_1, \alpha_2) = (2, 4)$, $(A_1, A_2) = (3, 4)$, $(c_1, c_2) = (2, -1)$, and $C = 3$ yields $\Lambda = 2 \log 2 - \log 4 = 0$, so $|\Lambda| = 0$ is not a positive real number and $\log |\Lambda|$ is undefined.
  2. Equation (4.1) prints the constant as $-16(ud)^{2(u+2)}$ rather than $-(16ud)^{2(u+2)}$, dropping the parentheses around $16$. By contrast, Lemma 4.2 (line 432) uses $-2(16u)^{2(u+2)}$ and its proof (line 439) explicitly notes that Lemma 4.2 differs from Lemma 4.1 only by the extra factor of $2$ from setting $A_i = p_i^2$.
- **Counterexample in Lean**: `Papers.arxiv_2512_06056.erratum_baker_missing_nonzero` in [BakerBounds.lean](Papers/arxiv_2512_06056/BakerBounds.lean) (proved under standard Lean axioms) verifies that $(u, \alpha, A, c, C) = (2, (2, 4), (3, 4), (2, -1), 3)$ satisfies every hypothesis stated in Lemma 4.1 while $\Lambda = 0$.
- **Repair**: Adding $\Lambda \neq 0$ and restoring the parenthesized constant $-(16ud)^{2(u+2)}$ yields a sound statement deduced from the Baker–Wüstholz theorem in `Papers.arxiv_2512_06056.baker_wustholz_general_lower_bound` ([BakerBounds.lean](Papers/arxiv_2512_06056/BakerBounds.lean)), from which Lemma 4.2 (`Papers.arxiv_2512_06056.special_baker_lower_bound`) follows directly.

### 2. Even-Base Division by $\log(p/2) = 0$ in the Proof of Theorem 4.3

- **Source location**: `2.5.tex`, Proof of Theorem 4.3 (lines 507–509, `arXiv:2512.06056v1`).
- **Discrepancy**: In the final case of the proof of Theorem 4.3, $p$ denotes the smallest prime factor of the base $B \ge 2$, and the text writes
  $$\log\!\left(\frac{p^C}{2}\right) \ge C \log\!\left(\frac{p}{2}\right) \implies \frac{C}{\log C} < \frac{4 D_B}{3 \log(p / 2)}.$$
  Whenever $B \ge 2$ is even (including the motivating decimal base $B = 10$ of Section 1), the smallest prime factor of $B$ is $p = 2$, so $\log(p/2) = \log 1 = 0$ and the division by $3\log(p/2)$ is undefined.
- **Counterexample in Lean**: `Papers.arxiv_2512_06056.erratum_even_base_log_half_zero` in [FiniteClasses.lean](Papers/arxiv_2512_06056/FiniteClasses.lean) (proved under standard Lean axioms) verifies that for the valid base $B = 10$, its smallest prime factor is $p = 2$ and $\log(p / 2) = 0$.
- **Repair**: Since $p \ge 2$ and $C \ge e > 1$, we have $\log(p^C / 2) = C \log p - \log 2 \ge (C - 1) \log 2$ (and in fact $\log n \ge (C - 1) \log 2$ in both coprime-valuation branches $v_p(m) = 0$ and $v_p(n) = 0$). Using $(C - 1) \log 2 \le \frac{4}{3} D_B \log C$ yields a valid explicit upper bound on $C$ for every base $B \ge 2$, formalized in `Papers.arxiv_2512_06056.finite_digitalAnomalies_of_base`.

### 3. Divisibility Claim $mn \mid B^k$ in the Proof of Theorem 4.5

- **Source location**: `2.5.tex`, Proof of Theorem 4.5 (line 530, `arXiv:2512.06056v1`).
- **Discrepancy**: From $B^k = m\sqrt{tn}$ and $B^{2k} = m^2 t n$, the proof infers $mn \mid B^k$. This divisibility fails in general: for the motivating digital anomaly $(x, y, B, k) = (5, 2, 10, 1)$ with unique parameters $(t, m, n) = (1, 5, 4)$ we have $mn = 20 \nmid 10 = B^k$, and for $k = 3$ with $(B, t, m, n) = (10, 1, 125, 64)$ we have $B^{2k} = 10^6 = m^2 t n$ while $mn = 8000 \nmid 1000 = B^k$.
- **Counterexample in Lean**: `Papers.arxiv_2512_06056.erratum_mn_not_dvd_base_pow` in [FiniteClasses.lean](Papers/arxiv_2512_06056/FiniteClasses.lean) (proved under standard Lean axioms) verifies both counterexamples together with the repaired divisibility $mn \mid B^{2k}$.
- **Repair**: Since $B^{2k} = m^2 t n = (mn)(mt)$, we have $mn \mid B^{2k}$, which directly yields the needed prime-factor inclusion $\mathrm{primeFactors}(mn) \subseteq \mathrm{primeFactors}(B)$ used in `Papers.arxiv_2512_06056.finite_digitalAnomalies_of_k_ge_three_of_abc`.
