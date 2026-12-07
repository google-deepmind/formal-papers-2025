# Finite Version of the $q$-Analogue of de Finetti's Theorem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of:

> **Adyan Dordzhiev**, *"Finite Version of the $q$-Analogue of de Finetti's Theorem"*, `arXiv:2506.01176v1` (`math.PR`, 2025-06-01), https://arxiv.org/abs/2506.01176.

Every definition, proposition, lemma, theorem, and corollary in the compiled preprint `arXiv:2506.01176v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `sorry`s, and zero external `megatheorem` assumptions. All project declarations reside inside `namespace Papers.arxiv_2506_01176`.

---

## Formalization Notes

The notes below record the single mathematical discrepancy identified in the compiled preprint **Adyan Dordzhiev, *"Finite Version of the $q$-Analogue of de Finetti's Theorem"*, `arXiv:2506.01176v1` (2025-06-01)**, together with its machine-checked counterexample and amended statement in [`QExchangeable.lean`](Papers/arxiv_2506_01176/QExchangeable.lean). Routine formalization conventions (such as explicit domain guards $q \in (0, 1)$, index bounds $k \le n$, and integer-indexed Gaussian $q$-binomials $\binom{n - k}{n_1 - k_1}_q = 0$ when $n_1 < k_1$) are handled directly in the signatures without being listed here.

---

### Item 1: Inversion vs. Co-Inversion Exponent Relative to $s_{n, k}$

- **Source location (`arXiv:2506.01176v1`)**:
  - `main.tex`, Section 2.1, Eq. (2.1.2) (lines 169–171):
    $$\mathbb{P}(\omega) = q^{\mathrm{inv}(\omega)} \, \mathbb{P}(s_{n, k}), \quad \omega \in C_{n, k}.$$
  - `main.tex`, Section 2.3, Proposition 2.3.1(2) (lines 247–253):
    $$e^q_k(\omega) = \begin{cases} q^{\mathrm{inv}(\omega)} \dfrac{1}{\binom{n}{k}_q}, & \text{if } \omega \in C_{n, k}, \\ 0, & \text{otherwise.} \end{cases}$$
  - `main.tex`, Section 2.3, proof of Proposition 2.3.2 (lines 286–290), asserting that the concatenation $s_{k, k_1} \cup s_{n - k, n_1 - k_1}$ has $(n_1 - k_1)(k - k_1)$ inversions and therefore equals $q^{(n_1 - k_1)(k - k_1)} e^q_{n, n_1}(s_{n, n_1})$.

- **Mathematical analysis**:
  Under Definition 1.0.2 (Eq. (1.0.3), lines 141–143),
  $$\mathbb{P}(\varepsilon_1, \dots, \varepsilon_{i-1}, \varepsilon_{i+1}, \varepsilon_i, \varepsilon_{i+2}, \dots, \varepsilon_n) = q^{\varepsilon_i - \varepsilon_{i+1}} \mathbb{P}(\varepsilon_1, \dots, \varepsilon_n),$$
  and equivalently under Eq. (2.1.1) (lines 165–167),
  $$\mathbb{P}(\sigma \cdot \omega) = q^{\mathrm{inv}(\omega) - \mathrm{inv}(\sigma \cdot \omega)} \mathbb{P}(\omega),$$
  where $\mathrm{inv}(\omega) = \#\{(i, j) : 1 \le i < j \le n \text{ and } \omega_i > \omega_j\}$ (lines 161–163) and $s_{n, k} = (1, \dots, 1, 0, \dots, 0) \in C_{n, k}$ (line 164). Because $s_{n, k}$ has the **maximum** number of inversions $\mathrm{inv}(s_{n, k}) = k(n - k)$ on $C_{n, k}$ (as noted on line 164), choosing $\sigma \in S(n)$ with $\sigma \cdot s_{n, k} = \omega$ yields
  $$\mathbb{P}(\omega) = q^{\mathrm{inv}(s_{n, k}) - \mathrm{inv}(\omega)} \mathbb{P}(s_{n, k}) = q^{k(n - k) - \mathrm{inv}(\omega)} \mathbb{P}(s_{n, k}) = q^{\mathrm{coinv}(\omega)} \mathbb{P}(s_{n, k}),$$
  where $\mathrm{coinv}(\omega) = \#\{(i, j) : 1 \le i < j \le n \text{ and } \omega_i < \omega_j\}$ satisfies $\mathrm{inv}(\omega) + \mathrm{coinv}(\omega) = k(n - k)$ on $C_{n, k}$ (matching Gnedin–Olshanski, *Ann. Probab.* **38**(6), 2010, where the reference word with zero co-inversions is $s_{n, k} = (1^k, 0^{n-k})$, whereas $q^{\mathrm{inv}(\omega)}$ is relative to $(0^{n-k}, 1^k)$).
  For instance, at $(n, k) = (2, 1)$ and any $q \in (0, 1)$, we have $s_{2, 1} = (1, 0)$ with $\mathrm{inv}(1, 0) = 1$, while $(0, 1)$ has $\mathrm{inv}(0, 1) = 0$. Definition 1.0.2 requires $\mathbb{P}(0, 1) = q^{1 - 0} \mathbb{P}(1, 0) = q \, \mathbb{P}(1, 0)$, whereas the literal formula $q^{\mathrm{inv}(\omega)} / \binom{2}{1}_q$ assigns mass $q / (1 + q)$ to $(1, 0)$ and $1 / (1 + q)$ to $(0, 1)$, giving $\mathbb{P}(0, 1) = q^{-1} \mathbb{P}(1, 0) \ne q \, \mathbb{P}(1, 0)$ and first-coordinate marginal $(e^q_{2, 1})_1(s_{1, 1}) = q / (1 + q) \ne 1 / (1 + q)$ in Proposition 2.3.2 (Eq. (2.3.3)). Likewise, $s_{k, k_1} \cup s_{n - k, n_1 - k_1}$ has **co-inversion** count $(n_1 - k_1)(k - k_1)$, which is why Proposition 2.3.2 (Eq. (2.3.3)), Section 3.2, and all subsequent rate estimates in the paper hold verbatim once $e^q_{n, k}$ is weighted by $q^{\mathrm{coinv}(\omega)} / \binom{n}{k}_q$.

- **Machine-checked counterexample (`QExchangeable.lean`)**:
  - `Papers.arxiv_2506_01176.printedExtremeQMeasure` defines the literal probability measure $\omega \mapsto q^{\mathrm{inv}(\omega)} / \binom{n}{k}_q$ on $C_{n, k}$ (`Papers.arxiv_2506_01176.isProbabilityMeasure_printedExtremeQMeasure`).
  - `Papers.arxiv_2506_01176.not_isQExchangeable_printedExtremeQMeasure` proves that for **every** $q \in (0, 1)$ (satisfying all standing assumptions of `arXiv:2506.01176v1`), `printedExtremeQMeasure q 2 1` is **not** $q$-exchangeable.
  - `Papers.arxiv_2506_01176.printedExtremeQMeasure_map_prefix_ne_first_computation` proves that for **every** $q \in (0, 1)$, the $k = 1$ prefix marginal of `printedExtremeQMeasure q 2 1` at $s_{1, 1}$ does not equal the right-hand side of Eq. (2.3.3).

- **Amended formulation (`QExchangeable.lean`)**:
  - `Papers.arxiv_2506_01176.wordInv_add_wordCoinv` proves $\mathrm{inv}(\omega) + \mathrm{coinv}(\omega) = k(n - k)$ for $\omega \in C_{n, k}$, and both `Papers.arxiv_2506_01176.sum_pow_wordInv_eq_qBinom` and `Papers.arxiv_2506_01176.sum_pow_wordCoinv_eq_qBinom` equal $\binom{n}{k}_q$.
  - `Papers.arxiv_2506_01176.isQExchangeable_iff_real_singleton_eq_splitBoolWord` proves $\mathbb{P}\{\omega\} = q^{\mathrm{coinv}(\omega)} \mathbb{P}\{s_{n, k}\}$ for all $\omega \in C_{n, k}$.
  - `Papers.arxiv_2506_01176.extremeQMeasure` defines $e^q_{n, k}(\omega) = q^{\mathrm{coinv}(\omega)} / \binom{n}{k}_q$ on $C_{n, k}$, for which `Papers.arxiv_2506_01176.isQExchangeable_extremeQMeasure`, `Papers.arxiv_2506_01176.extremePoints_qExchangeable_probabilityMeasures` (Proposition 2.3.1(2)), `Papers.arxiv_2506_01176.wordCoinv_append_splitBoolWord`, and `Papers.arxiv_2506_01176.extremeQMeasure_map_prefix_real_splitBoolWord` (Eq. (2.3.3)) hold unconditionally for all $q > 0$.

## Source & Attribution

- **Title**: *Finite Version of the $q$-Analogue of de Finetti's Theorem*
- **Author**: Adyan Dordzhiev (`aedordzhiev@gmail.com`)
- **Source**: `arXiv:2506.01176v1` (`math.PR`, submitted 2025-06-01), https://arxiv.org/abs/2506.01176 (no journal DOI supplied in the preprint metadata)
- **Copyright**: Copyright © 2025 Adyan Dordzhiev, retained under the Creative Commons Attribution 4.0 International license
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical deed: https://creativecommons.org/licenses/by/4.0/ ; legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of `CC BY 4.0` (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2506_01176/`, the umbrella module `Papers/arxiv_2506_01176.lean`, and the accompanying documentation file `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2506.01176v1`: informal LaTeX definitions, propositions, lemmas, theorems, and proofs were translated into machine-checked Lean 4 declarations (including a formalization note and counterexample in `## Formalization Notes` reconciling the co-inversion vs. inversion exponent relative to $s_{n,k}$).
- **Non-Endorsement Notice**: Nothing in this repository constitutes or implies endorsement by, or affiliation with, Adyan Dordzhiev or any other party.

---

## Mathematical Scope

- **Formalized version**: `arXiv:2506.01176v1` (`main.tex`).
- **Coverage**: Every result in Sections 1–3 of `arXiv:2506.01176v1` is formalized inside `namespace Papers.arxiv_2506_01176` on canonical measure-theoretic carriers (`MeasureTheory.Measure (Fin n → Bool)`, `MeasureTheory.Measure (ℕ → Bool)`, `MeasureTheory.ProbabilityMeasure`, `unitInterval`, and `Papers.arxiv_2506_01176.qInterval q`):
  - **Classical finite and infinite binary de Finetti background (Sections 1, 2.2, 2.3)**: infinite binary exchangeability, the classical de Finetti bijection `classicalDeFinettiEquiv` between `ProbabilityMeasure unitInterval` and exchangeable probability laws on $\{0, 1\}^\infty$ with cylinder integral formula $\int_0^1 p^k (1 - p)^{n - k} \mu(dp)$ (Eq. (1.0.1)), i.i.d. Bernoulli extreme points, finite Bernoulli mixtures $\mathbb{P}_{\mu, n}$ on $\{0, 1\}^n$, non-surjectivity of $\mu \mapsto \mathbb{P}_{\mu, n}$ for $n \ge 2$, extreme symmetric laws on $\{0, 1\}^n$, total variation distance $\|\mu - \nu\| = 2 \sup_A |\mu(A) - \nu(A)|$, and the Diaconis–Freedman finite binary de Finetti theorem ($\|\mathbb{P}_k - \mathbb{P}_{\mu, k}\| \le 4k/n$ via the Kullback–Leibler chain rule, hypergeometric variance, and Pinsker's inequality, together with a universal $1/n$ lower bound over all directing measures $\mu$ on $[0, 1]$).
  - **$q$-Exchangeability, word statistics, and finite extreme measures (Sections 1, 2.1, 2.3)**: real $q$-integers, $q$-factorials, Gaussian $q$-binomials $\binom{n}{k}_q$, finite and infinite $q$-Pochhammer symbols $(x; q)_n$ and $(x; q)_\infty$, binary word inversions $\mathrm{inv}(\omega)$ and co-inversions $\mathrm{coinv}(\omega)$, the Gaussian polynomial identity $\sum_{\omega \in C_{n,k}} q^{\mathrm{inv}(\omega)} = \sum_{\omega \in C_{n,k}} q^{\mathrm{coinv}(\omega)} = \binom{n}{k}_q$, finite and infinite $q$-exchangeability (including quasi-invariance under the finitary permutation group $S(\infty)$), the finite extreme $q$-exchangeable measures $e^q_{n, k}$ and convex-hull/extreme-point characterization, and the prefix-marginal evaluation $(e^q_{n, n_1})_k(s_{k, k_1}) = q^{(n_1 - k_1)(k - k_1)} \binom{n - k}{n_1 - k_1}_q / \binom{n}{n_1}_q$.
  - **$q$-Bernoulli laws, $\Delta_q$ mixtures, and moment determinacy (Sections 2.1, 2.3, 3.1, 3.3)**: compactness of $\Delta_q = \{1, q, q^2, \dots\} \cup \{0\} \subseteq [0, 1]$, finite and infinite $q$-Bernoulli measures $\nu^q_x$ for $x \in \Delta_q$ (constructed projectively with uniqueness and Giry measurability), the marginal evaluation $(\nu^q_{q^{n_1}})_k(s_{k, k_1}) = q^{(n_1 - k_1)(k - k_1)} (q^{n_1}; q^{-1})_{k_1}$, finite and infinite $q$-de Finetti mixtures $\mathbb{P}_{\mu, n}$ and $\mathbb{P}_\mu$, and Hausdorff/Stone–Weierstrass moment injectivity on $\Delta_q$.
  - **Finite $q$-de Finetti $O(q^n)$ rate, Gnedin–Olshanski bijection, and sharpness (Sections 2.1, 2.3, 3.1–3.4)**: exact $q$-factorial ratio identities across all index regimes, Lemma 3.1.3 (uniform $c_k(q) \, q^n$ total-variation bound between $(e^q_{n, n_1})_k$ and $(\nu^q_{q^{n_1}})_k$), Theorem 3.1.1 (finite $q$-de Finetti approximation $\|\mathbb{P}_k - \mathbb{P}_{\mu, k}\| \le c_k(q) \, q^n$ for all $k \le n$), Corollary 3.3.1 (weak-compactness derivation of surjectivity from the finite theorem), Theorem 2.1.6 and Proposition 2.3.1(1) (the Gnedin–Olshanski bijection between $q$-exchangeable probability laws on $\{0, 1\}^\infty$ and Borel probability measures on $\Delta_q$, together with the extreme-point characterization $\{\nu^q_x : x \in \Delta_q\}$), and Section 3.4 sharpness (both the matched-parameter $\tilde{c}_k(q) \, q^n$ lower bound for $k \le n_1 \le n$ and an unconditional lower bound of order $q^n$ uniformly over **every** directing probability measure $\mu$ on $\Delta_q$ when $2 \le k \le n$).

---

## Module Architecture & Source Correspondence

| Module | Contents & Source Sections (`arXiv:2506.01176v1`) | Key Declarations (`Papers.arxiv_2506_01176.*`) |
|:--- |:--- |:--- |
| [`Papers/arxiv_2506_01176/ClassicalFinite.lean`](Papers/arxiv_2506_01176/ClassicalFinite.lean) | Sections 1, 2.2, 2.3 ($q = 1$): finite prefix projections $\pi_k$, variational distance $\|\mu - \nu\|$, Bernoulli tuple laws $\nu_p$ and $[0, 1]$ mixtures $\mathbb{P}_{\mu, n}$ (Eq. (2.2.1)), finite/infinite classical extreme points, and Theorem 2.2.2 (Eq. (2.2.3), $4k/n$ upper bound and universal $1/n$ sharpness) | `finPrefixProj`, `tvDist_eq_two_mul_sSup_abs_sub`, `tvDist_fintype_eq_sum_abs_sub`, `classicalFiniteMixture`, `exists_isSymmetricTupleLaw_ne_classicalFiniteMixture`, `extremePoints_symmetricBoolProbabilityMeasures`, `extremePoints_exchangeableProbabilityMeasures_bool`, `diaconis_freedman_finite_bool`, `diaconis_freedman_finite_bool_sharp` |
| [`Papers/arxiv_2506_01176/QExchangeable.lean`](Papers/arxiv_2506_01176/QExchangeable.lean) | Sections 1, 2.1, 2.3: real $q$-analogues and $(x; q)_\infty$, inversions $\mathrm{inv}$ vs. co-inversions $\mathrm{coinv}$, Proposition 2.1.3 (Eq. (2.1.4)), finite and infinite $q$-exchangeability (Definition 1.0.2 / Eq. (1.0.3), Eq. (2.1.1), $S(\infty)$ quasi-invariance), finite extreme $q$-exchangeable laws $e^q_{n, k}$ (Proposition 2.3.1(2)), Proposition 2.3.2 (Eq. (2.3.3)), and `inv`-vs.-`coinv` counterexamples | `qPochhammerInf`, `wordInv`, `wordCoinv`, `sum_pow_wordInv_eq_qBinom`, `sum_pow_wordCoinv_eq_qBinom`, `IsQExchangeable`, `IsQExchangeableInf`, `isQExchangeableInf_iff_finitaryPerm_withDensity`, `extremeQMeasure`, `extremePoints_qExchangeable_probabilityMeasures`, `extremeQMeasure_map_prefix_real_splitBoolWord`, `not_isQExchangeable_printedExtremeQMeasure` |
| [`Papers/arxiv_2506_01176/RateEstimates.lean`](Papers/arxiv_2506_01176/RateEstimates.lean) | Sections 3.2 and 3.4 analytic/combinatorial core: positivity of real $q$-analogues, Weierstrass product bounds, exact $q$-binomial ratio factorizations (Eqs. (3.2.1), (3.2.2), (3.2.5)), uniform $c_k(q) \, q^n$ upper bounds (Eqs. (3.2.4), (3.2.7)), and Lemma 3.4.1 logarithmic lower bounds (Eq. (3.4.2)) | `guardedQBinomRatio`, `guardedQBinomRatio_eq_qPochhammer_mul_prod_div`, `abs_guardedQBinomRatio_self_sub_qPochhammer`, `zpow_mul_abs_guardedQBinomRatio_sub_qPochhammer`, `qFiniteRateConst`, `sum_qBinom_mul_zpow_abs_guardedQBinomRatio_sub_le`, `one_sub_prod_div_prod_ge_pow`, `qSharpLowerConst`, `qSharpLowerConst_mul_pow_le_sum_qBinom_mul_zpow_abs` |
| [`Papers/arxiv_2506_01176/QBernoulli.lean`](Papers/arxiv_2506_01176/QBernoulli.lean) | Sections 2.1, 2.3, 3.1, 3.3: compact carrier $\Delta_q$, finite and infinite $q$-Bernoulli laws $\nu^q_x$ (Eq. (2.1.5)), Proposition 2.3.2 (Eq. (2.3.4)), finite and infinite $q$-de Finetti mixtures $\mathbb{P}_{\mu, n}$ and $\mathbb{P}_\mu$ (Eq. (2.1.7)), and moment injectivity on $\Delta_q$ | `qInterval`, `isCompact_qInterval`, `qBernoulliFinite`, `qBernoulliFinite_map_finPrefixProj_real_splitBoolWord`, `qBernoulliInf`, `eq_qBernoulliInf_of_cylinder_splitBoolWord`, `qDeFinettiMixtureFinite`, `qDeFinettiMixtureInf`, `qDeFinettiMixtureInf_injective` |
| [`Papers/arxiv_2506_01176/FiniteApproximation.lean`](Papers/arxiv_2506_01176/FiniteApproximation.lean) | Sections 1, 2.1, 2.3, 3.1, 3.3, 3.4: classical infinite binary de Finetti bijection (Eq. (1.0.1)), exact discrete TV expansion, Lemma 3.1.3 (Eq. (3.1.4)), Theorem 3.1.1 (Eq. (3.1.2)), Corollary 3.3.1 (surjectivity via weak compactness), Theorem 2.1.6 (Eq. (2.1.7)), Proposition 2.3.1(1) ($q$-exchangeable extreme points on $\{0, 1\}^\infty$), and Proposition 3.4.6 (Eq. (3.4.7)) + universal $\mu$-sharpness (Section 3.4) | `classicalMixtureInf`, `classicalMixtureInf_real_cylinder_splitBoolWord`, `classicalDeFinettiEquiv`, `tvDist_extremeQMeasure_qBernoulliFinite_eq`, `tvDist_extremeQMeasure_qBernoulliFinite_le`, `exists_qDeFinettiMixtureFinite_tvDist_le`, `exists_qDeFinettiMixtureInf_eq`, `existsUnique_qDeFinettiMixtureInf`, `qDeFinettiEquiv`, `extremePoints_qExchangeableInf_probabilityMeasures`, `qSharpLowerConst_mul_pow_le_tvDist_extremeQMeasure`, `qDeFinettiFinite_rate_sharp_forall_measure` |
| [`Papers/arxiv_2506_01176.lean`](Papers/arxiv_2506_01176/) | Top-level paper umbrella re-exporting all five modules | — |

---

## Verification Commands

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2506_01176
```
