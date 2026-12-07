# Formalization of `arXiv:2502.02535v1`: Criticality Conditions in the Derrida–Retaux Model with a Random Number of Terms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record four mathematical discrepancies encountered when formalizing Alexey Lotnikov and Anna Kotova, *Criticality conditions in the Derrida–Retaux model with a random number of terms* (`main.tex`, `arXiv:2502.02535v1`), together with concrete Lean 4 counterexamples on genuine probability measures on $\mathbb{N}$ satisfying all standing assumptions of the paper and the amended statements proved in the formalization.

---

### 1. Finite-real Lemma 1 under unbounded summand counts (`Section 3.2`, lines 124–133 and 158–218)

- **Source statement (`arXiv:2502.02535v1`, `main.tex` lines 124–133, proof lines 158–218)**: Lemma 1 asserts unconditionally (including when $N$ is unbounded, cf. line 83) that if $D_0((\mathbb{E}[N])^{1/a}, \mathbb{E}[N]) > 0$, then there exists $1 < s < (\mathbb{E}[N])^{1/a}$ such that
  $$(\mathbb{E}[N] - 1)\,\mathbb{E}[X_n s^{X_n}] - a\,\mathbb{E}[s^{X_n}] \to \infty \quad \text{as } n \to \infty,$$
  written in the proof via $F_n(s)$, $F_n'(s)$, $G(F_n(s))$, and $G'(F_n(s))$.
- **Note**: Under the paper's standing assumptions ($a \in \mathbb{N}_{>0}$, finite first moments for $X_0$ and $N$, non-constant $X_0 \ge 0$, $N \ge 1$, $\mathbb{P}(N > 1) > 0$) without an exponential-moment assumption on $N$, $G(v) = \mathbb{E}[v^N]$ can equal $+\infty$ for every $v > 1$. When $F_0(s) > 1$, both $\mathbb{E}[s^{X_1}]$ and $\mathbb{E}[X_1 s^{X_1}]$ diverge to $+\infty$ already at $n = 1$, rendering the difference $(\mathbb{E}[N] - 1)\mathbb{E}[X_n s^{X_n}] - a\mathbb{E}[s^{X_n}]$ of indeterminate form $\infty - \infty$ (and equal to $0$ under totalized Bochner integration).
- **Lean counterexample**: `Papers.arxiv_2502_02535.lemma1_counterexample_heavyTailCountMeasure` (`Papers/arxiv_2502_02535/Witnesses.lean`), using $a = 1$, non-constant $\mu_0 = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, and `Papers.arxiv_2502_02535.heavyTailCountMeasure` ($\nu(\{0\}) = 0$, $\nu(\{k\}) = 4 / (k(k + 1)(k + 2))$ for $k \ge 1$, so $\mathbb{E}[N] = 2$ and $\mathbb{P}(N > 1) = 1/3 > 0$). Here $D_0(2, 2) = 2 > 0$, yet for every $s \in (1, 2)$ neither $k \mapsto s^k$ nor $k \mapsto k s^k$ is $\mu_1$-integrable.
- **Formalized statement**: Both Theorem 1(1) and the divergence step hold in two complementary forms in `Papers/arxiv_2502_02535/Supercritical.lean`:
  1. Conditionally on $Q = 0$ (`Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero`), Lemma 2 and reverse integrability ensure finite exponential moments at all steps $n \ge 0$ for every $s < (\mathbb{E}[N])^{1/a}$, which suffices for the proof by contradiction of Theorem 1(1) (`Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos`) without assuming $N$ is bounded.
  2. Unconditionally (`Papers.arxiv_2502_02535.derridaRetauxDiscrEReal` and `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscrEReal`), writing the single integral $\mathbb{E}[((\mathbb{E}[N] - 1) X_n - a) s^{X_n}]$ in `EReal` (whose negative part is supported on the finite set $\{k : (\mathbb{E}[N] - 1) k \le a\}$) eliminates the $\infty - \infty$ indeterminacy and diverges to $\top$ unconditionally.

---

### 2. Concavity vs. convexity of $f_1(y) = a (\mathbb{E}[N])^{y/a}$ in the proof of Eq. (6) (`Section 3.2`, line 193)

- **Source step (`arXiv:2502.02535v1`, `main.tex` lines 190–198)**: To prove $y(\mathbb{E}[N] - 1) + a \ge a (\mathbb{E}[N])^{y/a}$ on $0 \le y \le a$, line 193 states that $f_1(y) = a (\mathbb{E}[N])^{y/a}$ is concave while $f_2(y) = y(\mathbb{E}[N] - 1) + a$ is linear agreeing with $f_1$ at $y = 0$ and $y = a$.
- **Note**: For $a > 0$ and $\mathbb{E}[N] > 1$, $f_1$ is strictly *convex* (not concave) on $[0, a]$, so concavity would yield the opposite inequality $f_1(y) \ge f_2(y)$. Precisely because $f_1$ is *convex* on $\mathbb{R}$, its graph lies below the secant chord $f_2$ joining $(0, a)$ and $(a, a \mathbb{E}[N])$ on $[0, a]$.
- **Lean counterexample**: `Papers.arxiv_2502_02535.not_concaveOn_mul_rpow_div` (`Papers/arxiv_2502_02535/Supercritical.lean`, valid for all $a > 0$ and $m > 1$) and its concrete specialization `Papers.arxiv_2502_02535.erratum_eq6_not_concaveOn_concrete` (`Papers/arxiv_2502_02535/Witnesses.lean`, at $a = 2$, $m = 4$).
- **Amended proof**: Eq. (6) itself is true and is proved from convexity (`Papers.arxiv_2502_02535.convexOn_mul_rpow_div`) in `Papers.arxiv_2502_02535.sub_mul_pow_nonneg_of_le` (`Papers/arxiv_2502_02535/Supercritical.lean`).

---

### 3. Strict lower threshold $X_n > a(k - 1) + 1$ in the proof of Lemma 2 (`Section 3.2`, line 238)

- **Source step (`arXiv:2502.02535v1`, `main.tex` line 238)**: The proof bounds
  $$\sum_{k=0}^{\infty} \mathbb{P}(X_n = k)\,k s^k \le \sum_{k=1}^{\infty} \mathbb{P}\bigl(a k + 1 \ge X_n > a(k - 1) + 1\bigr)\,(a k + 1)\,s^{a k + 1}.$$
- **Note**: Because $a(k - 1) + 1 \ge 1$ for every $k \ge 1$, the strict inequality $X_n > a(k - 1) + 1$ restricts the right-hand sum to events with $X_n \ge 2$ and omits the point $X_n = 1$ (from $k = 1$ on the left-hand side). Whenever $a \ge 2$ and $X_n$ is supported on $\{0, 1\}$ with $\mathbb{P}(X_n = 1) > 0$, the right-hand sum vanishes while the left-hand side is strictly positive. (The subsequent bound $s^{X_n} \le s^{a k + 1}$ also assumes $s \ge 1$, while $0 < s \le 1$ already satisfies $\mathbb{E}[X_n s^{X_n}] \le \mathbb{E}[X_n] \le a / (\mathbb{E}[N] - 1)$.)
- **Lean counterexample**: `Papers.arxiv_2502_02535.erratum_lemma2_strict_lower_sum_false` (`Papers/arxiv_2502_02535/Witnesses.lean`), with $a = 2$, $\mu_0 = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$, $\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ (giving $Q = 0$), $n = 0$, and $s = 6/5 \in (0, (\mathbb{E}[N])^{1/2})$, where the left-hand series equals $9/10$ while the strict-threshold right-hand series equals $0$.
- **Amended proof**: Partitioning $\{j \in \mathbb{N} : j \ge 1\}$ into intervals $[a m + 1, a(m + 1)]$ for $m \ge 0$ and noting that the $m = 0$ bound $\mathbb{P}(X_n \ge 1) \le \mathbb{E}[X_n] \le a / (\mathbb{E}[N] - 1)$ matches the unnumbered tail-probability bound in the proof of Lemma 2 (line 235) at $k = 0$ repairs Lemma 2 in `Papers.arxiv_2502_02535.derridaRetauxLaw_real_Ici_le_of_derridaRetauxFreeEnergy_eq_zero` and `Papers.arxiv_2502_02535.bddAbove_pgfFirstMoment_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero` (`Papers/arxiv_2502_02535/LemmaTwoTree.lean`).

---

### 4. Reversed comonotone inequality in the proof of Lemma 3 (`Section 3.3`, lines 297–298)

- **Source step (`arXiv:2502.02535v1`, `main.tex` lines 297–298)**: While deriving $v G'(v) \le M G(v)$ at $v = F_n(s) > 1$ under $N \le M$ almost surely, the proof writes
  $$v G'(v) \le \mathbb{E}[N v^N] \le \mathbb{E}[N] \cdot \mathbb{E}[v^N] \le M \cdot \mathbb{E}[v^N] = M G(v).$$
- **Note**: For $v > 1$ and non-constant $N$, Chebyshev's comonotone covariance inequality gives the strict reverse inequality $\mathbb{E}[N v^N] > \mathbb{E}[N] \cdot \mathbb{E}[v^N]$ (as already used in Section 3.2, line 165).
- **Lean counterexample**: `Papers.arxiv_2502_02535.offspringMean_mul_pgf_lt_pgfFirstMoment_binaryOffspringMeasure` (`Papers/arxiv_2502_02535/Subcritical.lean`) and `Papers.arxiv_2502_02535.erratum_lemma3_reversed_chebyshev_false` (`Papers/arxiv_2502_02535/Witnesses.lean`), with $a = 1$, $\mu_0 = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$, $\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ ($M = 2$, $Q = 0$), and $s = 2$, where $v = F_0(2) = 5/4 > 1$ satisfies $\mathbb{E}[N] \cdot \mathbb{E}[v^N] < \mathbb{E}[N v^N] \le 2\,\mathbb{E}[v^N]$.
- **Amended proof**: Because $v \ge 0$ and $N \le M$ almost surely, $N v^N \le M v^N$ holds pointwise almost surely and integrates directly to $v G'(v) \le M G(v)$ (`Papers.arxiv_2502_02535.pgfFirstMoment_le_mul_pgf_of_ae_le` in `Papers/arxiv_2502_02535/Subcritical.lean`), yielding Lemma 3 (`Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_succ_le`). (In passing, line 287 prints $1 + \frac{1}{a}$ in place of $1 + \frac{M - 1}{a}$, and the left-hand side of Eq. (7) on line 301 prints $(\mathbb{E}[N] - 1)$ instead of $(M - 1)$; both are corrected in `Papers/arxiv_2502_02535/Subcritical.lean`.)

## Source & Attribution

- **Title**: *Criticality conditions in the Derrida–Retaux model with a random number of terms*
- **Authors**: Alexey Lotnikov, Anna Kotova
- **Copyright**: Copyright © 2025 Alexey Lotnikov, Anna Kotova (retained by the original authors under the license below)
- **Source**: [https://arxiv.org/abs/2502.02535](https://arxiv.org/abs/2502.02535) (`arXiv:2502.02535v1`, dated 2025-02-04); published in *Zapiski Nauchnykh Seminarov POMI*, 2024, Vol. 535, pp. 141–149
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2502_02535.lean` and `Papers/arxiv_2502_02535/*.lean`), along with `README.md`, is an AI-generated adaptation translated and formalized from `main.tex` (`arXiv:2502.02535v1`), including the formal repairs and explicit integrability guards documented in `## Formalization Notes`.
- **Non-Endorsement**: Neither the original authors nor any copyright holders endorse or are affiliated with this adapted work.

## Overview & Scope

This formalization covers all definitions, equations, lemmas, and theorems in `main.tex` (`arXiv:2502.02535v1`), proved in Lean 4 (`v4.36.0`) with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

- **Genuine probabilistic and tree carriers**: Laws of $X_n$ and $N$ are modeled as probability measures `Measure ℕ` on `ℕ` (equipped with the discrete $\sigma$-algebra), random-sum transitions via `ProbabilityTheory.compoundRandomSumMeasure`, generating functions via `TauCeti.Probability.pgf`, and Lemma 2's depth-$k$ tree coupling directly on `(List ℕ → ℕ) × (List ℕ → ℕ)` under `(gwTreeMeasure ν).prod (gwTreeMeasure μₙ)`.
- **Truthful scope and formalization notes**:
  - In **Theorem 1(2)** and **Theorem 2(2)** (`Subcritical.lean`), the hypothesis $D_0(s_0, M) < 0$ at $s_0 = 1 + (M - 1) / a$ explicitly requires `Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ₀` because Mathlib's totalized Bochner integral returns $0$ on non-integrable functions, which would otherwise satisfy $(M - 1) \cdot 0 - a \cdot F_0(s_0) < 0$ spuriously.
  - Four mathematical discrepancies in `arXiv:2502.02535v1` proofs/statements (finite-real Lemma 1 under unbounded $N$, convexity vs. concavity in Eq. (6), strict lower threshold $X_n > a(k - 1) + 1$ in Lemma 2, and reversed Chebyshev inequality in Lemma 3) are documented with concrete compiling counterexamples and repaired proofs in `## Formalization Notes` and `Witnesses.lean`.

## Paper-to-Lean Correspondence

| Source item (`main.tex`, `arXiv:2502.02535v1`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1.1, Eq. (1) (lines 45–51) | `Papers.arxiv_2502_02535.derridaRetauxStep`, `Papers.arxiv_2502_02535.derridaRetauxLaw`, `Papers.arxiv_2502_02535.hasLaw_derridaRetauxStep_of_iIndepFun`, `Papers.arxiv_2502_02535.hasLaw_derridaRetauxStep_posPart_of_iIndepFun` | `Model.lean` |
| Section 1.1, Eq. (2) (lines 53–62) | `Papers.arxiv_2502_02535.offspringMean_ν_mul_sub_le_offspringMean_derridaRetauxStep`, `Papers.arxiv_2502_02535.offspringMean_derridaRetauxStep_le`, `Papers.arxiv_2502_02535.antitone_offspringMean_derridaRetauxLaw_div_pow`, `Papers.arxiv_2502_02535.monotone_offspringMean_derridaRetauxLaw_sub_div_pow`, `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy`, `Papers.arxiv_2502_02535.tendsto_offspringMean_derridaRetauxLaw_div_pow`, `Papers.arxiv_2502_02535.tendsto_offspringMean_derridaRetauxLaw_sub_div_pow` | `Model.lean` |
| Section 2, $D_0(s, m)$ (lines 78, 87) | `Papers.arxiv_2502_02535.derridaRetauxDiscr`, `Papers.arxiv_2502_02535.derridaRetauxDiscr_eq_derivWithin`, `Papers.arxiv_2502_02535.derridaRetauxDiscr_eq_deriv` | `GeneratingFunctions.lean` |
| Section 2, Theorem 1(1) (lines 77–79, 83) | `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos` | `Supercritical.lean` |
| Section 2, Theorem 1(2) (line 80) | `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg` (and nonstrict `..._nonpos`) | `Subcritical.lean` |
| Section 2, Theorem 2(1) (lines 85–88) | `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_singleton_eq_one_of_derridaRetauxDiscr_pos`, `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_dirac_of_derridaRetauxDiscr_pos` | `Supercritical.lean` |
| Section 2, Theorem 2(2) (lines 85–90) | `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_singleton_eq_one_of_derridaRetauxDiscr_neg`, `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_eq_zero_of_dirac_of_derridaRetauxDiscr_neg` | `Subcritical.lean` |
| Section 3.1, Eq. (3) (lines 101–107) | `Papers.arxiv_2502_02535.iteratedDeriv_comp_pgf_zero`, `Papers.arxiv_2502_02535.pgf_derridaRetauxStep_eq`, `Papers.arxiv_2502_02535.pgf_derridaRetauxStep_eq_iteratedDeriv` | `GeneratingFunctions.lean` |
| Section 3.1, Eq. (4) (lines 109–113) | `Papers.arxiv_2502_02535.pgfFirstMoment_derridaRetauxStep_eq`, `Papers.arxiv_2502_02535.derivWithin_pgf_derridaRetauxStep_Iic`, `Papers.arxiv_2502_02535.deriv_pgf_derridaRetauxStep_eq` | `GeneratingFunctions.lean` |
| Section 3.2, Eq. (5) (lines 179–180) | `Papers.arxiv_2502_02535.one_le_pgf_div_of_singleton_zero_eq_zero`, `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_ge_add`, `Papers.arxiv_2502_02535.div_pow_mul_derridaRetauxDiscr_le` | `Supercritical.lean` |
| Section 3.2, Eq. (6) (lines 183–200) | `Papers.arxiv_2502_02535.convexOn_mul_rpow_div`, `Papers.arxiv_2502_02535.not_concaveOn_mul_rpow_div`, `Papers.arxiv_2502_02535.sub_mul_pow_nonneg_of_le` | `Supercritical.lean` |
| Section 3.2, Lemma 1 (lines 124–133, 158–220) | `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero` (conditional on $Q = 0$), `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal`, `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscrEReal` (unconditional `EReal`) | `Supercritical.lean` |
| Section 3.2, Lemma 2 (lines 135–137, 223–243) | `Papers.arxiv_2502_02535.derridaRetauxTreeEval`, `Papers.arxiv_2502_02535.derridaRetauxTreeTailCount_le_derridaRetauxTreeEval`, `Papers.arxiv_2502_02535.hasLaw_derridaRetauxTreeEval`, `Papers.arxiv_2502_02535.offspringMean_pow_mul_measureReal_Ici_le`, `Papers.arxiv_2502_02535.derridaRetauxLaw_real_Ici_le_of_derridaRetauxFreeEnergy_eq_zero`, `Papers.arxiv_2502_02535.integrable_mul_pow_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero`, `Papers.arxiv_2502_02535.bddAbove_pgfFirstMoment_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero` | `LemmaTwoTree.lean` |
| Section 3.3, Eq. (7) & Lemma 3 (lines 252–254, 276–308) | `Papers.arxiv_2502_02535.sub_mul_pow_nonpos_of_ge`, `Papers.arxiv_2502_02535.pgfFirstMoment_le_mul_pgf_of_ae_le`, `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_le_add`, `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_le`, `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxLaw_succ_le` | `Subcritical.lean` |
| Section 3.3, Lemma 4 (lines 255–257, 310–332) | `Papers.arxiv_2502_02535.offspringMean_mul_pgf_le_pgfFirstMoment` (`PgfMoments.lean`), `Papers.arxiv_2502_02535.offspringMean_derridaRetauxLaw_mul_pgf_le_pgfFirstMoment`, `Papers.arxiv_2502_02535.offspringMean_le_of_derridaRetauxDiscr_nonpos` | `PgfMoments.lean`, `Subcritical.lean` |
| Intended-domain witnesses & formalization notes counterexamples | `Papers.arxiv_2502_02535.theorem1_supercritical_witness_tax_two`, `Papers.arxiv_2502_02535.theorem1_subcritical_witness_tax_two`, `Papers.arxiv_2502_02535.theorem2_supercritical_witness_tax_two`, `Papers.arxiv_2502_02535.theorem2_subcritical_witness_tax_two`, `Papers.arxiv_2502_02535.lemma1_counterexample_heavyTailCountMeasure`, `Papers.arxiv_2502_02535.erratum_eq6_not_concaveOn_concrete`, `Papers.arxiv_2502_02535.erratum_lemma2_strict_lower_sum_false`, `Papers.arxiv_2502_02535.erratum_lemma3_reversed_chebyshev_false` | `Witnesses.lean` |

## Module Structure

- `Papers/arxiv_2502_02535.lean` — Umbrella export re-exporting all seven submodules.
- `Papers/arxiv_2502_02535/Model.lean` — Law-level recurrence, random-sum sample-space bridge, first-moment bounds, and free energy $Q$.
- `Papers/arxiv_2502_02535/PgfMoments.lean` — First-moment generating weight `pgfFirstMoment`, regularity/differentiability of `pgf`, compound random-sum formulas, reverse `ENNReal` integrability, and $L^1$ comonotone covariance.
- `Papers/arxiv_2502_02535/GeneratingFunctions.lean` — Discriminant `derridaRetauxDiscr`, forward/reverse integrability propagation, and Eqs. (3)–(4).
- `Papers/arxiv_2502_02535/LemmaTwoTree.lean` — Ulam–Harris tree coupling, deterministic tail bound, and Lemma 2.
- `Papers/arxiv_2502_02535/Supercritical.lean` — Eq. (6), Eq. (5), conditional and `EReal` Lemma 1, Theorem 1(1), and Theorem 2(1).
- `Papers/arxiv_2502_02535/Subcritical.lean` — Eq. (7), Lemma 3, Lemma 4 specialization, Theorem 1(2), and Theorem 2(2).
- `Papers/arxiv_2502_02535/Witnesses.lean` — Intended-domain witnesses ($a = 2$) and self-contained formalization notes counterexamples.
- `## Formalization Notes` — Statement discrepancies and formalization notes with Lean counterexamples and amended formulations.

## Verification

Every declaration across all modules compiles cleanly with zero warnings, zero `sorry`s, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), passing `lake build`, `lake exe runLinter --no-build`, `lake exe module-system`, and `lake exe axioms --module Papers.arxiv_2502_02535`.
