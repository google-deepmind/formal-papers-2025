# Formalization of *On admissibility in post-hoc hypothesis testing* (`arXiv:2508.00770`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This file records factual discrepancies found in the compiled LaTeX source of Ben Chugg, Tyron Lardy, Aaditya Ramdas, and Peter Grünwald, *On admissibility in post-hoc hypothesis testing* (`arXiv:2508.00770`, January 2026), together with compiling Lean 4 counterexamples (proved under standard Lean axioms in `Papers/arxiv_2508_00770/Counterexamples.lean`) and the corresponding sharp amended theorems.

### 1. Observation 2.9 (`body.tex:402-405`): vanishing on $Q$-null sets

- **Source statement**: For any $\Gamma$-admissible test family $\delta$ and any $C \subseteq \mathcal{X}$ with $\sup_{Q \in \mathcal{Q}} Q(C) = 0$, $\delta(X, b) = 0$ for all $X \in C$ $P$-almost surely and all $b \in \mathcal{B}$.
- **Note**: If $\delta(X, b) = 1$ already holds $Q$-almost surely for every $b \in \mathcal{B}$, then $\delta$ has zero type-II risk for every adversary $B$ and is $\Gamma$-admissible for every $\Gamma$ (even under the standing hypothesis $\exists b, L_b(0,1) > 1$), regardless of nonzero rejection probabilities on a $Q$-null set $C$ that still stay within the type-I risk budget.
- **Counterexample**: `Papers.arxiv_2508_00770.counterexample_null_alt_all_reject` (on `Fin 2` with $P(\{0\}) = 1/3$, $P(\{1\}) = 2/3$, $Q = \delta_0$, $L(0,1) = 2 > 1$, $\delta(0) = 1$, $\delta(1) = 1/4$).
- **Formalized statement**: `Papers.arxiv_2508_00770.eq_zero_ae_of_null_under_alt` and `Papers.arxiv_2508_00770.test_eq_zero_ae_of_null_under_alt` (`Properties.lean`), proved under the sharp non-saturation hypothesis $\exists b_0 \in \mathcal{B},\, Q(\{x : \delta(x, b_0) < 1\}) > 0$.

### 2. Proposition 3.1 (`body.tex:458-461`): discrete tie-sets and non-constant $\Gamma$

- **Source statement**: The post-hoc randomized Neyman–Pearson test family $\delta(X, b) = \min\{1, (L_{b^*}(0,1)/L_b(0,1)) \phi^{\textsc{np}}(X, b^*)\}$ is $\Gamma$-admissible for any $\Gamma \supseteq \mathbf{C}$.
- **Note**: When $P(\Lambda(X) = \kappa(b^*)) > 0$, $\gamma \in (0, 1)$, and $L_{b^*}(0,1)$ is minimal among losses, redistributing mass across the tie-set $\{\Lambda = \kappa(b^*)\}$ preserves type-I risk and every constant-adversary type-II risk, while strictly reducing type-II risk for a non-constant adversary weighting the tie-set according to differing type-II losses.
- **Counterexample**: `Papers.arxiv_2508_00770.counterexample_np_discrete_tie_nonconst_gamma` (on `Fin 3` with $\Lambda(0) = 2$, $\Lambda(1) = \Lambda(2) = 1/2$, $\gamma = 1/4$, $L_0(0,1) = 2 < 4 = L_1(0,1)$, $L_0(1,0) = 10 > 1 = L_1(1,0)$, and $\Gamma = \mathbf{C} \cup \{B_0\}$).
- **Amended theorems**:
  - `Papers.arxiv_2508_00770.isGammaAdmissible_const_npPostHocTest` (`NeymanPearson.lean`): $\mathbf{C}$-admissibility holds for all $P, Q$ (including discrete tie-sets, via concavity of $e \mapsto \min\{1, e/L_b(0,1)\}$).
  - `Papers.arxiv_2508_00770.isGammaAdmissible_npPostHocTest_of_no_tie` (`NeymanPearson.lean`): $\Gamma$-admissibility holds for all $\Gamma \supseteq \mathbf{C}$ whenever $P(\Lambda(X) = \kappa) = 0 \lor \gamma = 0 \lor \gamma = 1$.
  - `Papers.arxiv_2508_00770.ae_eq_npPostHocTest_of_isGammaAdmissible` (`NeymanPearson.lean`): the converse holds unconditionally for all $P, Q$ and all $\Gamma \supseteq \mathbf{C}$.

### 3. Proposition 3.2 (`body.tex:488-492`): piecewise cutoff under plateaus in $L_b(0,1)$

- **Source statement**: For continuous $P, Q$ and any $\Gamma \supseteq \mathbf{C}$, the binary family $\varphi(X, b) = \phi^{\textsc{np}}(X, b^*)$ for $b \le b^*$ and $0$ for $b > b^*$ (Equation (3.4)) is binary $\Gamma$-admissible.
- **Note**: The standing assumption on $L_b(0,1)$ is only that $b \mapsto L_b(0,1)$ is nondecreasing. If there exists $b > b^*$ with $L_b(0,1) = L_{b^*}(0,1)$, setting $\varphi(\cdot, b) = 0$ leaves unused rejection probability at $b$ with zero extra type-I risk, so $\varphi$ is strictly dominated by rejecting whenever $L_b(0,1) \le L_{b^*}(0,1)$.
- **Counterexample**: `Papers.arxiv_2508_00770.counterexample_binary_np_plateau` (continuous linear-density model on $[0, 1]$ with $L_0(0,1) = L_1(0,1) = 2$ and $b^* = 0$).
- **Amended theorems**: `Papers.arxiv_2508_00770.isBinaryGammaAdmissible_npBinaryPostHocTest` (using the exact loss-threshold rule $\mathbf{1}\{L_b(0,1) \le L_{b^*}(0,1)\phi^{\textsc{np}}(X, b^*)\}$) and `Papers.arxiv_2508_00770.npBinaryPostHocTest_apply_eq_piecewise` (recovering the literal piecewise formula under `StrictMono L.typeI`) in `NeymanPearson.lean`.

### 4. Lemma 4.2 (`body.tex:517-520`): "if and only if" direction

- **Source statement**: For $\Gamma \supseteq \mathbf{C}$ and $\Gamma$-admissible $\delta$, $\delta(X, b_1) \ge \delta(X, b_2)$ $P$-a.s. *if and only if* $b_1 \le b_2$ (and similarly for binary test families).
- **Note**: The "only if" direction fails whenever two distinct indices $b_2 < b_1$ have equal type-I loss $L_{b_2}(0,1) = L_{b_1}(0,1)$ (or whenever $\delta(\cdot, b_1) = \delta(\cdot, b_2)$ $P$-a.s.), since $\delta(X, b_1) \ge \delta(X, b_2)$ holds $P$-a.s. while $b_1 \not\le b_2$.
- **Counterexamples**: `Papers.arxiv_2508_00770.counterexample_decreasing_in_b_converse` (binary) and `Papers.arxiv_2508_00770.counterexample_decreasing_in_b_converse_randomized` (randomized).
- **Amended theorems**: `Papers.arxiv_2508_00770.ae_antitone_of_isGammaAdmissible` and `Papers.arxiv_2508_00770.ae_antitone_of_isBinaryGammaAdmissible` (`Properties.lean`), proving the valid one-way implication $b_1 \le b_2 \implies \delta(X, b_2) \le \delta(X, b_1)$ $P$-a.s.

### 5. Compatibility for non-closed loss spans (Lemma 4.8, Theorem 5.4, Lemma 5.8, Theorem 5.13, Corollary 5.14, Lemma A.3)

- **Source statements**: `body.tex:626-629`, `body.tex:719-732`, `body.tex:841-844`, `body.tex:919-936`, and `appendix.tex:43-48` assert literal compatibility $E(X) \in \mathcal{L} \cup \{0\}$ $P$-a.s. (and attainment $\exists B^*, E_\delta(X) \ge L_{B^*(X)}(0,1)$ in Lemma A.3) without assuming that $\mathcal{L} = \{L_b(0,1) : b \in \mathcal{B}\}$ is closed in $\mathbb{R}$.
- **Note**: Even under Condition `(C2)`, $\mathcal{L}$ need not be closed (e.g., $\mathcal{L} = (1, 2) \cup (2, \infty)$ is dense in $[1, \infty)$). An e-variable taking the left-accumulation value $2 \notin \mathcal{L} \cup \{0\}$ satisfies $E_{\varphi_E} = E$ everywhere and induces a binary test family that is both $\mathbf{U}$-admissible and $\mathbf{C}$-admissible, yet fails $E(X) \in \mathcal{L} \cup \{0\}$.
- **Counterexample**: `Papers.arxiv_2508_00770.counterexample_compatibility_nonclosed` (continuous linear-density model on $[0, 1]$ with $\mathcal{L} = (1, 2) \cup (2, \infty)$ and $E(x) = 2\mathbf{1}\{x \ge 1/2\}$).
- **Amended theorems**:
  - Binary theorems (`Properties.lean`, `UniversalAdmissibility.lean`, `BinaryClassification.lean`) are proved sharply for arbitrary $\mathcal{L}$ using left-closure compatibility `IsLeftClosureCompatible` ($E(X) \in \mathcal{L}^-$ $P$-a.s.), and recover literal `IsCompatible` under `IsClosed (lossSpan L)`.
  - Randomized theorems (`ConstantAdmissibility.lean`: `isClosureCompatible_eValue_of_isGammaAdmissible_const`, `ae_infTypeILoss_le_eValue_of_isGammaAdmissible_const`) are proved sharply using closure compatibility `IsClosureCompatible` ($E_\delta(X) \in \overline{\mathcal{L}} \cup \{0\}$ $P$-a.s.) and $\inf \mathcal{L} \le E_\delta(X)$ on $\{E_\delta > 0\}$, recovering literal `IsCompatible` under `IsClosed (lossSpan L)`.

### 6. Proposition 5.6 (`body.tex:753-776`): binary Rao–Blackwellization

- **Source statement**: Given a sufficient statistic $T$ for $P$ vs $Q$ and any e-variable $E$ for $P$, $S_T = \mathbb{E}_P[E \mid \sigma(T)]$ yields a test family $\delta_{S_T}$ weakly preferable to $\delta_E$ relative to $\sigma(T)$-measurable adversaries, and "The same statement holds for the binary test families $\varphi_{S_T}$ and $\varphi_E$." The proof (`body.tex:775`) asserts that $e \mapsto L_B(1,0)\mathbf{1}\{e \ge L_B(0,1)\}$ is concave in $e$.
- **Note**: The step function $e \mapsto \mathbf{1}\{e \ge c\}$ is not concave on $[0, \infty)$ for $c > 0$. Conditioning $E$ on $\sigma(T)$ can collapse an e-variable taking values in $\{0, 2\}$ to the constant $S_T \equiv 1$, dropping binary rejection power at $L(0,1) = 2$ from $1/2$ to $0$. No downstream lemma, proposition, theorem, or corollary in the paper relies on the binary claim of Proposition 5.6.
- **Counterexample**: `Papers.arxiv_2508_00770.counterexample_rao_blackwell_binary` (proved under standard Lean axioms on a continuous product model on $[0, 1]^2$ with $P = \mathrm{Unif}([0,1]^2)$, $\mathrm{d}Q/\mathrm{d}P(x, y) = 2x$, sufficient statistic $T(x, y) = x$, $L(0,1) = 2$, and $E(x, y) = 2\mathbf{1}\{y \ge 1/2\}$, satisfying all standing hypotheses, including atomlessness of $P$ and $Q$, atomless likelihood ratio, sufficiency of $T$, and compatibility of $E$).
- **Valid randomized result**: The randomized claim of Proposition 5.6 is true and proved in `Papers.arxiv_2508_00770.isWeaklyPreferable_raoBlackwell_randomized` (`UniversalAdmissibility.lean`).

### 7. Lemma 5.7 (`body.tex:827-830`): discrete likelihood-ratio tie-sets

- **Source statement**: For general (continuous or discrete) $P, Q$, if a randomized test family $\delta$ is $\mathbf{C}$-admissible then $E_\delta$ is an increasing function of $\Lambda$ $P$-a.s. (meaning $\Lambda(x_1) \le \Lambda(x_2) \implies E_\delta(x_1) \le E_\delta(x_2)$ on a $P$-full-measure set).
- **Note**: On a discrete tie-set $\{\Lambda = \kappa\}$ of positive probability, distinct points with the same likelihood ratio $\Lambda(x_1) = \Lambda(x_2) = \kappa$ can be assigned different e-values by a $\mathbf{C}$-admissible test, so $E_\delta$ need not be a function of $\Lambda$.
- **Counterexample**: `Papers.arxiv_2508_00770.counterexample_inc_in_lr_discrete_tie` (on `Fin 3` with $\Lambda(0) = 2$, $\Lambda(1) = \Lambda(2) = 1/2$, $L(0,1) = 3/2$, $\delta(0) = \delta(1) = 1$, $\delta(2) = 0$).
- **Amended theorems**: `Papers.arxiv_2508_00770.isStrictlyIncreasingInLR_eValue_of_isGammaAdmissible_const` proves strict-inequality monotonicity ($\Lambda(x_1) < \Lambda(x_2) \implies E_\delta(x_1) \le E_\delta(x_2)$ $P$-a.s.) for all $P, Q$, and `Papers.arxiv_2508_00770.isIncreasingInLR_eValue_of_isGammaAdmissible_const` upgrades this to `IsIncreasingInLR` under `NullSingletonClass (P.map (likelihoodRatio P Q))` (`ConstantAdmissibility.lean`).

### 8. Regularity hypothesis "continuous $P$ and $Q$" (`body.tex:592, 842, 865, 921`, `appendix.tex:45, 94, 107`)

- **Source assumption**: Several continuous-case results (Lemma 5.8, Lemma 5.9, Corollary 5.10, Theorem 5.13, Corollary 5.14, Lemma A.3) assume "$P$ and $Q$ are continuous" (atomless measures) and then split positive-measure sets strictly along $\Lambda = \mathrm{d}Q/\mathrm{d}P$ or apply unique threshold decision curves.
- **Note**: Atomlessness of $P$ and $Q$ alone does not rule out atoms in the pushforward distribution $P \circ \Lambda^{-1}$ (for example, piecewise-constant densities on $[0, 1]$). When $P(\Lambda = c) > 0$, a binary $\mathbf{C}$-admissible test can split the level set $\{\Lambda = c\}$ arbitrarily, violating `IsIncreasingInLR` and admitting no decision curve.
- **Counterexample**: `Papers.arxiv_2508_00770.counterexample_atomless_PQ_atomic_LR` (atomless equivalent probability measures $P, Q$ on $[0, 1]$ with $\mathrm{d}Q/\mathrm{d}P = \frac{1}{2}\mathbf{1}\{x < 1/2\} + \frac{3}{2}\mathbf{1}\{x \ge 1/2\}$ and $L(0,1) = 4/3$).
- **Sharp regularity condition**: Formalized throughout as `[NullSingletonClass (P.map (likelihoodRatio P Q))]` (no point masses in the law of $\Lambda$ under $P$), which strictly implies `IsAtomless P` (`isAtomless_of_nullSingletonClass_map_lr` in `BinaryClassification.lean`).

## Source & Attribution

- **Title**: *On admissibility in post-hoc hypothesis testing*
- **Author(s)**: Ben Chugg, Tyron Lardy, Aaditya Ramdas, Peter Grünwald
- **Copyright**: Copyright © 2026 Ben Chugg, Tyron Lardy, Aaditya Ramdas, Peter Grünwald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.00770 (`arXiv:2508.00770v3`, January 2026); arXiv math.ST (2026), accepted to the *International Journal of Approximate Reasoning*.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all valid mathematical definitions, observations, lemmas, propositions, theorems, and corollaries in `{main,abstract,body,appendix}.tex` (`arXiv:2508.00770`)—while formally disproving the false binary claim of Proposition 5.6 and sharply repairing seven boundary or regularity discrepancies—proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`s. All declarations reside inside `namespace Papers.arxiv_2508_00770` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.IsRandomizedTest`, `ProbabilityTheory.IsEVariable`, `MeasureTheory.IsAtomless`, `MeasureTheory.Measure.rnDeriv`, `MeasureTheory.Measure.quantile`, `ProbabilityTheory.cdf`, `MeasureTheory.AnalyticSet.exists_measurable_ae_uniformization`, and `MeasureTheory.condExp`).

## Module Map

| Module | Source Sections & Results | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2508_00770.Defs` | §2, §2.1, §2.2, App. B.1 (Definitions 2.1–2.4) | Loss families, randomized & binary test families, associated e-variables $E_\delta$, type-I and type-II risk, $\mathbf{C}$ and $\mathbf{U}$ adversary classes, $\Gamma$-admissibility, and G-admissibility |
| `Papers.arxiv_2508_00770.Canonical` | §2.2, §4, §5 (Definition 4.4, canonical representations, Conditions (C1)–(C2), decision curves, Definition 5.12) | Sharp e-variables, bidirectional test/e-variable maps $\delta_E$ and $\varphi_E$, compatibility & closure-compatibility, likelihood ratios $\Lambda = \mathrm{d}Q/\mathrm{d}P$, LR-monotonicity, decision curves, and conditions `(C1)`–`(C2)` |
| `Papers.arxiv_2508_00770.Properties` | §2.1, §2.2, §4 (Observations 2.6, 2.9; Lemmas 4.1–4.3, 4.5–4.8) | Single-loss NP equivalence, null/alternative support properties, dominance (both uniform and per-scenario), antitonicity in $b$, sharpness of $E_\delta$, canonical representations, $\sup_b L_b(0,1)$ upper bound, and binary compatibility |
| `Papers.arxiv_2508_00770.RiskAdversaryBayesian` | App. B.2, App. C (Lemma B.2, Corollary B.3, Proposition C.1, App. C Lagrange multiplier prop.) | Analytic-set measurable selection identity $\mathcal{R}_P(\delta) = \sup_{B \in \mathbf{U}} \mathbb{E}_P[L_B(0,\delta(X,B))]$, composite extension, posterior post-hoc Bayes optimality, and constrained Bayes Lagrange multiplier existence |
| `Papers.arxiv_2508_00770.NeymanPearson` | §3, App. A.2–A.3, App. B.1 (Propositions 3.1–3.2, Lemma B.1, stringent admissibility) | Randomized & binary post-hoc Neyman–Pearson rules (existence, admissibility, uniqueness), $\mathbf{C}$-admissibility $\implies$ G-admissibility, and emptiness of stringent admissibility |
| `Papers.arxiv_2508_00770.UniversalAdmissibility` | §5.1, §5.2, App. A.11–A.12 (Theorem 5.1, Corollary 5.3, Theorem 5.4, Corollary 5.5, Proposition 5.6) | Randomized and binary $\mathbf{U}$-admissibility classifications under `(C1)` and `(C2)` on general standard Borel (including uncountable) loss spaces, and randomized Rao–Blackwellization along sufficient statistics |
| `Papers.arxiv_2508_00770.ConstantAdmissibility` | §5.3, App. A.1, A.13–A.16 (Lemmas A.1–A.3, Lemmas 5.7–5.9, Corollary 5.10, Remark 5.11) | Likelihood-ratio separation, randomized LR-monotonicity and closure-compatibility, monotone rearrangement via `quantile ∘ cdf ∘ Λ`, binary LR-monotonicity, and decision-curve existence/uniqueness |
| `Papers.arxiv_2508_00770.BinaryClassification` | §2.2, §5.3.1, App. A.1, A.17 (Lemmas A.4–A.5, Theorem 5.13, Corollary 5.14) | Generalized inverses, decision-curve admissibility criterion, minimal decision curves, complete binary $\mathbf{C}$-admissibility classification, single-loss NP recovery, and binary likelihood-ratio test admissibility |
| `Papers.arxiv_2508_00770.Counterexamples` | Formalization Notes & joint non-vacuity | Compiling standard-Lean-axioms counterexamples for all eight source discrepancies plus a joint intended-domain non-vacuity witness on $[0, 1]$ |

## Scope Notes

- All eight compiled-source discrepancies are documented with exact source file/line references, compiling counterexamples, and sharp amended statements in `## Formalization Notes`.
- The joint intended-domain witness `Papers.arxiv_2508_00770.nonvacuity_continuous_posthoc_model` verifies that all standing hypotheses of the continuous and standard-Borel classification theorems (`IsProbabilityMeasure`, `IsAtomless`, $P \ll Q$, $Q \ll P$, `NullSingletonClass (P.map (likelihoodRatio P Q))`, `StandardBorelSpace`, measurable losses, `HasLossGtOne`, `SatisfiesC1`, `SatisfiesC2`, and `IsClosed (lossSpan L)`) hold simultaneously on a concrete continuous model on $[0, 1]$ with uncountable loss index $\mathcal{B} = [1, \infty)$.
