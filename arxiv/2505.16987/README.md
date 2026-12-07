# Slow Convergence of Ergodic Averages for Actions of Amenable Groups (`arXiv:2505.16987v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Valery V. Ryzhikov**, *"Slow convergence of ergodic averages for actions of amenable groups"* (`arXiv:2505.16987v2`, May 2025).

## Formalization Notes

The notes below record four statement discrepancies encountered while formalizing the compiled text of Valery V. Ryzhikov, *"Slow convergence of ergodic averages for actions of amenable groups"* (`arXiv:2505.16987v2`, `main.tex`), together with compiling Lean 4 counterexamples on genuine probability-preserving dynamical systems and the corresponding sharp formalized statements in `namespace Papers.arxiv_2505_16987`.

---

### 1. Introductory Discrete Difference Ratio and Non-Constancy Hypothesis

- **Compiled source location (`arXiv:2505.16987v2`)**: `main.tex`, lines 32–33 (English) and lines 122–123 (Russian):
  > *"If $f \neq 0$, then $\|P_N f - \int f\,\mathrm{d}m\|$ cannot be $o(1/N)$, since $\|(N+1) P_N f / N - P_{N+1} f\| = \|f\|/(N+1)$."*
- **Observation**:
  1. For $P_N f = \frac{1}{N} \sum_{i=1}^N T^i f$, cancelling $\sum_{i=1}^N T^i f$ against $P_{N+1} f = \frac{1}{N+1} \sum_{i=1}^{N+1} T^i f$ requires multiplying $P_N f$ by $\frac{N}{N+1}$ rather than $\frac{N+1}{N}$:
     \[
       \frac{N}{N+1} P_N f - P_{N+1} f = -\frac{T^{N+1} f}{N+1},
       \qquad
       \Bigl\lVert \frac{N}{N+1} P_N f - P_{N+1} f \Bigr\rVert_{L^1(m)} = \frac{\lVert f \rVert_{L^1(m)}}{N+1}.
     \]
  2. For a nonzero constant function $f \equiv c \neq 0$, $P_N f = c = \int f\,\mathrm{d}m$ for every $N \ge 1$, so $\|P_N f - \int f\,\mathrm{d}m\|_{L^1(m)} = 0 = o(1/N)$. Excluding $o(1/N)$ convergence requires that $f$ not agree $m$-almost everywhere with $\int f\,\mathrm{d}m$ (so that the centered observable $g = f - \int f\,\mathrm{d}m$ has $\|g\|_{L^1(m)} > 0$).
- **Lean counterexample**: `Papers.arxiv_2505_16987.exists_ergodic_const_isLittleO_and_literal_ratio_false` in `Papers/arxiv_2505_16987/FlowSlowConvergence.lean` (ergodic irrational rotation by $\sqrt{2}$ on $(\mathbb{R}/\mathbb{Z}, \mathrm{volume})$ with $f \equiv 1$ at $N = 1$).
- **Formalized statements**: `Papers.arxiv_2505_16987.shiftedBirkhoffAverage_mul_div_sub_succ`, `Papers.arxiv_2505_16987.MeasurePreserving.integral_abs_shiftedBirkhoffAverage_diff`, and `Papers.arxiv_2505_16987.MeasurePreserving.not_isLittleO_shiftedBirkhoffAverage_sub_integral` in `Papers/arxiv_2505_16987/FlowSlowConvergence.lean`.

---

### 2. Aperiodicity Hypothesis in Theorem 1

- **Compiled source location (`arXiv:2505.16987v2`)**: `main.tex`, Theorem 1, lines 42–53 (English) and lines 133–145 (Russian).
- **Observation**: Theorem 1 is stated for an arbitrary ergodic measure-preserving flow $T_t$ on a probability space $(X, m)$ without assuming aperiodicity of the flow, whereas the proof (`main.tex`, line 48 / line 140) invokes Rudolph's special-flow representation theorem (`[KSF]`, Chapter 11), which requires an aperiodic flow. When all orbits have period $1$, uniform averages over integer-length intervals $[0, n+1]$ equal the space average identically for every measurable set $A$ and every $n \in \mathbb{N}$. (In addition, the proof sketch contains minor typographical slips on lines 47, 48, and 53: `[-L_n, L_n]` for `[-L_k, L_k]`, symmetric difference `Δ` where the intersection $\bigcap_{-L_k \le t \le L_k} T_t V_k$ itself has measure $> (1 - \varepsilon)\,m(V_k)$, and an omitted factor of $m(A)$ when integrating $|Q_k \mathbf{1}_A - m(A)| = m(A)$ over that intersection.)
- **Lean counterexample**: `Papers.arxiv_2505_16987.exists_periodic_ergodic_flow_counterexample` in `Papers/arxiv_2505_16987/FlowSlowConvergence.lean`, using the atomless countably separated probability space $(\mathbb{R}/\mathbb{Z}, \mathrm{volume})$ with the ergodic unit-speed rotation flow $t +_v x = (t \bmod 1) + x$ and normalized Borel probability measures $\nu_n = \frac{1}{n+1}\,\mathrm{volume}|_{[0, n+1]}$, for which $P_{\nu_n} \mathbf{1}_A(x) = \mathrm{volume}(A)$ for every measurable $A \subseteq \mathbb{R}/\mathbb{Z}$, every $n \in \mathbb{N}$, and every $x \in \mathbb{R}/\mathbb{Z}$.
- **Formalized statements**: `Papers.arxiv_2505_16987.exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage` and `Papers.arxiv_2505_16987.exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage_of_ergodicVAdd` in `Papers/arxiv_2505_16987/FlowSlowConvergence.lean` (adding `[MeasureTheory.IsAperiodicVAdd ℝ X m]`).

---

### 3. Eventual Index Threshold $k \ge N$ in the Lemma

- **Compiled source location (`arXiv:2505.16987v2`)**: `main.tex`, Lemma, lines 63–68 vs. lines 71–72 (English) and lines 159–164 vs. lines 167–168 (Russian).
- **Observation**: The statement of the Lemma asserts
  \[
    \Bigl\lVert \sum_{g \in F_k} w_{g,k} T_g \mathbf{1}_A - m(A) \Bigr\rVert_{L^1(m)} > c\,m(V_k)\,m(A)
  \]
  without an explicit lower bound on $k$ under the summability assumption $\sum_k m(V_k) < \infty$, whereas the proof (`main.tex`, lines 71–72) chooses a sufficiently large $N$ and defines $V = \bigcup_{k > N} V_k$ and $A = A' \setminus V$, which ensures $A \cap V_k = \emptyset$ only for $k > N$. Without restricting to $k \ge N$ (or assuming $\sum_k m(V_k) < \min(\varepsilon, m(A'))$), an early term such as $V_0 = X$ violates the inequality at $k = 0$ whenever $\varepsilon$ is small.
- **Lean counterexample**: `Papers.arxiv_2505_16987.exists_counterexample_lemma_all_k_without_tail_threshold` in `Papers/arxiv_2505_16987/AmenableSlowConvergence.lean`, using the strictly free ergodic irrational rotation action of $\mathbb{Z}$ by $\sqrt{2} \bmod 1$ on $(\mathbb{R}/\mathbb{Z}, \mathrm{volume})$ with $c = 1/2$, $F_k = \{0, \dots, k\}$, $V_0 = \mathbb{R}/\mathbb{Z}$, $m(V_k) = 2^{-k-1}$ for $k \ge 1$ ($\sum_k m(V_k) = 3/2 < \infty$), $A' = \mathbb{R}/\mathbb{Z}$, and $\varepsilon = 1/10$.
- **Formalized statements**: `Papers.arxiv_2505_16987.exists_measurableSet_symmDiff_lt_eventually_weightedGroupAverage_gt` (eventual threshold $k \ge N$ under $\sum_k m(V_k) < \infty$) and `Papers.arxiv_2505_16987.exists_measurableSet_symmDiff_lt_forall_weightedGroupAverage_gt` (all $k \in \mathbb{N}$ under $\sum_k m(V_k) < \min(\varepsilon, m(A'))$) in `Papers/arxiv_2505_16987/AmenableSlowConvergence.lean`.

---

### 4. Atomlessness Hypothesis and Unused Parameter $A'$ in Theorem 3

- **Compiled source location (`arXiv:2505.16987v2`)**: `main.tex`, Theorem 3, lines 92–94 (English) and lines 189–191 (Russian, where the heading is printed as *"Теорема 1"*).
- **Observation**:
  1. Whereas the countable-group section specifies a standard probability space and an infinite acting group (`main.tex`, line 56), Theorem 3 states its assumptions for an ergodic automorphism $T$ of an arbitrary probability space $(X, m)$, while its proof (`main.tex`, lines 106–108) constructs Rokhlin towers $V_k = \bigsqcup_{i=1}^{h_k} T^i B_k$ of arbitrarily large height $h_k \gg n(k)$ and prescribed small measure $m(V_k) = 3 \varepsilon_k$. On a finite atomic ergodic probability space, no such subsets exist when $\varepsilon$ is smaller than the minimal atom mass.
  2. Line 92 (and line 189) includes *"and a set $A'$ of positive measure"*, carried over from Theorem 2 without appearing in the conclusion $m(Y) > 1 - \varepsilon$ or in the proof; this unused parameter is omitted from the formalized signature.
  3. Establishing the strict one-sided inequality $\frac{1}{n} \sum_{i=0}^{n-1} \tilde{f}(T^i x) - \int \tilde{f}\,\mathrm{d}m > a_n$ of line 94 (in addition to the two-sided absolute-value inequality written on line 109) for general signed $f \in L^1(X, m)$ requires distinguishing the case $m(\{f < 0\}) > 0$ — where excising towers from $X$ would increase $\int \tilde{f}\,\mathrm{d}m$ and flip the sign of the deviation unless towers are excised from a small negative-support subset $E_0 \subseteq \{f < 0\}$ — from the case $f \ge 0$ $m$-almost everywhere.
- **Lean counterexample**: `Papers.arxiv_2505_16987.exists_ergodic_atomic_counterexample_pointwise_slow` in `Papers/arxiv_2505_16987/PointwiseSlowConvergence.lean`, using the ergodic swap $x \mapsto 1 - x$ on $(\mathrm{Fin}\,2, \frac{1}{2}(\delta_0 + \delta_1))$ with $f \equiv 1$, $\varepsilon = 1/4$, and $a_n = \frac{1}{n+1}$.
- **Formalized statements**: `Papers.arxiv_2505_16987.exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_sub_integral_gt`, `Papers.arxiv_2505_16987.exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_gt`, and `Papers.arxiv_2505_16987.exists_measurableSet_measureReal_gt_ae_infinite_abs_birkhoffAverage_sub_integral_gt` in `Papers/arxiv_2505_16987/PointwiseSlowConvergence.lean` (with `[MeasureTheory.IsAtomless m]` and without the unused parameter $A'$).

## Source & Attribution

- **Title**: *Slow convergence of ergodic averages for actions of amenable groups* (Russian parallel text: *Медленная сходимость эргодических средних для действий аменабельных групп*)
- **Author**: Valery V. Ryzhikov
- **Copyright**: Copyright © 2025 Valery V. Ryzhikov, retained under the license below.
- **Source**: https://arxiv.org/abs/2505.16987 (formalized version: `arXiv:2505.16987v2`, posted May 26, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed as-is and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2505_16987/`, the umbrella module `Papers/arxiv_2505_16987.lean`, and the accompanying `README.md` files constitute an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs into Lean 4 (including explicit statement clarifications and counterexamples documented in `## Formalization Notes`). No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every formalizable definition, lemma, and theorem of the compiled preprint (`arXiv:2505.16987v2`, English text lines 21–113 and parallel Russian text lines 116–211 of `main.tex`) is formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2505_16987`, with zero `sorry`s, zero external axioms or megatheorems, and zero conditional or callback hypotheses:

- **Introductory discrete lower-bound rate & Kozlov–Treschev flow convergence** (`main.tex` lines 30–40 / 120–131): $L^1(m)$ mean ergodic convergence of $1$-indexed Birkhoff averages $P_N f = \frac{1}{N} \sum_{i=1}^N T^i f$, the exact difference identity $\frac{N}{N+1} P_N f - P_{N+1} f = -\frac{f \circ T^{N+1}}{N+1}$, impossibility of $o(1/N)$ norm convergence whenever $f$ is not $m$-almost-everywhere constant, and Kozlov–Treschev $L^1(m)$ convergence $\|P_t f - \int f\,\mathrm{d}m\|_{L^1(m)} \to 0$ as $t \to \infty$ for rescaled density-weighted averages $P_t f(x) = \int_{\mathbb{R}} h(r) f((r t) +_v x)\,\mathrm{d}r$ of ergodic measure-preserving $\mathbb{R}$-flows.
- **Theorem 1 — Slow convergence of weighted flow averages** (`main.tex` lines 42–53 / 133–145): for any aperiodic probability-preserving $\mathbb{R}$-flow on a countably separated probability space $(X, m)$, any sequence of Borel probability measures $(\nu_n)_{n \in \mathbb{N}}$ on $\mathbb{R}$, any sequence $a_n \to 0$, any measurable $A' \subseteq X$ with $m(A') > 0$, and any $\varepsilon > 0$, existence of a measurable set $A \subseteq X$ with $m(A' \triangle A) < \varepsilon$ such that $\{n \in \mathbb{N} \mid \|P_{\nu_n} \mathbf{1}_A - m(A)\|_{L^1(m)} > a_n\}$ is infinite. Continuous-time Rokhlin cross-section towers (Lind's continuous Rokhlin tower theorem, substituting for Rudolph's special-flow representation) are proved under standard Lean axioms in `PaperLib.Dynamics.Ergodic.RokhlinAlpern.ContinuousAperiodic`.
- **Ornstein–Weiss $(c, \varepsilon)$-property, Lemma, and Theorem 2 — Slow convergence for countable amenable group actions** (`main.tex` lines 56–86 / 151–183): measurable $(F, c)$-invariance $m(\bigcap_{g \in F} g \cdot V) > c\,m(V)$, Ornstein–Weiss measurable Følner castle covering and the $(c, \varepsilon)$-property for essentially free probability-preserving actions of infinite countable discrete amenable groups (`PaperLib.Dynamics.Amenable.OrnsteinWeiss`), $L^1(m)$ mean ergodic convergence along Følner sequences, the perturbation lemma for summable $(F_k, c)$-invariant sequences (both the eventual $k \ge N$ form under $\sum_k m(V_k) < \infty$ and the global $\forall k$ form when $\sum_k m(V_k) < \min(\varepsilon, m(A'))$), and Theorem 2 proving arbitrarily slow $L^1(m)$ convergence of convex-weighted averages $\sum_{g \in F_j} w_{g,j} T_g \mathbf{1}_A$ uniformly across all normalized nonnegative weight arrays.
- **Theorem 3 — Pointwise almost-everywhere slow convergence** (`main.tex` lines 92–110 / 189–208): for any ergodic measurable automorphism $T : X \simeq_{\mathrm{m}} X$ of an atomless countably separated probability space $(X, m)$, any integrable observable $f \in L^1(X, m)$ with $\neg(f =^{\mathrm{a.e.}}_m 0)$, any sequence $a_n \to 0$, and any $\varepsilon > 0$, existence of a measurable set $Y \subseteq X$ with $m(Y) > 1 - \varepsilon$ such that for $\tilde{f} = f \mathbf{1}_Y$ and $m$-almost every $x \in X$, the set $\{n \in \mathbb{N} \mid \frac{1}{n} \sum_{i=0}^{n-1} \tilde{f}(T^i x) - \int \tilde{f}\,\mathrm{d}m > a_n\}$ (and hence also the two-sided absolute-deviation set) is infinite.

Four statement clarifications and accompanying Lean counterexamples on genuine probability spaces are recorded in `## Formalization Notes`.

## Module Layout

| File | Source lines (`main.tex`) | Contents |
|:--- |:--- |:--- |
| `PaperLib/Dynamics/Amenable/OrnsteinWeiss.lean` | Lines 57–58, 75–76 / 152–153, 172–174 | Measurable $(F, c)$-invariant sets (`MeasureTheory.IsFolnerInvariantSet`), Ornstein–Weiss measurable Følner castle covering (`MeasureTheory.exists_disjoint_folnerCastle_measureReal_gt`), and the $(c, \varepsilon)$-property (`MeasureTheory.exists_isFolnerInvariantSet_measureReal_eq`). |
| `Papers/arxiv_2505_16987/FlowSlowConvergence.lean` | Lines 30–53 / 120–145 | Shifted Birkhoff averages and non-$o(1/N)$ lower bound, Kozlov–Treschev $L^1$ flow ergodic theorem, **Theorem 1** (`Papers.arxiv_2505_16987.exists_measurableSet_symmDiff_lt_infinite_weightedFlowAverage` and `..._of_ergodicVAdd`), periodic circle-flow counterexample, and irrational $2$-torus linear-flow witness. |
| `Papers/arxiv_2505_16987/AmenableSlowConvergence.lean` | Lines 56–86 / 151–183 | Weighted and uniform group averages, Følner $L^1$ mean ergodic theorem, **Lemma** (eventual $k \ge N$ and small-sum $\forall k$ forms + $k = 0$ counterexample), **Theorem 2** (`Papers.arxiv_2505_16987.exists_measurableSet_symmDiff_lt_infinite_weightedGroupAverage` and `..._of_ergodicSMul`), Følner slow-convergence corollary, and irrational circle-rotation witness. |
| `Papers/arxiv_2505_16987/PointwiseSlowConvergence.lean` | Lines 89–110 / 186–208 | Automatic aperiodicity from ergodicity and atomlessness, **Theorem 3** (one-sided `Papers.arxiv_2505_16987.exists_measurableSet_measureReal_gt_ae_infinite_birkhoffAverage_gt` and two-sided absolute-value corollary), atomic two-point swap counterexample, and irrational circle-rotation witness. |
| `Papers/arxiv_2505_16987.lean` | Full preprint (`arXiv:2505.16987v2`) | Top-level umbrella re-exporting all three paper modules and verifying joint intended-domain non-vacuity (`Papers.arxiv_2505_16987.exists_joint_slow_convergence_witnesses`). |
