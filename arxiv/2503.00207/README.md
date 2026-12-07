# Formalization of `arXiv:2503.00207`: Strict Fixed Point Problem, Stability Results and Retraction Displacement Condition for Picard Operators

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of:

> Cristina Gheorghe and Adrian Petrușel, *"Strict fixed point problem, stability results and
> retraction displacement condition for Picard operators"*, `arXiv:2503.00207`
> (https://arxiv.org/abs/2503.00207).

All theorems and proofs are formalized inside `namespace Papers.arxiv_2503_00207` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled TeX source of Cristina
Gheorghe and Adrian Petrușel, *"Strict fixed point problem, stability results and retraction
displacement condition for Picard operators"* (`arXiv:2503.00207`, `main.tex`),
together with their compiling Lean 4 counterexamples and amended theorems in
`namespace Papers.arxiv_2503_00207`.

1. **Theorem 2.1(iii) (`\label{th55}`, `main.tex` lines 156, 213–219): Denominator in the
   retraction-displacement constant when $\gamma > 0$.**
   - *Source statement*: Theorem 2.1(iii) states the retraction-displacement bound
     $$d(x, x^*) \le \frac{1 + \gamma}{(1 - \alpha - \beta)\xi} D(x, T(x))$$
     derived from line 213:
     $d(x, x^*) \le d(x, \widetilde{y}) + \alpha d(x, x^*) + \beta d(x, x^*) + \gamma d(x^*, \widetilde{y})$
     by writing $(1 - \alpha - \beta) d(x, x^*) \le (1 + \gamma) d(x, \widetilde{y})$ on line 217.
   - *Mathematical analysis*: On line 213 the last term is $\gamma d(x^*, \widetilde{y})$ rather
     than $\gamma d(x, \widetilde{y})$. Applying the triangle inequality
     $d(x^*, \widetilde{y}) \le d(x, x^*) + d(x, \widetilde{y})$ yields
     $(1 - \alpha - \beta - \gamma) d(x, x^*) \le (1 + \gamma) d(x, \widetilde{y})$, matching the
     denominator $1 - \alpha - \beta - \gamma > 0$ used by the authors in Theorem 2.3 (line 246)
     and Theorem 2.10 (line 328). When $\gamma > 0$, the denominator $(1 - \alpha - \beta)\xi$ can
     make the bound smaller than $d(x, x^*)$: on the complete metric space $X = \mathbb{R}$, the
     closed-valued operator $T(x) = \{\frac{4}{5} x\}$ with $x^* = 0$, $\alpha = 0$,
     $\beta = \frac{4}{9}$, $\gamma = \frac{4}{9}$ ($\alpha + \beta + \gamma = \frac{8}{9} < 1$)
     satisfies
     $H(T(x), T(y)) = \frac{4}{5}|x - y| = \frac{4}{9}|(x - \frac{4}{5}y) - (y - \frac{4}{5}x)| \le \beta D(x, T(y)) + \gamma D(y, T(x))$
     for all $x, y \in \mathbb{R}$, yet at $x = 1$ and $\xi = \frac{9}{10} \in (0, 1)$ we have
     $d(1, 0) = 1 > \frac{26}{45} = \frac{1 + \gamma}{(1 - \alpha - \beta)\xi} D(1, T(1))$.
   - *Formalization*: The counterexample is proved in
     `ciric_retraction_displacement_literal_counterexample`, the sharp bound with denominator
     $(1 - \alpha - \beta - \gamma)\xi$ is proved in
     `ciric_dist_strictFixedPt_le_retraction_displacement` (along with the $\gamma = 0$ corollary
     `ciric_dist_strictFixedPt_le_retraction_displacement_gamma_zero`), and the $\xi$-free bound
     $d(u, x^*) \le \frac{\beta + 1}{1 - \alpha - \beta - \gamma} D(u, T(u))$ from line 246 is
     proved in `ciric_dist_strictFixedPt_le_one_add_beta_div` (`CiricContraction.lean`).

2. **Theorem 3.2(iv)–(v) (`main.tex` lines 430–439, 470, 487): Condition $\alpha + 2\beta < 1$
   for Ostrowski stability and the strong quasi-contraction property.**
   - *Source statement*: Theorem 3.2 states conclusions (i)–(v) under the single condition
     $\alpha < 1$ (with $\alpha, \beta, \gamma \ge 0$), whereas the proofs of (iv) on line 470 and
     (v) on line 487 set $k = l = \frac{\alpha + \beta}{1 - \beta} \in (0, 1)$, which is valid if
     and only if $\alpha + 2\beta < 1$ (the hypothesis explicitly stated in Theorem 3.1(iii) on
     line 384).
   - *Mathematical analysis*: Conclusions (i) (Reich–Zaslavski well-posedness), (ii) (data
     dependence), and (iii) (Ulam–Hyers stability) hold under $\alpha < 1$ alone. However, if
     $\alpha < 1$ holds without $\alpha + 2\beta < 1$, conclusions (iv) and (v) need not hold: on
     $X = \mathbb{R}$, the operator $T(x) = \{2x\}$ has $\mathrm{SFix}(T) = \{0\}$,
     $D(x, T(x)) = |x|$, and satisfies
     $H(T(x), T(y)) = 2|x - y| \le 2|x| + 2|y| = 0 \cdot d(x, y) + 2 D(x, T(x)) + 2 D(y, T(y))$
     with $\alpha = 0 < 1$ and $\beta = \gamma = 2$, yet $v_n = 2^n$ satisfies
     $D(v_{n+1}, T(v_n)) = 0 \to 0$ while $v_n \not\to 0$, and $D(T(1), 0) = 2 > l \cdot d(1, 0)$
     for every $l \in (0, 1)$.
   - *Formalization*: Conclusions (i)–(iii) are proved under $\alpha < 1$ in
     `crr_isReichZaslavskiWellPosed`, `crr_hasStrictDataDependence`, and `crr_isUlamHyersStable`;
     the counterexample for (iv)–(v) under $\alpha < 1$ alone is proved in
     `crr_counterexample_ostrowski_and_quasiContraction_of_alpha_lt_one`; and conclusions (iv)–(v)
     are proved under $\alpha + 2\beta < 1$ in `crr_hasOstrowskiStability` and
     `crr_isMultivaluedStrongQuasiContraction` (`CiricReichRus.lean`).

3. **Theorem 3.4 (`main.tex` lines 505–514, citing Jachymski \cite{JACHYMSKI2011169}):
   Closed-valuedness of $T$.**
   - *Source statement*: Theorem 3.4 states Jachymski's theorem for $T : X \to P(X)$ (nonempty
     subsets) satisfying (i) $T(T(x)) \subseteq T(x)$ and (ii) for every $x \in X$ and
     $\varepsilon > 0$ there exists $y \in T(x)$ with $\mathrm{diam}(T(y)) < \varepsilon$.
   - *Mathematical analysis*: In Jachymski (2011, *Appl. Math. Lett.* 24(2), 169–171, Theorem 1),
     $T$ takes values in the family of nonempty closed subsets $P_{cl}(X)$ so that Cantor's
     intersection theorem applies to the nested sequence $T(x_{n+1}) \subseteq T(x_n)$. Without
     closed-valuedness, the open-interval operator on $X = \mathbb{R}$ defined by
     $T(0) = (0, 1)$ and $T(x) = (0, \min(|x|, 1))$ for $x \ne 0$ satisfies both (i) and (ii) while
     $\mathrm{SFix}(T) = \mathrm{Fix}(T) = \emptyset$.
   - *Formalization*: The counterexample without closed-valuedness is proved in
     `jachymski_counterexample_without_closedValued`, and Jachymski's theorem for
     $T : X \to P_{cl}(X)$ (`Metric.IsNonemptyClosedValued T`) is proved in
     `jachymski_strictFixedPoints_nonempty` (`StrictFixedExistence.lean`).

4. **Theorem 3.7 (`main.tex` lines 542–551, citing Tiammee and Suantai \cite{TIAMMEESUANTAI2017}):
   Quantification in condition 2).**
   - *Source statement*: Condition 2) on lines 547–548 is transcribed as: "there exists
     $\alpha \in (0, 1)$ such that for all $u \in T(x)$, there exists $v \in T(y)$ such that
     $d(u, v) \le \alpha d(x, y)$."
   - *Mathematical analysis*: For any constant multivalued operator $T(x) = [0, 1]$ on
     $X = \mathbb{R}$ (with $\psi(t) = t$ and $\theta(t) = t/2$), condition 1) holds since
     $H(T(x), T(y)) = 0$, and the literal condition 2) holds for every $x, y \in \mathbb{R}$ and
     $u \in T(x)$ by taking $v = u \in T(y)$ ($d(u, u) = 0 \le \alpha d(x, y)$), yet
     $\mathrm{SFix}(T) = \emptyset$. Replacing condition 2) by the endpoint-shrinking selection
     condition $\forall x \in X,\; \exists y \in T(x),\; H(\{y\}, T(y)) \le \alpha H(\{x\}, T(x))$
     (or $\forall v \in T(y),\; d(y, v) \le \alpha H(\{x\}, T(x))$) guarantees a Cauchy iterative
     selection sequence converging to a strict fixed point $x^* \in \mathrm{SFix}(T)$.
   - *Formalization*: The counterexample to the literal condition 2) is proved in
     `tiammee_suantai_counterexample_literal`, and the repaired strict fixed point theorem is
     proved in `tiammee_suantai_strictFixedPoints_nonempty` and
     `tiammee_suantai_strictFixedPoints_nonempty_of_forall_dist_le`
     (`StrictFixedExistence.lean`).

5. **Theorem 3.8 (`main.tex` lines 552–558, citing Espínola, Hosseini, and Nourouzi
   \cite{ESPINOLA2015}): Domain constraint on $(x_n)$ and convexity threshold $\varepsilon_0(X) = 0$
   versus $\varepsilon_0(X) \le 1$.**
   - *Source statement*: Lines 553–557 assume a Banach space $X$ with characteristic of convexity
     $\varepsilon_0(X) \le 1$, a nonempty weakly compact convex subset $C \subseteq X$, and a
     non-expansive operator $T : X \to P(X)$ (intended as $T : C \to P_{cp}(C)$ or $P_{cb}(C)$)
     for which there exists a sequence $(x_n)$ with
     $\lim_{n \to \infty} \sup_{z \in T(x_n)} \|x_n - z\| = 0$, and conclude
     $\mathrm{SFix}(T) \ne \emptyset$.
   - *Mathematical analysis*: The transcribed statement fails for two independent reasons:
     1. *Unconstrained sequence $(x_n)$*: If $(x_n)$ is not required to lie in $C$, then even on
        the Hilbert space $X = \mathbb{R}$ ($\varepsilon_0(\mathbb{R}) = 0$) with $C = [0, 1]$, the
        non-expansive singleton operator $T(x) = \{f(x)\}$ given by $f(x) = 1$ for $x \le 0$ and
        $f(x) = x + \frac{1}{x + 1}$ for $x > 0$ satisfies
        $\sup_{z \in T(n)} |n - z| = \frac{1}{n + 1} \to 0$ along $x_n = n$, while $f(x) > x$ for
        all $x \in \mathbb{R}$, so $\mathrm{SFix}(T) = \emptyset$.
     2. *Condition $\varepsilon_0(X) \le 1$ (even with $\varepsilon_0(X) < 1$, $(x_n) \subset C$,
        $T(C) \subseteq C$, and compact two-point values)*: Consider the reflexive Banach space
        $E = (\ell^2(\mathbb{N}), \|\cdot\|_c)$ renormed by
        $$\|x\|_c := \max\!\left(\frac{\sqrt{15}}{4}\|x\|_2,\; \|P(x)\|_2\right),$$
        where $P(x) := x - x_0 e_0$ is the orthogonal projection onto $\{e_0\}^\perp$. This space
        is super-reflexive with $\varepsilon_0(E) \le \frac{1}{2} < 1$, and its closed unit ball
        $C := \overline{B}(0, 1)$ is nonempty, weakly compact, and convex. Define
        $\phi(x):= \frac{1}{2\sqrt{15}}\left((1 - \|P(x)\|_2)_+ +
        \sum_{k=0}^\infty 2^{-(k+1)}|x_{k+1}|\right)$ and the compact two-point operator
        $T(x) := \{P(x),\; P(x) + \phi(x) e_0\}$. Then $T$ maps $C$ into $C$, is non-expansive on
        all of $E$ with respect to the Pompeiu–Hausdorff metric, and along $x_n := e_{n+1} \in C$
        we have $\sup_{z \in T(x_n)} \|x_n - z\|_c = \|\phi(e_{n+1}) e_0\|_c =
        \frac{1}{8} 2^{-(n+1)} \to 0$. Yet $\phi(x) > 0$ for every $x \in E$ (if $P(x) = 0$ then
        $1 - \|P(x)\|_2 = 1 > 0$; if $P(x) \ne 0$ then some $x_{k+1} \ne 0$), so $T(x)$ has
        cardinality $2$ for every $x \in E$ and $\mathrm{SFix}(T) = \emptyset$.
     3. *Adjusted formulation*: When $\varepsilon_0(E) = 0$ (equivalently, $E$ is uniformly convex) and
        $(x_n) \subset C$ lies in a nonempty weakly compact convex subset $C \subseteq E$, the
        unique asymptotic center $x^* \in C$ of $(x_n)$ is a strict fixed point of any
        non-expansive bounded-valued operator $T$ with
        $\sup_{z \in T(x_n)} \|x_n - z\| \to 0$ (matching the uniform-convexity asymptotic-center
        theorem of Espínola, Hosseini, and Nourouzi 2015).
   - *Formalization*: Counterexample 1 (unconstrained sequence) is proved in
     `espinola_hosseini_nourouzi_counterexample_unconstrained_seq` (`EspinolaTheorem.lean`);
     Counterexample 2 ($\varepsilon_0(E) \le \frac{1}{2} < 1$ with $(x_n) \subset C$,
     $T(C) \subseteq C$, and compact values) is proved in
     `espinola_hosseini_nourouzi_counterexample_characteristic_le_one`
     (`EspinolaCounterexample.lean`, together with
     `characteristicOfConvexity_renormedLpTwo_le_half` and
     `isCompact_toWeakSpace_closedBall_renormedLpTwo`); and the amended theorem on weakly compact
     convex subsets of uniformly convex Banach spaces ($\varepsilon_0(E) = 0$) is proved in
     `espinola_hosseini_nourouzi_strictFixedPoints_nonempty` and
     `espinola_hosseini_nourouzi_strictFixedPoints_inter_nonempty` (`EspinolaTheorem.lean`).

## Source & Attribution

- **Title**: *Strict fixed point problem, stability results and retraction displacement condition for Picard operators*
- **Author(s)**: Cristina Gheorghe, Adrian Petrușel
- **Copyright**: Copyright © 2025 Cristina Gheorghe, Adrian Petrușel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.00207 (`arXiv:2503.00207v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- `Papers/arxiv_2503_00207.lean`: Top-level umbrella module re-exporting all submodules.
- `Papers/arxiv_2503_00207/Defs.lean`: Foundational terminology and operators on canonical
  `Mathlib` and `PaperLib.Topology.FixedPoint.MultivaluedWellPosed` carriers:
  - Nonempty-valued ($P(X)$, `IsNonemptyValued`) and nonempty-bounded-valued ($P_b(X)$,
    `IsNonemptyBoundedValued`) predicates alongside `Metric.IsNonemptyClosedValued` ($P_{cl}(X)$),
    `Metric.IsCompactValued` ($P_{cp}(X)$), `Function.multivaluedFixedPoints` ($\mathrm{Fix}(T)$),
    `Function.strictMultivaluedFixedPoints` ($\mathrm{SFix}(T)$), and `multivaluedGraph`
    ($\mathrm{Graph}(T)$).
  - The gap functional $D(A, B)$ (`gapEDist`, `gapDist`), excess functional $e(A, B)$
    (`excessEDist`, `excessDist`), and Pompeiu–Hausdorff identity
    $H(A, B) = \max\{e(A, B), e(B, A)\}$ (`hausdorffEDist_eq_max_excessEDist`,
    `hausdorffDist_eq_max_excessDist`).
  - Sequences of successive approximations (`IsSuccessiveApproximation`), multivalued weakly Picard
    operators (`IsMWPOperator` and equivalence `isMultivaluedWeaklyPicard_iff_isMWPOperator` with
    `Metric.IsMultivaluedWeaklyPicard`, Definition 1), multivalued iterates $T^n(x)$
    (`multivaluedIterate`), multivalued Picard operators (`IsMultivaluedPicard`, Definition 2),
    $\Psi$-multivalued Picard operators (`IsPsiMultivaluedPicard`, Definition 3), and the strong
    retraction-displacement condition (`HasStrongRetractionDisplacement`).
  - Stability and well-posedness properties for $T(x) = \{x\}$: Reich–Zaslavski well-posedness
    (`IsReichZaslavskiWellPosed`), Ostrowski stability (`HasOstrowskiStability`), data dependence
    (`HasStrictDataDependence`), Ulam–Hyers stability (`IsUlamHyersStable`), and multivalued strong
    quasi-contractions (`IsMultivaluedStrongQuasiContraction`, together with uniqueness of the
    strict fixed point in `IsMultivaluedStrongQuasiContraction.strictFixedPoints_eq_singleton`).
  - Contraction predicates `IsMultivaluedCiricContraction`,
    `IsMultivaluedCiricReichRusContraction`, and `IsMultivaluedHardyRogersContraction`.
- `Papers/arxiv_2503_00207/CiricContraction.lean`: Section 2 results for multivalued Ćirić type
  contractions:
  - Theorem 2.1: uniqueness $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$
    (`ciric_fixedPoints_eq_strictFixedPoints_eq_singleton`), geometric decay and Hausdorff
    convergence of set iterates $T^n(x) \xrightarrow{H} \{x^*\}$
    (`ciric_hausdorffDist_iterate_le_pow`, `ciric_tendsto_iterate_hausdorffDist`,
    `ciric_isMultivaluedPicard`), and retraction-displacement inequality
    (`ciric_dist_strictFixedPt_le_retraction_displacement`, `ciric_isPsiMultivaluedPicard`, plus
    `ciric_retraction_displacement_literal_counterexample`).
  - Theorem 2.3: Reich–Zaslavski well-posedness (`ciric_isReichZaslavskiWellPosed`,
    `ciric_dist_strictFixedPt_le_one_add_beta_div`).
  - Lemma 2.5 & Theorem 2.6: general Cauchy–Toeplitz convolution lemma (`tendsto_cauchy_toeplitz`)
    and Ostrowski stability (`ciric_hasOstrowskiStability`).
  - Theorem 2.8, Theorem 2.10, Remark 2.11 & Theorem 2.14: data dependence
    (`ciric_hasStrictDataDependence`, `ciric_data_dependence_for_fixedPoints`), Ulam–Hyers
    stability (`ciric_isUlamHyersStable`), strong quasi-contraction property
    (`ciric_isMultivaluedStrongQuasiContraction`), and non-vacuous multivalued witnesses on
    $\mathbb{R}$.
- `Papers/arxiv_2503_00207/CiricReichRus.lean`: Section 3 results for multivalued
  Ćirić–Reich–Rus type contractions and Hardy–Rogers type contractions:
  - Theorem 3.1: uniqueness $\mathrm{Fix}(T) = \mathrm{SFix}(T) = \{x^*\}$
    (`crr_fixedPoints_eq_strictFixedPoints_eq_singleton`), retraction-displacement under
    $\alpha < 1$ (`crr_dist_strictFixedPt_le_retraction_displacement`), and Hausdorff convergence of
    set iterates under $\alpha + 2\beta < 1$ (`crr_hausdorffDist_iterate_le_pow`,
    `crr_tendsto_iterate_hausdorffDist`, `crr_isMultivaluedPicard`).
  - Theorem 3.2: Reich–Zaslavski well-posedness (`crr_isReichZaslavskiWellPosed`), data dependence
    (`crr_hasStrictDataDependence`), and Ulam–Hyers stability (`crr_isUlamHyersStable`,
    `crr_dist_strictFixedPt_le_ulamHyers_sub_beta`) under $\alpha < 1$; Ostrowski stability
    (`crr_hasOstrowskiStability`) and strong quasi-contraction
    (`crr_isMultivaluedStrongQuasiContraction`) under $\alpha + 2\beta < 1$, together with the
    counterexample `crr_counterexample_ostrowski_and_quasiContraction_of_alpha_lt_one` under
    $\alpha < 1$ alone.
  - Remark 3.3: fixed-point uniqueness, retraction-displacement, well-posedness, data dependence,
    Ulam–Hyers stability, Picard iterate convergence, Ostrowski stability, and strong
    quasi-contraction for combined Hardy–Rogers multivalued contractions.
- `Papers/arxiv_2503_00207/StrictFixedExistence.lean`: Literature sufficient conditions for
  $\mathrm{SFix}(T) \ne \emptyset$ at the end of Section 3 (Theorems 3.4–3.7):
  - Theorem 3.4 (Jachymski 2011): `jachymski_strictFixedPoints_nonempty` and counterexample
    `jachymski_counterexample_without_closedValued`.
  - Theorems 3.5 & 3.6 (Aubin–Siegel 1980): `aubin_siegel_lsc_operator_strictFixedPoints_nonempty`
    and `aubin_siegel_lsc_potential_strictFixedPoints_nonempty`.
  - Theorem 3.7 (Tiammee–Suantai 2017): `tiammee_suantai_strictFixedPoints_nonempty`,
    `tiammee_suantai_strictFixedPoints_nonempty_of_forall_dist_le`, and counterexample
    `tiammee_suantai_counterexample_literal`.
- `Papers/arxiv_2503_00207/EspinolaTheorem.lean`: Theorem 3.8 (Espínola–Hosseini–Nourouzi 2015)
  on weakly compact convex subsets of Banach spaces:
  - Characteristic of convexity $\varepsilon_0(E)$ (`characteristicOfConvexity`) built on
    `TauCeti.modulusOfConvexity`, bounds (`characteristicOfConvexity_nonneg`,
    `characteristicOfConvexity_le_two`, `characteristicOfConvexity_le_of_modulusOfConvexity_pos`),
    and equivalence with uniform convexity
    (`uniformConvexSpace_iff_characteristicOfConvexity_eq_zero`, `characteristicOfConvexity_real`).
  - Amended Theorem 3.8 for nonempty weakly compact convex subsets $C$ of uniformly convex Banach
    spaces ($\varepsilon_0(E) = 0$) via unique asymptotic centers:
    `espinola_hosseini_nourouzi_strictFixedPoints_nonempty` and
    `espinola_hosseini_nourouzi_strictFixedPoints_inter_nonempty`.
  - Counterexample 1 (unconstrained sequence $(x_n)$ on $\mathbb{R}$):
    `espinola_hosseini_nourouzi_counterexample_unconstrained_seq`.
- `Papers/arxiv_2503_00207/EspinolaCounterexample.lean`: Counterexample 2 to the literal
  $\varepsilon_0(X) \le 1$ hypothesis of Theorem 3.8 even when $(x_n) \subset C$ and
  $T(C) \subseteq C$:
  - Explicit reflexive Banach space `RenormedLpTwo` (renorming $\ell^2(\mathbb{N})$ by
    $\|x\|_c = \max(\frac{\sqrt{15}}{4}\|x\|_2, \|x - x_0 e_0\|_2)$) with
    `isCompact_toWeakSpace_closedBall_renormedLpTwo` and
    `characteristicOfConvexity_renormedLpTwo_le_half` ($\varepsilon_0 \le \frac{1}{2} < 1$).
  - Compact two-point non-expansive operator `espinolaCounterexampleMap` on the weakly compact
    convex closed unit ball $C = \overline{B}(0, 1)$ with $x_n = e_{n+1} \in C$,
    $T(C) \subseteq C$, and $\sup_{z \in T(x_n)} \|x_n - z\|_c \to 0$, yet
    $\mathrm{SFix}(T) = \emptyset$
    (`espinola_hosseini_nourouzi_counterexample_characteristic_le_one`).
- `## Formalization Notes`: Documentation of mathematical discrepancies in the source
  preprint together with compiling counterexamples and amended theorems.
