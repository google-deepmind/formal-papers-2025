# Weakly Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of all definitions, lemmas, theorems, corollaries, remarks, and examples from
Alemayehu Negash and Meaza Bogale, *"Weakly Compatible Mappings and Common Fixed Points Under
Generalized Contractive Conditions"* (`arXiv:2507.00035v1`), verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Weakly Compatible Mappings and Common Fixed Points Under Generalized Contractive Conditions*
- **Author(s)**: Alemayehu Negash, Meaza Bogale
- **Copyright**: Copyright © 2025 Alemayehu Negash, Meaza Bogale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00035 (`arXiv:2507.00035v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, theorem, corollary, remark, and example in Sections 1–4 of
  `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex` (`arXiv:2507.00035v1`) is formalized
  inside `namespace Papers.arxiv_2507_00035` under standard Lean axioms only (`propext`,
  `Classical.choice`, `Quot.sound`).
- Canonical shared carriers from `Mathlib` and `PaperLib` are used throughout (`MetricSpace`,
  `Function.fixedPoints`, `Function.WeaklyCompatible`, `Function.MetricCompatible`, `IsComplete`,
  `closure`, `UpperSemicontinuousOn`, `ContinuousOn`, `MonotoneOn`).
- Minor source discrepancies in `arXiv:2507.00035v1` (boundary condition $\varphi(0) = 0$ in
  Lemma 2.10 and Theorem 2.4; range of $c_1$ in Remark 3.7; closure vs. image inclusion in
  Example 3.9; omitted range inclusion $T^m(K) \subseteq f(K)$ in Theorem 4.1; $T^2$ formula in
  Examples 4.2 and 4.4) are accompanied by formal counterexamples and sharp repairs documented in
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2507_00035/Defs.lean` | §§1–4 Definitions | `fixedPointsOn`, `coincidencePointsOn`, `WeaklyCompatibleOn`, `Compatible`, `CompatibleOn`, `ReciprocalContinuous`, `ReciprocalContinuousOn`, `IsControlFunction`, `IsUSCControlFunction`, `IsFContraction`, `IsFGBoydWongContractionOn`, `IsGeneralizedFGContractionOn`, `hybridMax`, `hybridMaxSwap`, `negashBogaleMinMax`, `pairMax`, `seqPairMax` |
| `Papers/arxiv_2507_00035/Introduction.lean` | §1 Introduction | `Compatible.weaklyCompatible`, `exists_weaklyCompatible_not_compatible`, `ReciprocalContinuous.of_continuous`, `exists_reciprocalContinuous_not_continuous`, `theorem_1_1_jungck_unique_common_fixed_point`, `theorem_1_1_jungck_iff`, `theorem_1_2_singh`, `theorem_1_5_babu_et_al`, `theorem_1_6_som`, `theorem_1_7_babu_et_al`, `theorem_1_8_babu_et_al` |
| `Papers/arxiv_2507_00035/ControlLemmas.lean` | §2 Lemmas & §3 Engine | `lemma_2_8_usc_lt_continuous`, `lemma_2_9_continuous_control`, `lemma_2_10_usc_control_pos`, `lemma_2_10_usc_control`, `errata_lemma_2_10_counterexample_at_zero`, `IsControlFunction.antitone_and_tendsto_zero`, `exists_alternating_picard_seq`, `cauchySeq_alternating_picard_of_hybridMax_control`, `exists_coincidence_of_hybridMax_control`, `unique_commonFixedPt_of_hybridMax_control`, `unique_commonFixedPt_of_pairMax_control`, `unique_commonFixedPt_of_pairMax_control_image_subset` |
| `Papers/arxiv_2507_00035/Preliminaries.lean` | §2 Preliminaries | `theorem_2_3_al_thagafi`, `errata_theorem_2_4_counterexample_at_zero`, `theorem_2_4_zhang_et_al_coincidence`, `theorem_2_4_zhang_et_al`, `theorem_2_6_song_coincidence`, `theorem_2_6_song`, `remark_2_7_eq_2_7_4_implies_2_2_1`, `remark_2_7_eq_2_7_4_both_substitutions`, `remark_2_7_eq_2_7_5_implies_2_5_1`, `remark_2_7_eq_2_7_5_monotone_decay` |
| `Papers/arxiv_2507_00035/MainResults.lean` | §3 Main Results | `theorem_3_1`, `corollary_3_2_usc`, `example_3_3`, `corollary_3_4`, `remark_3_5`, `example_3_6`, `remark_3_7_example_3_6_fails_1_7`, `remark_3_7_small_c1_implies_3_4`, `errata_remark_3_7_counterexample_1_7_not_implies_3_4`, `example_3_9`, `example_3_9_closure_not_subset`, `remark_3_8_completeness_essential_strict` |
| `Papers/arxiv_2507_00035/AdditionalResults.lean` | §4 Additional Results | `errata_theorem_4_1_counterexample_without_inclusion`, `theorem_4_1_iterate`, `theorem_4_1`, `errata_example_4_2_iterated_formula`, `example_4_2`, `errata_example_4_4_counterexample`, `remark_4_3_repaired_example_4_4`, `theorem_4_5`, `remark_4_6`, `remark_4_6_som_from_theorem_4_5`, `example_4_7` |
| `Papers/arxiv_2507_00035.lean` | Top-level export | Re-exports all six submodules above. |

## Verification

Build and audit this paper with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_00035'
lake exe axioms --module 'Papers.arxiv_2507_00035'
```

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex`
(`arXiv:2507.00035v1`) during formalization, together with formal counterexamples and repairs
proved under standard Lean axioms.

### 1. Lemma 2.10: Boundary Value at $t = 0$

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:249-255` (`\label{lem 2.10}`,
  `arXiv:2507.00035v1`).
- **Discrepancy**: Lemma 2.10 assumes only that $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ is upper
  semicontinuous with $\varphi(t) < t$ for all $t > 0$, and asserts the existence of a monotonically
  increasing continuous function $\psi : \mathbb{R}_+ \to \mathbb{R}_+$ with
  $\varphi(t) \le \psi(t)$ for all $t \in \mathbb{R}_+$ and $\psi(t) < t$ for all $t > 0$. Any
  monotone continuous function $\psi : [0, \infty) \to [0, \infty)$ satisfying $\psi(t) < t$ for
  $t > 0$ necessarily satisfies $\psi(0) = 0$, whereas upper semicontinuity alone allows
  $\varphi(0) > 0$.
- **Counterexample**: `Papers.arxiv_2507_00035.errata_lemma_2_10_counterexample_at_zero`
  (`ControlLemmas.lean`) constructs $\varphi = \mathbf{1}_{\{0\}}$, which is upper semicontinuous
  on $[0, \infty)$ with $\varphi(t) = 0 < t$ for $t > 0$, and proves that no control function
  $\psi$ satisfies $\varphi(t) \le \psi(t)$ for all $t \ge 0$.
- **Repair**: The paper's proof via Lemmas 2.8 and 2.9 establishes majorization on $(0, \infty)$
  (`Papers.arxiv_2507_00035.lemma_2_10_usc_control_pos`), and on all of $[0, \infty)$ under the
  explicit hypothesis $\varphi(0) = 0$ (`Papers.arxiv_2507_00035.lemma_2_10_usc_control`). Notably,
  Corollary 3.2 (`Papers.arxiv_2507_00035.corollary_3_2_usc`) holds as literally stated without
  assuming $\varphi(0) = 0$, because `negashBogaleMinMax T f g x y = 0` forces $Tx = Ty$.

### 2. Theorem 2.4: Boundary Value $\varphi(0) = 0$

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:178-187` (`\label{thrm 2.4}`,
  `arXiv:2507.00035v1`).
- **Discrepancy**: Definition 2.2 (`Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:162-168`)
  and Theorem 2.4 omit the boundary condition $\varphi(0) = 0$ (and line 179 prints `$f(X)$` in
  place of `$f(K)$`). Without $\varphi(0) = 0$, an upper semicontinuous $\varphi$ with
  $\varphi(0) > 0$ permits $d(Tx, Ty) > 0$ whenever $fx = gy$, invalidating both conclusions (i)
  and (ii) of Theorem 2.4.
- **Counterexample**: `Papers.arxiv_2507_00035.errata_theorem_2_4_counterexample_at_zero`
  (`Preliminaries.lean`) takes $K = \{0, 1\} \subseteq \mathbb{R}$, $T(0) = 1$, $T(1) = 0$,
  $f = \mathrm{id}$, $g = T$, and $\varphi = \mathbf{1}_{\{0\}}$. All literal hypotheses of
  Theorem 2.4 hold (including completeness of $\overline{T(K)}$, $f(K)$, and $g(K)$ and weak
  compatibility of $(T, f)$ and $(T, g)$), yet neither a coincidence pair nor a common fixed point
  exists.
- **Repair**: Adding $\varphi(0) = 0$ (and reading $f(K)$ for $f(X)$) yields both parts of
  Theorem 2.4 (`Papers.arxiv_2507_00035.theorem_2_4_zhang_et_al_coincidence` and
  `Papers.arxiv_2507_00035.theorem_2_4_zhang_et_al`).

### 3. Remark 3.7: Relationship Between Inequalities (1.7.2) and (3.4.1)

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:527-529`
  (`arXiv:2507.00035v1`).
- **Discrepancy**: Remark 3.7 states that Theorem 1.7 follows as a corollary to Corollary 3.4
  because inequality (1.7.2) (misprinted as `(1.7.1)`) implies inequality (3.4.1). Because
  $\max\{d(Tx, fy), d(Ty, fx)\}$ can equal $2 \cdot \frac{1}{2}[d(Tx, fy) + d(Ty, fx)]$ when one
  term vanishes, inequality (1.7.2) does not imply (3.4.1) for $c_1 \in [1/2, 1)$. (In addition,
  line 528 writes `$r > 0$` where `$c_1 \in [0, 1)$` is intended.)
- **Counterexample**: `Papers.arxiv_2507_00035.errata_remark_3_7_counterexample_1_7_not_implies_3_4`
  (`MainResults.lean`) takes $K = \{0, 1, 2\} \subseteq \mathbb{R}$, $f = \mathrm{id}$,
  $T(0) = 0$, $T(1) = 0$, $T(2) = 1$. Every hypothesis of Theorem 1.7 holds with $c_1 = 1/2$, yet
  at $(x, y) = (1, 2)$ one has $d(T1, T2) = 1 = \mathrm{pairMax}(T, f, 1, 2)$, so no control
  function $\varphi$ satisfies (3.4.1).
- **Repair**: For $c_1 \in [0, 1/2)$, inequality (1.7.2) does imply (3.4.1) with
  $\varphi(t) = 2 c_1 t$ (`Papers.arxiv_2507_00035.remark_3_7_small_c1_implies_3_4`). Theorem 1.7
  itself remains true for all $c_1 \in [0, 1)$ and is proved directly via finite orbit-window
  diameters in `Papers.arxiv_2507_00035.theorem_1_7_babu_et_al`.

### 4. Example 3.9: Closure Inclusion vs. Image Inclusion

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:535-549`
  (`arXiv:2507.00035v1`).
- **Discrepancy**: On $X = \{0\} \cup \{2^{-n} : n \in \mathbb{N}\}$, the maps $T$ and $f$ satisfy
  $T(X) \subseteq f(X)$ (the relaxed inclusion of Remark 3.5) with neither $T(X)$ nor $f(X)$
  complete, and have no common fixed point (`Papers.arxiv_2507_00035.example_3_9`). However,
  Corollary 3.4's literal hypothesis $\overline{T(X)} \subseteq f(X)$ fails at $0$, since
  $0 \in \overline{T(X)} \setminus f(X)$ (`Papers.arxiv_2507_00035.example_3_9_closure_not_subset`).
- **Repair**: Removing $0$ from the ambient space to work on $X' = \{2^{-n} : n \in \mathbb{N}\}$
  with $Tx = x/4$ and $fx = x/2$ satisfies $\overline{T(X')} = T(X') \subseteq f(X')$, weak
  compatibility, and (3.4.1) with $\varphi(t) = \frac{1}{2} t$, while neither $\overline{T(X')}$
  nor $f(X')$ is complete and no common fixed point exists
  (`Papers.arxiv_2507_00035.remark_3_8_completeness_essential_strict`).

### 5. Theorem 4.1: Omitted Range-Inclusion Hypothesis $T^m(K) \subseteq f(K)$

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:554-565` (`\label{thrm 4.1}`,
  `arXiv:2507.00035v1`).
- **Discrepancy**: The statement of Theorem 4.1 omits the range-inclusion hypothesis
  $T^m(K) \subseteq f(K)$, even though the proof (line 568) applies Corollary 3.4 to $(T^m, f)$ and
  Examples 4.2 and 4.4 (lines 658 and 689) explicitly verify $T^2(K) \subset f(K)$. Without
  $T^m(K) \subseteq f(K)$, Theorem 4.1 fails.
- **Counterexample**: `Papers.arxiv_2507_00035.errata_theorem_4_1_counterexample_without_inclusion`
  (`AdditionalResults.lean`) takes $K = \{0, 1\} \subseteq \mathbb{R}$, $T \equiv 0$, $f \equiv 1$,
  $m = 1$, and $\varphi(t) = \frac{1}{2} t$. Every stated hypothesis of Theorem 4.1 holds, yet
  $F(T^1) \cap F(f) = \emptyset$.
- **Repair**: Adding $T^m(K) \subseteq f(K)$ yields both parts of Theorem 4.1
  (`Papers.arxiv_2507_00035.theorem_4_1_iterate` and `Papers.arxiv_2507_00035.theorem_4_1`).

### 6. Example 4.2: Formula for $T^2$ on $[1/3, 15/23)$

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:646-658`
  (`arXiv:2507.00035v1`).
- **Discrepancy**: Line 652 asserts $T^2(x) = x$ for all $x \in [1/3, 23/15]$ (and line 658 prints
  set braces `\{1/3, 23/15\}` and `\{1/3, 22/12\}` where intervals are intended). For
  $x \in [1/3, 15/23)$, however, $T(x) = 1/x \in (23/15, 3]$, so $T^2(x) = T(1/x) = 1 \neq x$.
- **Verification & Status**: `Papers.arxiv_2507_00035.errata_example_4_2_iterated_formula`
  (`AdditionalResults.lean`) proves that $T^2(1/3) = 1 \neq 1/3$ and establishes the exact formula
  $T^2(x) = x$ on $[15/23, 23/15]$ and $T^2(x) = 1$ elsewhere, giving $T^2(K) = [15/23, 23/15]$.
  All substantive conclusions of Example 4.2 still hold for the actual iterate $T^2$ and are proved
  in `Papers.arxiv_2507_00035.example_4_2`.

### 7. Example 4.4: Formula for $T^2$ and Failure of Contractive Inequality (4.1.1)

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:665-704`
  (`arXiv:2507.00035v1`).
- **Discrepancy**: Line 685 asserts $T^2(x) = x$ for all $x \in [1, 2]$ and line 689 claims that
  $(T^2, f)$ satisfies inequality (4.1.1) with $\varphi(t) = \frac{2}{3} t$. In fact, for every
  $x \in (1, 2]$, $T(x) = 1/x \in [1/2, 1) \subset (1/3, 1)$, so $T^2(x) = T(1/x) = 2 \neq x$.
  Consequently, at $(x, y) = (1, 3/2)$, $d(T^2(1), T^2(3/2)) = 1 > 7/8 =
  \mathrm{pairMax}(T^2, f, 1, 3/2)$, so inequality (4.1.1) fails for every control function
  $\varphi$ (not only $\varphi(t) = \frac{2}{3} t$).
- **Counterexample**: `Papers.arxiv_2507_00035.errata_example_4_4_counterexample`
  (`AdditionalResults.lean`) proves both $T^2(3/2) = 2 \neq 3/2$ and the failure of (4.1.1) at
  $(1, 3/2)$ for every `IsControlFunction φ`.
- **Repair (illustrating Remark 4.3)**: `Papers.arxiv_2507_00035.remark_4_3_repaired_example_4_4`
  (`AdditionalResults.lean`) constructs a finite repaired example on $K = \{0, 1, 2\} \subseteq
  \mathbb{R}$ ($T(0) = 1$, $T(1) = 0$, $T(2) = 0$; $f(0) = 2$, $f(1) = 1$, $f(2) = 0$) satisfying
  every hypothesis of Theorem 4.1 for $m = 2$ with $\varphi(t) = \frac{2}{3} t$, with
  $F(T^m) \cap F(f) = \{1\}$ for even $m \ge 1$ and $\emptyset$ for odd $m$, non-commutativity of
  $T$ and $f$ on $F(T^m) \cap F(f)$ for all even $m$, and $F(T) \cap F(f) = \emptyset$.

### 8. Example 4.7: Omitted Boundary Point $x = 1$ in Piecewise Display

- **Location**: `Weakly_Compatible_Mappings_and_Common_Fixed_Points.tex:753-765`
  (`arXiv:2507.00035v1`).
- **Clarification**: Example 4.7 sets $K = (1/3, 1]$ while the piecewise formulas on lines 756–762
  list only $1/3 < x < 2/3$ and $2/3 \le x < 1$, and line 765 states
  $f(K) = (1/3, 2/3] \cup \{1\}$. Extending the second branch to $x = 1$ would give
  $f(1) = 1/3 \notin K$; assigning the boundary point $x = 1$ to the first branch
  ($T_n(1) = \frac{1}{3} + \frac{1}{6n}$, $f(1) = 1$) yields self-maps of $K = (1/3, 1]$ with the
  exact stated images $T_1(K) = [1/2, 2/3]$ and $f(K) = (1/3, 2/3] \cup \{1\}$ and satisfies every
  claim of Example 4.7 (`Papers.arxiv_2507_00035.example_4_7`).
