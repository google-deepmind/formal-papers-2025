# Formalization of `arXiv:2512.09708`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title:** *A simple geometric proof for the characterisation of e-merging functions*
**Author:** Eugenio Clerico
**Source:** `arXiv:2512.09708v3` (updated 2026-03-24; `main.tex`)
**Axiom profile:** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Source & Attribution

- **Title**: *A simple geometric proof for the characterisation of e-merging functions*
- **Author(s)**: Eugenio Clerico
- **Copyright**: Copyright © 2026 Eugenio Clerico (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.09708 (`arXiv:2512.09708`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and proof steps in the
compiled source `main.tex`. Every declaration is proved
unconditionally under standard Lean axioms, with no `sorry`s and no additional axioms.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Null-hypothesis e-variables (`IsNullEVariable`), monotone e-merging functions (`IsEMergingFunction`) and automatic Borel measurability (`IsEMergingFunction.measurable`), generalised e-merging functions (`IsGeneralisedEMerging`), affine e-merging calibrators (`affineEMerging`), the empirical discrete combination bound (`eMerging_convexComb_le_one`), and the global linear growth bound (`eMerging_le_two_add_sum`). |
| `ConcaveEnvelope.lean` | Coordinate-free concave envelopes (`concaveEnvelopeOn`, built on `Convex.IsConcaveMajorantOn` and `Convex.IsConcaveEnvelopeOn` from `PaperLib.Analysis.Convex.ConcaveEnvelope`), the convex-combination supremum representation (`concaveEnvelopeOn_eq_concaveCombSup`) without compactness or semicontinuity assumptions, and supporting hyperplane domination without hypograph closedness (`exists_supporting_affine_majorant_of_nonneg`, `exists_supporting_affine_majorant_pi_of_nonneg`). |
| `Main.lean` | Orthant extension and concave envelope bridge (`nonnegOrthant`, `extendNonneg`, `eMergingConcaveEnvelope`), `eMergingConcaveEnvelope_one_le_one`, Theorem 1 (`generalisedEMerging_dominated_by_affine`), the Corollary (`isGeneralisedEMerging_iff_affine`, `exists_eMergingFunction_dominating`), Wang's (2025) characterizations (`isEMergingFunction_iff_of_measurable`, `isEMergingFunction_iff_one`), and concrete `K = 2` separation witnesses. |
| `Errata.lean` | Lean counterexamples and sharp theorems for the geometric hypograph remarks and the `K ≥ 2` Borel-measurability note documented in [Formalization Notes](#formalization-notes). |

## Source Correspondence (`main.tex`)

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| E-variable for null $\mathcal{H}$ (line 52) | `Papers.arxiv_2512_09708.IsNullEVariable`, `Papers.arxiv_2512_09708.isNullEVariable_iff_lintegral_le_one` | `Defs.lean` |
| E-merging function (lines 52–54) | `Papers.arxiv_2512_09708.IsEMergingFunction`, `Papers.arxiv_2512_09708.IsEMergingFunction.measurable` | `Defs.lean` |
| Wang (2025) characterization (lines 56–57) — see [Formalization Notes](#formalization-notes) | `Papers.arxiv_2512_09708.isEMergingFunction_iff_of_measurable`, `Papers.arxiv_2512_09708.isEMergingFunction_iff_one`, `Papers.arxiv_2512_09708.exists_monotone_bounded_not_isEMergingFunction_of_two_le` | `Main.lean`, `Errata.lean` |
| Generalised e-merging function (line 60) | `Papers.arxiv_2512_09708.IsGeneralisedEMerging`, `Papers.arxiv_2512_09708.IsEMergingFunction.isGeneralisedEMerging` | `Defs.lean` |
| Theorem 1 (lines 62–65) | `Papers.arxiv_2512_09708.generalisedEMerging_dominated_by_affine` | `Main.lean` |
| Corollary 1 (lines 69–73) | `Papers.arxiv_2512_09708.isGeneralisedEMerging_iff_affine`, `Papers.arxiv_2512_09708.exists_eMergingFunction_dominating` | `Main.lean` |
| Lemma 1 (lines 83–85) | `Papers.arxiv_2512_09708.eMerging_convexComb_le_one`, `Papers.arxiv_2512_09708.finiteWeightedMeasure` | `Defs.lean` |
| Concave envelope representation & $\hat F(\mathbf{1}) \le 1$ (lines 92–103) | `Papers.arxiv_2512_09708.concaveEnvelopeOn_eq_concaveCombSup`, `Papers.arxiv_2512_09708.eMergingConcaveEnvelope_one_le_one` | `ConcaveEnvelope.lean`, `Main.lean` |
| Disjoint convex separation argument (lines 105–113) | `Papers.arxiv_2512_09708.exists_supporting_affine_majorant_pi_of_nonneg`, `Papers.arxiv_2512_09708.supporting_affine_domination_without_closedness` | `ConcaveEnvelope.lean`, `Errata.lean` |

## Source Notes

See [Formalization Notes](#formalization-notes) for full mathematical details, counterexamples, and
formalized statements:

1. **Geometric remarks on hypograph closedness and boundary values (context for `main.tex` lines 105–113)**:
   `main.tex` (v3) proves affine domination by separating the convex hypograph
   $S = \{(\mathbf{u}, t) \in [0, \infty)^K \times \mathbb{R} : t \le \hat F(\mathbf{u})\}$ from
   $R = \{(\mathbf{1}, s) : s > 1\}$ via Chapter A, §4.1 of Hiriart-Urruty and Lemaréchal (2001),
   without assuming $S$ is closed or $\hat F(\mathbf{1}) = 1$. The Lean formalization likewise uses
   Hahn–Banach separation on convex sets with nonempty interior
   (`Papers.arxiv_2512_09708.exists_supporting_affine_majorant_pi_of_nonneg`), and `Errata.lean`
   records `indicatorPos` and $F \equiv 0$ as illustrative examples showing that hypograph
   closedness and $(\mathbf{1}, 1) \in \partial S$ do not hold in general.
2. **Borel measurability for `K ≥ 2` (`main.tex` lines 56–57)**: While every e-merging function is
   automatically Borel measurable, the converse direction of the background characterization fails
   for every arity $K \ge 2$ without Borel measurability of $F$
   (`Papers.arxiv_2512_09708.exists_monotone_bounded_not_isEMergingFunction_of_two_le`), whereas
   for $K = 1$ Borel measurability follows automatically from monotonicity
   (`Papers.arxiv_2512_09708.isEMergingFunction_iff_one`).

## Formalization Notes

*A simple geometric proof for the characterisation of e-merging functions* — Eugenio Clerico
(`arXiv:2512.09708v3`, updated 2026-03-24).

During the formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of `main.tex`, one minor convention omission was noted in the background prose recap
of Wang (2025) (lines 56–57), and `Errata.lean` additionally records geometric examples
illustrating why neither hypograph closedness nor $\hat F(\mathbf{1}) = 1$ is needed in the
separation step (lines 105–113). Neither affects the validity of Theorem 1, Corollary 1, or
Lemma 1.

---

### 1. Geometric Remarks on Hypograph Closedness and Boundary Values (context for `main.tex` lines 105–113)

1. **Source context**:
   `main.tex` (v3), Section *Geometric proof of the characterisation* (lines 105–113), proves
   affine domination by observing that the hypograph
   $S = \{(\mathbf{u}, t) \in [0, \infty)^K \times \mathbb{R} : t \le \hat F(\mathbf{u})\}$ is
   convex and disjoint from $R = \{(\mathbf{1}, s) : s > 1\}$ since $\hat F(\mathbf{1}) \le 1$,
   and applying hyperplane separation of disjoint convex sets (Chapter A, §4.1 of
   Hiriart-Urruty and Lemaréchal, 2001). In particular, `main.tex` (v3) does not assume $S$ is
   closed or $\hat F(\mathbf{1}) = 1$.

2. **Illustrative geometric examples**:
   Under the hypotheses of Theorem 1, $F : [0, \infty)^K \to [0, \infty)$ is only assumed to be
   Borel measurable (no continuity or upper semicontinuity is assumed, as emphasized in Footnote 1
   of `main.tex` line 60). Consequently, the concave envelope $\hat F$ on $[0, \infty)^K$ is
   concave and hence continuous on the open orthant $(0, \infty)^K$, but it need not be upper
   semicontinuous at boundary points of $[0, \infty)^K$, so its hypograph
   $\{(\mathbf{u}, y) \in [0, \infty)^K \times \mathbb{R} : y \le \hat F(\mathbf{u})\}$ need not
   be closed.

   Concretely, for $K = 1$, take $F(u) = \mathbf{1}_{(0, \infty)}(u)$ (`indicatorPos`), which is
   Borel measurable, monotone, bounded by $1$, and therefore both a monotone e-merging function and
   a generalised e-merging function. Since $F$ is already concave on $[0, \infty)$, $\hat F = F$
   on $[0, \infty)$, with $\hat F(0) = 0$ and $\hat F(u) = 1$ for all $u > 0$. The sequence
   $((n + 1)^{-1}, 1)_{n \ge 0}$ lies in the hypograph of $\hat F$ and converges to $(0, 1)$,
   whereas $\hat F(0) = 0 < 1$, so $(0, 1)$ does not belong to the hypograph.

   Additionally, when $\hat F(\mathbf{1}) < 1$ (for instance, for $F \equiv 0$, where
   $\hat F(\mathbf{1}) = 0 < 1$), the point $(\mathbf{1}, 1)$ does not lie on the boundary (or even
   in the closure) of the hypograph, so a supporting hyperplane to the hypograph at
   $(\mathbf{1}, \hat F(\mathbf{1}))$ attains $G_0(\mathbf{1}) = \hat F(\mathbf{1})$ rather than
   $1$, and must be shifted upward by $1 - \hat F(\mathbf{1}) \ge 0$ (or obtained directly by
   separating $(\mathbf{1}, 1)$ from the interior of the hypograph).

3. **Compiling Lean examples (`Papers/arxiv-2512.09708/Errata.lean`)**:
   - `Papers.arxiv_2512_09708.isEMergingFunction_indicatorPos` and
     `Papers.arxiv_2512_09708.isGeneralisedEMerging_indicatorPos`: verify all standing
     hypotheses of Theorem 1 for `indicatorPos`.
   - `Papers.arxiv_2512_09708.not_isClosed_hypograph_concaveEnvelope_indicatorPos`: proves that
     the hypograph of the concave envelope of `indicatorPos` on `{u : Fin 1 → ℝ | ∀ k, 0 ≤ u k}` is
     not closed.
   - `Papers.arxiv_2512_09708.concaveEnvelope_zero_one_eq_zero`,
     `Papers.arxiv_2512_09708.not_mem_closure_hypograph_zero_one_one`, and
     `Papers.arxiv_2512_09708.not_mem_frontier_hypograph_zero_one_one`: record the `F = 0` boundary
     observation at `(1, 1)`.

4. **Sharp repaired Lean statements**:
   - `Papers.arxiv_2512_09708.exists_supporting_affine_majorant_of_nonneg` and
     `Papers.arxiv_2512_09708.exists_supporting_affine_majorant_pi_of_nonneg`
     (`Papers/arxiv-2512.09708/ConcaveEnvelope.lean`), instantiated in
     `Papers.arxiv_2512_09708.supporting_affine_domination_without_closedness`
     (`Papers/arxiv-2512.09708/Errata.lean`) and used directly in
     `Papers.arxiv_2512_09708.generalisedEMerging_dominated_by_affine`
     (`Papers/arxiv-2512.09708/Main.lean`):
     Because the hypograph of any nonnegative concave function on $[0, \infty)^K$ is convex and
     contains the nonempty open set $(0, \infty)^K \times (-\infty, 0)$, Hahn–Banach separation on
     convex sets with nonempty interior (`geometric_hahn_banach_of_nonempty_interior_point`) applies
     directly at $(\mathbf{1}, 1)$ whenever $\hat F(\mathbf{1}) \le 1$, requiring neither
     closedness of the hypograph nor $\hat F(\mathbf{1}) = 1$.

---

### 2. Borel Measurability in the Background Characterization of E-Merging Functions (`main.tex` lines 56–57)

1. **Exact source location & claim**:
   `main.tex`, Section *Characterisation of the e-merging functions*
   (lines 52–57), defines an e-variable as a non-negative measurable function and then states:
   > *"For $K\geq 1$ integer, following \cite{wang25only} we define an \emph{e-merging function} as
   > a component-wise non-decreasing mapping $F\,:\,[0,\infty)^K\to[0,\infty)$ such that, for any
   > space $\X$, any null $\Hh$ on $\X$, and any $K$-tuple $\mathbf E = (E_1,\dots, E_K)$ of
   > e-variables for $\Hh$, the composition $F\circ\mathbf E\;:\;x\mapsto F\big(E_1(x),\dots,
   > E_K(x)\big)$ is again an e-variable for $\Hh$."*
   >
   > *"\cite{wang25only} proved the following simple and direct characterisation of e-merging
   > functions. A non-decreasing mapping $F:[0,\infty)^K\to [0,\infty)$ is an e-merging function
   > if, and only if, there is a $K$-tuple $\mathbf w = (w_1,\dots, w_K)$ of non-negative
   > coefficients that sum up to at most $1$, such that, for any $\mathbf u \in [0,\infty)^K$,
   > $$F(\mathbf u) \leq 1 + \sum_{k=1}^K w_k(u_k-1)\,.$$"*

2. **Mathematical discrepancy & counterexample**:
   In the forward direction, any e-merging function $F$ under the definition on lines 52–54 is
   automatically Borel measurable (tested on $\mathcal{X} = [0, \infty)^K$ with
   $\mathcal{H} = \{\delta_{\mathbf{0}}\}$ and coordinate projections $E_k(\mathbf{u}) = u_k$).
   However, for $K \ge 2$, coordinatewise monotonicity alone does not imply Borel measurability, so
   the reverse implication in lines 56–57 requires Borel measurability of $F$ (which Wang (2025)
   includes in the definition of an e-merging function, and which `main.tex` states explicitly on
   lines 60 and 70 for generalised e-merging functions).

   Concretely, let $S \subseteq (0, 2)$ be a non-Borel subset of $\mathbb{R}$ (existing by
   cardinality since the Borel $\sigma$-algebra on $\mathbb{R}$ has cardinality $\mathfrak{c} <
   2^{\mathfrak{c}}$). For $K = 2$ (and via coordinate projection for any $K \ge 2$), define
   $$F(u_1, u_2) = \begin{cases} 0 & \text{if } u_1 + u_2 < 2, \\ 3/4 & \text{if } u_1 + u_2 = 2
   \text{ and } u_1 \in S, \\ 1/2 & \text{if } u_1 + u_2 = 2 \text{ and } u_1 \notin S, \\ 1 &
   \text{if } u_1 + u_2 > 2. \end{cases}$$
   Then $F$ is coordinatewise non-decreasing and bounded above by $1$ (matching $\mathbf{w} =
   \mathbf{0}$), yet the preimage of $\{3/4\}$ under $x \mapsto F(\max(x, 0), \max(2 - x, 0))$
   equals $S$, so $F$ is not Borel measurable and therefore not an e-merging function. (For $K = 1$,
   every monotone function $[0, \infty) \to [0, \infty)$ is Borel measurable, so no extra
   measurability assumption is needed in dimension $1$.)

3. **Compiling Lean counterexamples (`Papers/arxiv-2512.09708/Errata.lean`)**:
   - `Papers.arxiv_2512_09708.exists_not_measurableSet_Ioo_zero_two`: proves existence of a non-Borel
     subset $S \subseteq (0, 2)$ via `MeasurableSpace.cardinal_measurableSet_le_continuum` and
     `Cardinal.cantor`.
   - `Papers.arxiv_2512_09708.monotone_nonBorelMonotone`,
     `Papers.arxiv_2512_09708.nonBorelMonotone_le_one`, and
     `Papers.arxiv_2512_09708.not_measurable_nonBorelMonotone`: verify monotonicity, bound `≤ 1`,
     and non-measurability of `nonBorelMonotone S`.
   - `Papers.arxiv_2512_09708.exists_monotone_bounded_not_isEMergingFunction_fin_two` and
     `Papers.arxiv_2512_09708.exists_monotone_bounded_not_isEMergingFunction_of_two_le`: prove
     that the unqualified converse fails for every arity `K ≥ 2`.

4. **Sharp repaired Lean statements**:
   - `Papers.arxiv_2512_09708.isEMergingFunction_iff_of_measurable`
     (`Papers/arxiv-2512.09708/Main.lean`) and
     `Papers.arxiv_2512_09708.isEMergingFunction_of_monotone_measurable_le_affine`
     (`Papers/arxiv-2512.09708/Errata.lean`): state the equivalence and sufficiency for all `K`
     with explicit `Measurable F`.
   - `Papers.arxiv_2512_09708.isEMergingFunction_iff_one` (`Papers/arxiv-2512.09708/Main.lean`)
     and `Papers.arxiv_2512_09708.isEMergingFunction_of_monotone_le_affine_fin_one`
     (`Papers/arxiv-2512.09708/Errata.lean`): prove the unqualified `K = 1` equivalence without an
     external Borel measurability hypothesis via
     `Papers.arxiv_2512_09708.measurable_of_monotone_fin_one`.
