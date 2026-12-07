# Product-Wise Marczewski–Burstin Continuity Reductions (`arXiv:2506.06458v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Waldemar Hołubowski and Sławomir Kusiński, *"On the methods of reduction of some types of Marczewski-Burstin measurable functions to continuous functions on products of perfect sets"* (`arXiv:2506.06458v2`, compiled source `continuous_reductions_v2.tex`).

## Formalization Notes

The notes below record mathematical discrepancies identified when formalizing the compiled source `continuous_reductions_v2.tex` (`arXiv:2506.06458v2`), together with compiling counterexamples on the intended carriers and the sharp amended theorems proved in `Papers/arxiv_2506_06458/`.

### Summary

1. **Literal reversed inclusion in $(r^d)$ / $(r^d_0)$ (Section 2, L342–349)** — `not_literalIsMarczewskiR_zero_mem` (`EllentuckBase.lean`).
2. **Failure of stem-changing $(r^d_0)$ / $(r^d)$ $\sigma$-closure and Laver sequence reduction for $d \ge 2$ (Section 2 Proposition at L365–367, remark at L415, and Section 4 Theorem at L802–806)** — `exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le`, `exists_isMarczewskiRNull_not_iUnion_of_two_le`, `exists_isMarczewskiR_not_iUnion_of_two_le`, `exists_isStemMarczewskiR_not_iUnion_of_two_le` (`EllentuckFusion.lean`), and `exists_isMarczewskiRMeasurable_seq_not_continuousOn_ellentuckCube` (`LaverGeneralization.lean`).
3. **Missing $(s^d_0)$ / $(v^d_0)$ nullness hypothesis in Lemma 1 and Corollary 1 (Section 3, L424–428 and L446–450)** — `exists_disjoint_isMarczewskiSAdditive_card_ne_continuum` and `exists_disjoint_isMarczewskiVAdditive_card_ne_continuum` (`AdditiveFamilies.lean`).
4. **Proof-step correction for the uncompactified empty-stem refinement step in non-compact targets (Section 3, L658–664 and L685–688)** — `not_exists_empty_stem_ediam_lt_one_min_real` (`EllentuckReduction.lean`).

---

### 1. Reversed Inclusion in the Definition of $(r^d)$ and $(r^d_0)$ (`L342–349`)

- **Compiled statement**: Lines 342–349 of `continuous_reductions_v2.tex` state that $S \subseteq ([\omega]^\omega)^d$ has the $(r^d)$-property if for every Ellentuck $d$-cube $U$ there exists $V \subseteq U$ with $S \subseteq V$ or $S \subseteq ([\omega]^\omega)^d \setminus V$ (and analogously $S \subseteq ([\omega]^\omega)^d \setminus V$ for $r^d_0$), reversing the intended $V \subseteq S$ / $V \subseteq ([\omega]^\omega)^d \setminus S$ inclusions.
- **Counterexample (`EllentuckBase.not_literalIsMarczewskiR_zero_mem`)**: For every $d > 0$, the clopen set $S = \{f \in ([\omega]^\omega)^d \mid 0 \in f(0)\}$ satisfies the standard Marczewski–Burstin $(r^d)$-property `IsMarczewskiR S`, yet fails `LiteralIsMarczewskiR S` on $U = (\{0\}, \{2, 3, \dots\})^\omega \times \prod_{0 < m < d} (\emptyset, \omega)^\omega$: neither the full sequence $(\omega, \omega, \dots) \in S \setminus U$ nor the subcube elements (all of which contain $0$) permit $S \subseteq V$ or $S \subseteq ([\omega]^\omega)^d \setminus V$.
- **Formalization**: Formalize `IsMarczewskiR` and `IsMarczewskiRNull` as `IsMarczewskiBurstin (ellentuckCubes d)` and `IsMarczewskiBurstinNull (ellentuckCubes d)` (matching Section 1, eq. (1)).

### 2. Stem-Changing $(r^d_0)$ / $(r^d)$ for $2 \le d \le \omega$ (`L365–367`, `L415`, `L802–806`)

- **Compiled statements**:
  - Proposition at L365–367 states without stem restriction that if $S_n \in r^d_0$ for $n \in \omega$, then $\bigcup_{n \in \omega} S_n \in r^d_0$ (and L415 states that $r^d$ is $\sigma$-complete).
  - Theorem at L802–806 states that for any sequence $f_n : ([\omega]^\omega)^\omega \to [0, 1]$ of $(r^\omega)$-measurable functions there exists an Ellentuck cube $\prod_{m \in \omega} (\emptyset, A_m)^\omega$ on which every $f_n$ is Euclidean-continuous.
- **Mathematical cause**: In dimension $d = 1$, allowing the stem $s$ to grow while passing to $V \subseteq U$ is equivalent to stem-preserving $(r^1)$ (`isMarczewskiR_one_iff`, Galvin–Prikry). For $d \ge 2$, extending the stem on one coordinate can block compatibility with the remaining coordinates on fixed-stem partitions; hence stem-changing $(r^d_0)$ and $(r^d)$ fail countable union closure, and the uncountable/countable sequence theorem can fail simultaneously across all cubes.
- **Compiling counterexamples**:
  - `EllentuckFusion.exists_isMarczewskiRNull_seq_dense_and_codense_of_two_le` (and corollaries `exists_isMarczewskiRNull_not_iUnion_of_two_le`, `exists_isMarczewskiR_not_iUnion_of_two_le`): for any $2 \le d \le \omega$, the closed sets
    $$S_n = \{f \in ([\omega]^\omega)^d \mid \forall i \ge n,\; \mathrm{enum}(f(0), i) < \mathrm{enum}(f(1), i)\}$$
    each belong to `IsMarczewskiRNull` (by advancing coordinate $0$ at step $k = \max(n, |s_0|, |s_1|)$ past $\max(t_1)$), yet $\bigcup_{n \in \mathbb{N}} S_n$ meets every Ellentuck $d$-cube $V$ in both $V \cap \bigcup_n S_n$ and $V \setminus \bigcup_n S_n$, hence violates both `IsMarczewskiRNull` and `IsMarczewskiR`.
  - `EllentuckFusion.exists_isStemMarczewskiR_not_iUnion_of_two_le` notes that the stem-preserving algebra `IsStemMarczewskiR` itself is also not a $\sigma$-algebra for $d \ge 2$.
  - `LaverGeneralization.exists_isMarczewskiRMeasurable_seq_not_continuousOn_ellentuckCube`: for $2 \le d \le \omega$, the indicator functions $f_n = \mathbf{1}_{S_n} : ([\omega]^\omega)^d \to [0, 1]$ are each `IsMarczewskiRMeasurable`, yet no Ellentuck $d$-cube makes all $f_n$ simultaneously Euclidean-continuous.
- **Repairs**:
  - In `EllentuckStem` and `EllentuckFusion`, introduce stem-preserving `IsStemMarczewskiR` and `IsStemMarczewskiRNull` (matching the stem-preserving induction actually used at L373–413, L614–639, L649–706, and L808–830), proving $\sigma$-ideal closure `IsStemMarczewskiRNull.iUnion` for all $d \le \omega$ (and recovering literal $(r^d_0)$ / $(r^d)$ $\sigma$-closure for $d \le 1$ in `IsMarczewskiRNull.iUnion_of_le_one` and `IsMarczewskiR.iUnion_of_le_one`).
  - Under `IsStemMarczewskiRMeasurable`, prove Lemma 2 (`card_inter_ellentuckCube_eq_continuum_of_disjoint_r_additive`), Corollary 4 (`isStemMarczewskiRNull_iUnion_of_disjoint_r_additive`), Theorem 5 (`exists_ellentuckCube_subset_continuousOn`), the Section 4 sequence continuity theorem (`exists_ellentuckCube_forall_continuousOn_of_r_measurable`), and Laver's convergence generalization (`laver_r_measurable`).

### 3. Omitted Ideal Hypothesis in Lemma 1 and Corollary 1 (`L424–428`, `L446–450`)

- **Compiled statements**: Lemma 1 (L424–428) states that if $\mathcal{A} = \{A_i \colon i \in I\}$ is a disjoint $(s^d)$-additive family and a perfect $d$-cube $P \subseteq \bigcup \mathcal{A}$, then $\{i \in I \colon A_i \cap P \neq \emptyset\}$ has cardinality $\mathfrak{c}$, omitting the hypothesis $\mathcal{A} \subseteq s^d_0$ (unlike Lemma 2 at L611, which explicitly assumes $\mathcal{F} \subseteq r^d_0$). Corollary 1 (L446–450) repeats the omission for $(v^d)$-additive families and Silver $d$-cubes.
- **Counterexamples (`AdditiveFamilies.lean`)**:
  - `exists_disjoint_isMarczewskiSAdditive_card_ne_continuum`: for every $d \le \omega$, taking $I = \mathrm{Unit}$ and $A_{()} = \mathbb{R}^d$ yields a pairwise disjoint $(s^d)$-additive family covering the perfect $d$-cube $P = \mathbb{R}^d$, while $|\{i \in I \colon A_i \cap P \neq \emptyset\}| = 1 \neq \mathfrak{c}$.
  - `exists_disjoint_isMarczewskiVAdditive_card_ne_continuum`: analogously $A_{()} = (2^\omega)^d$ on Silver $d$-cubes gives cardinality $1 \neq \mathfrak{c}$.
- **Formalization**: Restore the intended nullness assumption `∀ i, IsMarczewskiSNull (A i)` in `card_inter_perfectCube_eq_continuum_of_disjoint_s_additive` and `∀ i, IsMarczewskiVNull (A i)` in `card_inter_silverCube_eq_continuum_of_disjoint_v_additive` (note that Lemma 1's proof at L430 itself uses "As $s^d_0$ is a $\sigma$-ideal in $s^d$ ... $\Delta$ is a free $\sigma$-ideal on $I$").

### 4. Non-Compact Target Diameter Step in Theorem 5 (`L658–664`, `L685–688`)

- **Compiled proof step**: In the proof of Theorem 5 (L658–664 for $d < \omega$ and L685–688 for $d = \omega$), after taking a $\sigma$-discrete open refinement $\tilde{\mathcal{U}}_n$ of an open cover $\mathcal{U}_n$ of diameter $< 1/(n+1)$ and passing to $(\emptyset, A_{m,n})^\omega$, each finite stem $\alpha^k \in \prod \mathcal{P}(\{a_{m,0},\dots,a_{m,n-1}\})$ is refined to map into a single $U \in \tilde{\mathcal{U}}_n$ — including $\alpha^k = \emptyset$ at $n > 0$ and the whole empty-stem cube at $n = 0$.
- **Counterexample (`EllentuckReduction.not_exists_empty_stem_ediam_lt_one_min_real`)**: When the target space $Y$ is non-compact, the $\alpha^k = \emptyset$ refinement step already fails at $n = 0$: for any $d > 0$, the Euclidean-continuous (hence stem-preserving $(r^d)$-measurable) map $f(X) = \min(X_0) : ([\omega]^\omega)^d \to \mathbb{R}$ cannot send any empty-stem Ellentuck $d$-cube $\prod_{m < d} (\emptyset, B_m)^\omega$ into any set $U \subseteq \mathbb{R}$ of extended diameter $< 1$ (since $B_0$ and $B_0 \setminus \{\min B_0\}$ both lie in $(\emptyset, B_0)^\omega$ and differ by at least $1$).
- **Formalization**: For an arbitrary pseudometric target $Y$ (`[PseudoMetricSpace Y]`, without assuming separability or compactness of $Y$), `exists_ellentuckCube_subset_continuousOn` first applies `exists_ellentuckCube_empty_subset_separable_closed`—diagonalizing over finite stages and finitely supported stems against a Bing $\sigma$-discrete open cover of mesh $\le 1/(r+1)$—to refine into an Ellentuck subcube whose image lies inside a closed separable subspace $Y_0 \subseteq Y$, and then embeds $Y_0$ into the compact Hilbert cube $[0, 1]^{\mathbb{N}}$ (`exists_ellentuckCube_subset_continuousOn_of_compactSpace`), where finite open covers of diameter $< \varepsilon$ yield finite decompositions without ever requiring empty-stem refinements to have bounded image in non-compact $Y$.

## Source & Attribution

- **Title**: *On the methods of reduction of some types of Marczewski-Burstin measurable functions to continuous functions on products of perfect sets*
- **Author(s)**: Waldemar Hołubowski, Sławomir Kusiński
- **Copyright**: Copyright © 2025 Waldemar Hołubowski, Sławomir Kusiński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06458 (`arXiv:2506.06458v2`); arXiv `math.CO` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes Sections 1–3 (`BurstinBase` through `EllentuckReduction`: fusion theorems, $\sigma$-algebra / $\sigma$-ideal closure theorems, Bernstein disjoint-additive union theorem, single-function continuity reductions, one-dimensional equivalences, and counterexamples) and Section 4 (`LaverGeneralization`: simultaneous sequence continuity reductions, counterexamples, and infinite-product monotone-uniform convergence theorems `laver_continuous_cubeIdx`, `laver_continuous_polish_cubeIdx`, `laver_baireMeasurable_cubeIdx`, `laver_borelMeasurable_cubeIdx`, `laver_s_measurable`, `laver_v_measurable`, `laver_r_measurable`, and `laver_completelyRamsey`, building on Laver's 1984 product tree convergence theorem in `PaperLib.SetTheory.Descriptive.LaverProduct`).
- **Stem-preservation & target reduction notes**:
  - In Theorem 5, Theorem 2 (`isCompletelyRamseyMeasurable_iff_forall_ellentuckSet_continuousOn`), and their Section 4 sequence counterparts (`EllentuckReduction`, `LaverGeneralization`), the target space $Y$ is an arbitrary pseudometric space `[PseudoMetricSpace Y]` (matching the paper's metric target $Y$ with zero extra separability assumptions): a finite-support diagonalization (`exists_ellentuckCube_empty_subset_separable_closed`) first restricts an empty-stem Ellentuck subcube into a closed separable subspace $Y_0 \subseteq Y$, which then embeds into the compact Hilbert cube $[0, 1]^{\mathbb{N}}$ without running the uncompactified $\alpha^k = \emptyset$ bounded-diameter step on non-compact $Y$. For $d \ge 2$, the $(r^d)$ family uses the **stem-preserving** definition `IsStemMarczewskiR` (agreeing with `IsMarczewskiR` for $d \le 1$ and avoiding the multi-coordinate failure for $d \ge 2$ documented in `## Formalization Notes`).
  - `BurstinBase` / `ContinuousReduction` interpret every perfect set as nonempty (`Perfect (F m) ∧ (F m).Nonempty`), matching standard descriptive set theory rather than Lean's convention `Perfect ∅`.
  - Section 1 (eqs. (1)–(4)) notes Burstin's Lebesgue positive-measure ideal and Marczewski's $(s)$-property as motivating context while proving all numbered and unnumbered theorems (Aniszczyk–Frankiewicz–Plewik $(s)$ and $(r)$ characterizations, Propositions 1–4, Lemmas 1–2, Corollaries 1–4, main continuity reductions, and Section 4 Laver generalizations).

## Module Map

| Module | Contents & Source Mapping |
|:--- |:--- |
| [`Papers.arxiv_2506_06458`](Papers/arxiv_2506_06458/) | Public umbrella re-exporting all 10 paper modules |
| [`BurstinBase`](Papers/arxiv_2506_06458/BurstinBase.lean) | Section 1–2: `IsMarczewskiBurstin`, `IsMarczewskiBurstinNull`, `CubeIdx`, `IsPerfectCube`, `IsSilverCube`, $(s^d)$, $(v^d)$, and $d=1$ equivalences |
| [`EllentuckBase`](Papers/arxiv_2506_06458/EllentuckBase.lean) | Section 2–3: `IsEllentuckCube`, $(r^d)$, Proposition 3 (`iUnion_powerset_ellentuckSet`), Bing $\sigma$-discrete open covers, and `LiteralIsMarczewskiR` counterexample |
| [`SigmaIdealClosure`](Papers/arxiv_2506_06458/SigmaIdealClosure.lean) | Section 2: General relative Marczewski–Burstin $\sigma$-closure, `perfectCube_fusion`, Proposition 1 ($(s^d)$ $\sigma$-algebra and $(s^d_0)$ $\sigma$-ideal) |
| [`SilverFusion`](Papers/arxiv_2506_06458/SilverFusion.lean) | Section 2: `silverCube_fusion`, Proposition 2 ($(v^d)$ $\sigma$-algebra and $(v^d_0)$ $\sigma$-ideal) |
| [`EllentuckStem`](Papers/arxiv_2506_06458/EllentuckStem.lean) | Section 2–3: Stem-preserving translations/strips, `IsStemMarczewskiR`, `IsStemMarczewskiRNull`, equivalence with $(r^d)$ for $d \le 1$ |
| [`EllentuckFusion`](Papers/arxiv_2506_06458/EllentuckFusion.lean) | Section 2: `ellentuckCube_fusion`, Proposition 4 (stem-preserving $(r^d_0)$ $\sigma$-ideal and $d \le 1$ case), closed counterexample sequence for $d \ge 2$ |
| [`AdditiveFamilies`](Papers/arxiv_2506_06458/AdditiveFamilies.lean) | Section 3: `IsBurstinAdditive`, generalized bit-splitting tree & Bernstein union engine, amended Lemma 1 and Corollary 1 (+ counterexamples), Corollaries 2 and 3 |
| [`ContinuousReduction`](Papers/arxiv_2506_06458/ContinuousReduction.lean) | Section 1 & 3: Section 1 $(s)$-measurability characterization, main Theorems 3 and 4 (`exists_perfectCube_subset_continuousOn`, `exists_silverCube_subset_continuousOn`) |
| [`EllentuckReduction`](Papers/arxiv_2506_06458/EllentuckReduction.lean) | Section 1 & 3: Lemma 2, Corollary 4, main Theorem 5 (`exists_ellentuckCube_subset_continuousOn`), Section 1 $(r)$-measurability characterization, uncompactified `ℝ`-diameter counterexample |
| [`LaverGeneralization`](Papers/arxiv_2506_06458/LaverGeneralization.lean) | Section 4: `CubeIdx ⊤` transport of Laver's theorem, simultaneous sequence reductions & Laver generalizations (`laver_s_measurable`, `laver_v_measurable`, `laver_r_measurable`, `laver_completelyRamsey`), $d \ge 2$ sequence counterexample, joint non-vacuity witnesses |
