# H*-Normal Spaces and Some Related Functions (`arXiv:2506.16075v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan, *H\*-Normal Spaces and Some Related Functions* (`arXiv:2506.16075v2`). All sound definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 1–4 are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); **Theorem 2.5** (`main.tex:411`, `arXiv:2506.16075v2`) is false as stated and is formally refuted by a finite counterexample (with zero downstream results depending on it; see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *H\*-Normal Spaces and Some Related Functions*
- **Author(s)**: Neeraj Kumar Tomar, M. C. Sharma, Amit Ujlayan
- **Copyright**: Copyright © 2025 Neeraj Kumar Tomar, M. C. Sharma, Amit Ujlayan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16075 (`arXiv:2506.16075v2`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All sound definitions, examples, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `main.tex` (`arXiv:2506.16075v2`) are formalized in Lean 4 inside `namespace Papers.arxiv_2506_16075` on canonical `Mathlib` and `PaperLib` carriers (`PaperLib.Topology.GeneralizedOpen.{AOpen,CSet,GeneralizedClosed,DeltaOpen}`, `PaperLib.Topology.Sets.RegularClosed`, `PaperLib.Topology.Separation.Semiregular`):

1. **`Papers/arxiv_2506_16075/SemiAndAlphaOpen.lean`** — Canonical imports from `PaperLib.Topology.GeneralizedOpen.AOpen` (`IsSemiOpen`, `IsSemiClosed`, `semiClosure`, `semiInterior`, `IsAlphaOpen`, `IsAlphaClosed`) and supplementary bridge lemmas (Definition 1.1(2),(4)).
2. **`Papers/arxiv_2506_16075/HClosed.lean`** — $h$-closed, $gh$-closed, regular-$h$-open, $rgh$-closed, and $hCg$-closed sets (`IsHClosed`, `IsGHClosed`, `IsRegularHOpen`, `IsRGHClosed`, `IsHCgClosed`), $h$-closure and $h$-interior operators (`hClosure`, `hInterior`), forward hierarchy implications, and universal $rgh$-closedness (`isRGHClosed_of_subset`, `isRGHClosed_iff_true`, Definition 1.1(7)–(11), Remark 1.4).
3. **`Papers/arxiv_2506_16075/HStarClosed.lean`** — $H^*$-closed, $gH^*$-closed, $H^*g$-closed, regular-$H^*$-open, and $rgH^*$-closed sets (`IsHStarClosed`, `IsGHStarClosed`, `IsHStarGClosed`, `IsRegularHStarOpen`, `IsRGHStarClosed`), their closure and interior operators (`hStarClosure`, `hStarInterior`, `gHStarClosure`, `gHStarInterior`), structural collapse equivalences (`isGHClosed_iff_isHStarClosed`, `isGHStarClosed_iff_isHStarClosed`, `isHStarGClosed_iff_isHStarClosed`, `isRGHStarClosed_of_subset`, `isRGHClosed_iff_isRGHStarClosed`), and the closed-subset interior characterization of $gH^*$-open sets (Lemma 4.2).
4. **`Papers/arxiv_2506_16075/HStarExamples.lean`** — Finite topological spaces on `Fin 3`, `Fin 4`, and `Fin 5` formalizing Examples 1.5, 1.6, and 1.7 and the strictness separations of Remark 1.4.
5. **`Papers/arxiv_2506_16075/HStarNormal.lean`** — $H^*$-normal topological spaces (`IsHStarNormalSpace`, Definition 1.8), hierarchy implications and separating witnesses (Remark 1.9, `not_exists_isGNormalSpace_not_normalSpace`, Example 1.10, `not_isClosed_singleton_three_fin4Ex10`), and TFAE characterizations (`isHStarNormalSpace_tfae`, Theorem 1.11).
6. **`Papers/arxiv_2506_16075/HStarFunctions.lean`** — $R$-maps, completely continuous, $rc$-continuous, strongly $H^*$-open, strongly $H^*$-closed, almost $H^*$-irresolute, and almost $H^*g$-closed mappings (Definition 2.1, Theorems 2.2, 2.4, 2.6, 2.7, Lemma 2.3).
7. **`Papers/arxiv_2506_16075/HStarFunctionCounterexample.lean`** — 4-point to 3-point counterexample refuting Theorem 2.5 (`not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute`), standing-hypothesis non-vacuity (`theorem25_hypotheses_nonvacuous`), and $H^*$-irresoluteness of the counterexample map (`isHStarIrresolute_phiTwoSierpinskiToVee`).
8. **`Papers/arxiv_2506_16075/HStarClosedMaps.lean`** — $H^*$-closed, $H^*g$-closed, $gH^*$-closed, quasi $H^*$-closed, $H^*$-$H^*g$-closed, $H^*$-$gH^*$-closed, almost $gH^*$-closed, $H^*$-$gH^*$-continuous, and $H^*$-irresolute functions (Definition 3.1, Theorems 3.2, 3.3, 3.5, 3.7, 3.8, 3.10, 3.11, 3.12, Lemma 3.4, Remark 3.6, Corollary 3.9).
9. **`Papers/arxiv_2506_16075/HStarPreservation.lean`** — Preservation of normality under continuous quasi $H^*$-closed surjections (Theorem 4.1), inverse preservation of $H^*$-normality under closed $H^*$-$gH^*$-continuous or $H^*$-irresolute injections (Theorem 4.3, Corollary 4.4), neighborhood characterizations of almost $gH^*$-closed maps (Lemmas 4.5 and 4.6), and non-degenerate joint-hypothesis witnesses (`theorem41_and_theorem26_witness`, `theorem43_and_corollary44_witness`, `theorem310_and_theorem311_witness`).

## Formalization Notes

Ten statement discrepancies and counterexample clarifications in `arXiv:2506.16075v2` (including the formal refutation of Theorem 2.5) are documented with Lean-verified proofs and counterexamples in [Formalization Notes](#formalization-notes).

This document records mathematical discrepancies, typos, and counterexample clarifications identified while formalizing Sections 1–4 of Neeraj Kumar Tomar, M. C. Sharma, and Amit Ujlayan, *H\*-Normal Spaces and Some Related Functions* (`arXiv:2506.16075v2`, `main.tex`).

1. **Definition 1.3(3) (`arXiv:2506.16075v2`, `main.tex:184`) — superset membership notation**:
   The text defines a subset $A \subseteq X$ to be $H^*g$-closed if $H^*\text{-}\mathrm{cl}(A) \subseteq U$ whenever $A \subseteq U$ and "$U \in X$". In accordance with Levine's definition of $g$-closed sets (Definition 1.3(1)) and the usage throughout Section 3, $U \in X$ is a typographical slip for $U \in \tau$ (`IsOpen U` in `Papers.arxiv_2506_16075.IsHStarGClosed`).

2. **Remark 1.4 (`arXiv:2506.16075v2`, `main.tex:199–209`) — collapse of intermediate and terminal classes**:
   Remark 1.4 displays the forward implications
   $$\text{closed} \longrightarrow \alpha\text{-closed} \longrightarrow h\text{-closed} \longrightarrow H^*\text{-closed} \longrightarrow gh\text{-closed} \longrightarrow rgh\text{-closed}$$
   together with $H^*\text{-closed} \longrightarrow gH^*\text{-closed} \longrightarrow rgH^*\text{-closed}$ and $rgh\text{-closed} \longrightarrow rgH^*\text{-closed}$, and states that the reverse implications do not generally hold. In an arbitrary topological space:
   - $H^*$-closed, $gh$-closed, $gH^*$-closed, and $H^*g$-closed sets coincide (`Papers.arxiv_2506_16075.isGHClosed_iff_isHStarClosed`, `Papers.arxiv_2506_16075.isGHStarClosed_iff_isHStarClosed`, `Papers.arxiv_2506_16075.isHStarGClosed_iff_isHStarClosed` in `HStarClosed.lean`);
   - every regular-$h$-open or regular-$H^*$-open set is regular open, hence semi-closed, hence $h$-closed and $H^*$-closed, so **every** subset of every topological space is both $rgh$-closed and $rgH^*$-closed (`Papers.arxiv_2506_16075.isRGHClosed_of_subset` in `HClosed.lean`, `Papers.arxiv_2506_16075.isRGHStarClosed_of_subset` and `Papers.arxiv_2506_16075.isRGHClosed_iff_isRGHStarClosed` in `HStarClosed.lean`).
   The remaining reverse implications fail as stated and are separated by concrete finite counterexamples in `HStarExamples.lean`.

3. **Example 1.6 (`arXiv:2506.16075v2`, `main.tex:224–235`) — closedness properties of $\{p, s, t\}$**:
   On $X = \{p, q, r, s, t\}$ with topology
   $$\tau = \{\emptyset, \{p\}, \{s\}, \{t\}, \{p, s\}, \{p, t\}, \{s, t\}, \{p, s, t\}, X\},$$
   Example 1.6 asserts that $A = \{p, s, t\}$ is $rgh$-closed and $rgH^*$-closed, but neither $gh$-closed nor $gH^*$-closed. In fact, the singletons $\{q\}$ and $\{r\}$ are not $w$-closed, so their complements $\{p, r, s, t\}$ and $\{p, q, s, t\}$ are $h$-closed, giving $h\text{-}\mathrm{cl}(A) = H^*\text{-}\mathrm{cl}(A) = A$; hence $A$ is also $gh$-closed, $H^*$-closed, and $gH^*$-closed (`Papers.arxiv_2506_16075.hClosure_zero_three_four_fin5Ex16`, `Papers.arxiv_2506_16075.isGHClosed_zero_three_four_fin5Ex16`, `Papers.arxiv_2506_16075.isGHStarClosed_zero_three_four_fin5Ex16` in `HStarExamples.lean`). Strictness of $rgh$-closed and $rgH^*$-closed over $gh$-closed and $gH^*$-closed is witnessed instead by $\{0\}$ in `fin3TwoOpenTopology` (`Papers.arxiv_2506_16075.isRGHClosed_singleton_zero_fin3TwoOpen`, `Papers.arxiv_2506_16075.not_isGHClosed_singleton_zero_fin3TwoOpen`).

4. **Definition 1.8 (`arXiv:2506.16075v2`, `main.tex:253`) — disjointness of separating neighborhoods**:
   Definition 1.8 omits the word "disjoint" when defining normal, $g$-normal, and $H^*$-normal spaces ("there exist open (resp. $g$-open, $H^*$-open) sets $U$ and $V$ such that $A \subset U$ and $B \subset V$"). As explicitly required in the proof of Theorem 1.11 (`main.tex:297`, "there $\exists$ disjt., $H^*$-open sets $Q_1$ $\&$ $R_1$"), separating neighborhoods must be disjoint (`Disjoint u v` in `Papers.arxiv_2506_16075.IsHStarNormalSpace`).

5. **Remark 1.9 (`arXiv:2506.16075v2`, `main.tex:262–268`) — equivalence of $g$-normality and normality**:
   Remark 1.9 asserts that the converse of each implication in $\text{normal} \Rightarrow g\text{-normal} \Rightarrow H^*\text{-normal}$ fails in general. In fact, every $g$-normal topological space is normal (`Papers.arxiv_2506_16075.not_exists_isGNormalSpace_not_normalSpace` in `HStarNormal.lean`, via `TopologicalSpace.isGNormalSpace_iff_normalSpace`), whereas $H^*$-normality is strictly weaker than $g$-normality and normality (`Papers.arxiv_2506_16075.isHStarNormalSpace_fin4HStarNormalNotNormal`, `Papers.arxiv_2506_16075.not_isGNormalSpace_fin4HStarNormalNotNormal`).

6. **Example 1.10 (`arXiv:2506.16075v2`, `main.tex:277`) — closedness of $\{s\}$**:
   On $X = \{p, q, r, s\}$ with topology
   $$\tau = \{\emptyset, \{p\}, \{q\}, \{p, q\}, \{r, s\}, \{p, r, s\}, \{q, r, s\}, X\},$$
   Example 1.10 remarks "Consider the sets $A = \{s\}$ $\&$ $B = \emptyset$, which are disjt., closed." In fact, $\{s\}^c = \{p, q, r\} \notin \tau$, so $\{s\}$ is not closed in $(X, \tau)$ (`Papers.arxiv_2506_16075.not_isClosed_singleton_three_fin4Ex10` in `HStarNormal.lean`). The main conclusion of Example 1.10—that $(X, \tau)$ is normal, $g$-normal, and $H^*$-normal—nonetheless holds unconditionally (`Papers.arxiv_2506_16075.normalSpace_fin4Ex10`, `Papers.arxiv_2506_16075.isGNormalSpace_fin4Ex10`, `Papers.arxiv_2506_16075.isHStarNormalSpace_fin4Ex10`).

7. **Theorem 2.4 (`arXiv:2506.16075v2`, `main.tex:361`) — missing forward image operator**:
   For $\phi : X \to Y$, Theorem 2.4 writes $H^*\text{-}\mathrm{cl}(Q) \subseteq H^*\text{-}\mathrm{cl}(\phi(Q))$ for all $Q \in H^*O(X)$, comparing a subset of $X$ directly with a subset of $Y$. As shown in lines 379, 394, and 402 of the proof, the intended condition is $\phi(H^*\text{-}\mathrm{cl}(Q)) \subseteq H^*\text{-}\mathrm{cl}(\phi(Q))$ (`Papers.arxiv_2506_16075.isAlmostHStarIrresolute_iff_image_hStarClosure_subset` in `HStarFunctions.lean`).

8. **Theorem 2.5 (`arXiv:2506.16075v2`, `main.tex:411–439`) — false preservation claim (refuted)**:
   Theorem 2.5 asserts that if $\phi : X \to Y$ is a continuous, strongly $H^*$-open, almost $H^*$-irresolute surjection and $X$ is $H^*$-normal, then $Y$ is $H^*$-normal. In the proof (`main.tex:425–431`), almost $H^*$-irresoluteness yields $\phi(H^*\text{-}\mathrm{cl}(Q)) \subseteq H^*\text{-}\mathrm{cl}(\phi(Q))$, which is the reverse inclusion needed to deduce $H^*\text{-}\mathrm{cl}(\phi(Q)) \subseteq E$ from $\phi(H^*\text{-}\mathrm{cl}(Q)) \subseteq E$. The surjection `phiTwoSierpinskiToVee` from the normal (hence $H^*$-normal) space `(Fin 4, fin4TwoSierpinskiTopology)` onto the non-$H^*$-normal space `(Fin 3, fin3VeeTopology)` satisfies all standing and local hypotheses of Theorem 2.5 (and is even $H^*$-irresolute, `Papers.arxiv_2506_16075.isHStarIrresolute_phiTwoSierpinskiToVee`) while $Y$ fails to be $H^*$-normal (`Papers.arxiv_2506_16075.not_isHStarNormalSpace_of_continuous_stronglyHStarOpen_almostHStarIrresolute` and standing-hypothesis non-vacuity `Papers.arxiv_2506_16075.theorem25_hypotheses_nonvacuous` in `HStarFunctionCounterexample.lean`). Adding strong $H^*$-closedness reduces the claim to Theorem 2.6 (`Papers.arxiv_2506_16075.IsHStarNormalSpace.of_continuous_stronglyHStarClosed`), and no downstream results in Sections 2–4 depend on Theorem 2.5.

9. **Remark 3.6 (`arXiv:2506.16075v2`, `main.tex:558–559`) — equivalence of $H^*$-$gH^*$-continuity and $H^*$-irresoluteness**:
   Remark 3.6 notes that every $H^*$-irresolute map is $H^*$-$gH^*$-continuous, and adds that the converse does not necessarily hold. Because $gH^*$-closed sets coincide with $H^*$-closed sets in every topological space (`Papers.arxiv_2506_16075.isGHStarClosed_iff_isHStarClosed`), a function is $H^*$-$gH^*$-continuous if and only if it is $H^*$-irresolute (`Papers.arxiv_2506_16075.isHStarGHStarContinuous_iff_isHStarIrresolute` in `HStarClosedMaps.lean`).

10. **Lemma 4.2 (`arXiv:2506.16075v2`, `main.tex:670`) — subset variable naming**:
    Lemma 4.2 introduces the subset as $D$ ("A subset $D$ of a topological space $X$ is $gH^*$-open iff...") and then writes $A$ in the condition ("for every closed set $F$ s.t. $F \subseteq A$, it holds that $F \subseteq H^*\text{-}\mathrm{int}(A)$"). Formalized uniformly in `A` (`Papers.arxiv_2506_16075.isGHStarOpen_iff_forall_isClosed_subset` in `HStarClosed.lean`).
