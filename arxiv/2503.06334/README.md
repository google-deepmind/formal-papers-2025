# Formalization of *A Discrete Schwarzian Derivative via Circle Packing* (`arXiv:2503.06334v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A discrete Schwarzian derivative via circle packing*
- **Author(s)**: Kenneth Stephenson
- **Copyright**: Copyright © 2025 Kenneth Stephenson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.06334v1 (`arXiv:2503.06334v1`, submitted 2025-03-08); arXiv math.CV
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview & Module Structure

This formalization covers Kenneth Stephenson's paper *A Discrete Schwarzian Derivative via Circle
Packing* (`arXiv:2503.06334v1`, `SchwarzSubmission.tex`), building on
canonical Riemann-sphere, Möbius-group, conformal Schwarzian, Farey, Ford-circle, and Fibonacci
machinery from `Mathlib`, `TauCeti`, and two reusable `PaperLib` modules:

### Reusable `PaperLib` Modules (`namespace SphericalPacking`)
1. [`PaperLib/Geometry/CirclePacking/GeneralizedDisc.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/CirclePacking/GeneralizedDisc.lean) —
   Hermitian matrix parameterization of oriented generalized discs on `OnePoint ℂ` (open Euclidean
   balls, Euclidean half-planes, and ball exteriors), orientation-reversing complements,
   anti-conformal reflections, left congruence actions of `GL(2, ℂ)`, `PGL(2, ℂ)`, `PSL(2, ℂ)`,
   and `SL(2, ℂ)`, transitivity, and faithfulness.
2. [`PaperLib/Geometry/CirclePacking/TangentTriple.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/CirclePacking/TangentTriple.lean) —
   Möbius-invariant Lorentzian inversive inner product, external tangency (`AreTangent`), unique
   tangency points (`tangencyPoint`) and Euclidean specializations, simple transitivity of
   `PSL(2, ℂ)` on `TangentTriple`, the canonical face-transition cocycle `faceMap`, and the
   Descartes circle theorem for generalized discs.

### Paper Modules (`namespace Papers.arxiv_2503_06334`)
3. [`Papers/arxiv_2503_06334.lean`](Papers/arxiv_2503_06334/) —
   Top-level export module importing all paper formalization modules below.
4. [`Papers/arxiv_2503_06334/ClassicalSchwarzian.lean`](Papers/arxiv_2503_06334/ClassicalSchwarzian.lean) —
   Classical Schwarzian derivative identities (`TauCeti.schwarzian`), pre-Schwarzian formula
   `logDeriv (deriv f)`, Möbius pre-/post-composition laws (Eq. (3)), and the global Möbius
   converse on connected open domains in `ℂ` (§2).
5. [`Papers/arxiv_2503_06334/Defs.lean`](Papers/arxiv_2503_06334/Defs.lean) —
   Parabolic Möbius stabilizers (`parabolicAt`), combinatorial and geometric 2-triangle patches
   (`CombPatch`, `GeometricPatch`), discrete Schwarzian derivative (`discreteSchwarzian`, §2.1),
   base patch and intrinsic Schwarzian (`GeometricPatch.intrinsicSchwarzian`, §2.2), patch
   reconstruction (`patchOfFaceAndSchwarzian`, Eq. (9)), simplicial triangulations and circle
   packings, packing edge labels (`IsPackingEdgeLabel`, §3.1), and spanning-tree layout
   (`treeLayout`) (§§2–3).
6. [`Papers/arxiv_2503_06334/AppendixComputations.lean`](Papers/arxiv_2503_06334/AppendixComputations.lean) —
   Chain rules relating intrinsic and discrete Schwarzians (Eq. (8) and Appendix A), normalized
   flower discs and tangency/disjointness criteria, exact layout formulas for Appendix Situations
   1–4 and half-plane steps, and uniform petal formulas (Appendix A).
7. [`Papers/arxiv_2503_06334/Continuants.lean`](Papers/arxiv_2503_06334/Continuants.lean) —
   Minus-continuants (`minusCont`) and $2 \times 2$ transfer matrices over commutative rings and
   fields, flower continuants (`flowerC`, $\mathfrak{C}_j$), rational completion functions
   (`flowerU`, $\mathfrak{U}_n$), cyclic shift and reversal invariance, telescoping reciprocal
   sums, and $\mathbb{Q}(\sqrt{3})$-rationality (§4.4.5).
8. [`Papers/arxiv_2503_06334/FlowerLayout.lean`](Papers/arxiv_2503_06334/FlowerLayout.lean) —
   Closed $n$-flowers (`ClosedFlower`), Möbius normalization, cyclic shifts and orientation
   reversal (Lemma 4.2), un-branched flowers, the Layout Process (`layoutProcessFlower`,
   Theorem 4.1) with sharp admissibility characterization and mechanized counterexamples to the
   literal statement, $3$-flowers (Lemma 4.3), $4$-flowers (Lemma 4.4), and explicit $5$-flower
   and $6$-flower formulas (§§4.1–4.4.4).
9. [`Papers/arxiv_2503_06334/FlowerCriteria.lean`](Papers/arxiv_2503_06334/FlowerCriteria.lean) —
   Inductive radius and tangency recurrences (Eqs. (10), (11), (15) and §4.4.5 Observation (ii)),
   necessary and sufficient un-branched flower criterion (`theorem_unbranched`, Theorem 4.5,
   Eqs. (13)–(14)), Observations (i)–(v) (shift/reversal invariance, $\mathbb{Q}(\sqrt{3})$-rationality,
   nested $\mathfrak{U}_n$ identities in Eq. (16), parameter variety `flowerVariety` and spaces
   `unbranchedFlowerSpace`, `univalentFlowerSpace`), univalence criterion (`theorem_univalent`,
   Theorem 4.6), and branched flowers (§§4.4.5–4.6).
10. [`Papers/arxiv_2503_06334/UniformAndExtremal.lean`](Papers/arxiv_2503_06334/UniformAndExtremal.lean) —
    Branched and univalent uniform $n$-flowers (`branchedUniformFlower`, `uniformFlower`),
    monotonicity and limit $1 - 2/\sqrt{3}$, the hidden circumscribing disc (`uniformHiddenDisc`)
    and its Möbius-geometric converse, extremal univalent $n$-flowers (`extremalFlower`), sharp
    upper bound $u_i \le (n - 2)/\sqrt{3}$, uniqueness up to `PSL(2, ℂ)`, repaired extremal
    schwarzian multiset (`lemma_extremal_flower_repaired`, Lemma 5.1), and counterexample to the
    literal final entry (§§5.1–5.2).
11. [`Papers/arxiv_2503_06334/SoccerDoyle.lean`](Papers/arxiv_2503_06334/SoccerDoyle.lean) —
    Alternating $6$-flowers (`alternatingSixFlower`), univalent and branched soccerball flower
    parameters, counterexample to the literal $1$-based index remark in §5.3, and Euclidean and
    normalized Doyle $6$-flowers (`doyleFlower`, `doyleSixFlowerOfParams`) (§§5.3–5.4).
12. [`Papers/arxiv_2503_06334/RingLemma.lean`](Papers/arxiv_2503_06334/RingLemma.lean) —
    Ring Lemma flowers (`ringFlower`, `ring_local_schwarzians`, `ringFlower_uParam`) connected to
    Descartes integrality, Farey mediants, Fibonacci recurrences, and golden ratio asymptotics
    (§5.5).

---

## Correspondence with Source Paper (`SchwarzSubmission.tex`)

| Paper Reference | Topic | Lean Declaration(s) |
|---|---|---|
| §1.3, §2, Eqs. (1)–(3) | Classical Schwarzian & Möbius converse | `schwarzian_eq_preSchwarzian_deriv`, `schwarzian_precomp_mobius`, `schwarzian_eq_zero_iff_exists_mobius` (`ClassicalSchwarzian.lean`) |
| §2.1, Eqs. (4)–(6) | Patches & discrete Schwarzian derivative | `CombPatch`, `GeometricPatch`, `edgeMobius`, `discreteSchwarzian` (`Defs.lean`) |
| §2.2, Eqs. (7)–(9) | Base patch & intrinsic Schwarzian | `basePatch`, `intrinsicPSL`, `GeometricPatch.intrinsicSchwarzian`, `patchOfFaceAndSchwarzian` (`Defs.lean`) |
| §3–§3.1 | Triangulations, packings & edge labels | `SimplicialTriangulation`, `CirclePacking`, `IsPackingEdgeLabel`, `treeLayout`, `isPackingEdgeLabel_patchTriangulation` (`Defs.lean`) |
| §4.1–§4.2, Theorem 4.1 | Closed flowers & Layout Process | `ClosedFlower`, `layoutProcessFlower`, `theorem_LP_repaired`, `theorem_LP_counterexample_*` (`FlowerLayout.lean`) |
| §4.3, Lemma 4.2 | Cyclic shift & reversal invariance | `ClosedFlower.rotate`, `ClosedFlower.reverse`, `schwarzian_rotate`, `schwarzian_reverse` (`FlowerLayout.lean`) |
| §4.4.1–§4.4.4, Lemmas 4.3–4.4 | $3$-, $4$-, $5$-, and $6$-flowers | `threeFlower`, `lemma_3f`, `fourFlower`, `lemma_4f`, `fiveFlower_*`, `sixFlower_*` (`FlowerLayout.lean`) |
| §4.4.5, Theorem 4.5, Eqs. (10)–(16) | Continuants $\mathfrak{C}_j$, $\mathfrak{U}_n$, and general un-branched criterion | `flowerC`, `flowerU`, `flowerU_four`, `theorem_unbranched`, `adjoin_sqrt_three_of_isUnbranched`, `flowerVariety` (`Continuants.lean`, `FlowerCriteria.lean`) |
| §4.5, Theorem 4.6 | Univalence criterion | `UnivalentCondA`, `UnivalentCondB`, `theorem_univalent` (`FlowerCriteria.lean`) |
| §4.6 | Branched flowers | `branchedFiveFlower`, `degenerateBranchedFourFlower` (`FlowerCriteria.lean`) |
| §5.1 | Uniform flowers & hidden disc | `uniformFlower`, `branchedUniformFlower`, `uniformHiddenDisc`, `isUniform_of_exists_common_tangent_disc` (`UniformAndExtremal.lean`) |
| §5.2, Lemma 5.1 | Extremal univalent flowers | `extremalFlower`, `uParam_le_of_isUnivalent`, `existsUnique_psl_smul_extremalFlower`, `lemma_extremal_flower_repaired` (`UniformAndExtremal.lean`) |
| §5.3 | Alternating $6$-flowers & soccerball flowers | `alternatingSixFlower`, `alternating6_mul_eq_one`, `soccerUnivalentS`, `soccerBranchedS` (`SoccerDoyle.lean`) |
| §5.4 | Doyle $6$-flowers | `doyleFlower`, `doyle_u_eq`, `doyleSixFlowerOfParams` (`SoccerDoyle.lean`) |
| §5.5 | Ring Lemma flowers, Fibonacci & Farey mediants | `ring_local_schwarzians`, `ringFlower`, `scaledFordDisc`, `ringFarey`, `ringRadius`, `ringFlower_uParam`, `tendsto_ringRadius_ratio` (`RingLemma.lean`) |
| Appendix A (§A.1–§A.3) | Layout computations & chain rules | `intrinsicSchwarzian_eq_add_discreteSchwarzian_mul_deriv`, `discreteSchwarzian_precomp_deriv`, `sit1_*`, `sit2_*`, `sit34_*`, `halfPlaneFace_*` (`AppendixComputations.lean`) |

---

## Formalization Notes

Five localized discrepancies in `SchwarzSubmission.tex` (`arXiv:2503.06334v1`) under its standing hypotheses were identified, verified via mechanized counterexamples on genuine geometric carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and paired with sharp repaired statements:

1. **Theorem 4.1 (§4.2) — Boundary and Penultimate Admissibility Conditions**:
   - *Source statement*: Given schwarzians $\{s_1, \dots, s_{n-3}\}$, the Layout Process results in a legitimate $n$-flower except when (a) $c_{n-2}$ is tangent to $C$ at $\infty$ or (b) the computed $s_0$ exceeds $1$.
   - *Note*: Even under the paper's standing admissibility condition $s_j \in (-\infty, 1)$, i.e. $u_j = 1 - s_j > 0$ (§4.3), with $c_{n-2}$ tangent to $C$ at a finite point, two additional failure modes occur:
     - **Boundary coincidence $s_0 = 1$ ($u_0 = 0$, $t_{n-1} = 0$)**: the closing petal $c_{n-1} = B(-i, 1)$ coincides with $c_1$, so adjacent petals are not distinct and $s_0 < 1$ fails even though $\neg(s_0 > 1)$ (witnessed at $n = 5$, $u_1 = \frac{1}{2\sqrt{3}}$, $u_2 = \frac{1}{\sqrt{3}}$).
     - **Penultimate admissibility failure $s_{n-2} \ge 1$ ($u_{n-2} \le 0$)**: the computed penultimate schwarzian can satisfy $s_{n-2} \ge 1$ while $s_0 < 1$, when $c_{n-3}$ and $c_{n-1}$ lie on the same side of $c_{n-2}$ (witnessed at $n = 5$, $s_1 = 0$, $s_2 = 5/6$, where $c_3 = B(-\frac{2}{\sqrt{3}} - 4i, 4)$ overlaps $c_0$ while $c_2 = B(\frac{2}{\sqrt{3}} - \frac{i}{3}, \frac{1}{3})$ and $c_4 = B(4 - \frac{2}{\sqrt{3}} - i, 1)$ have disjoint open discs on the right side of $c_3$, giving $s_0 = \frac{4}{3} - \frac{2}{\sqrt{3}} < 1$ yet $s_3 = 3 - \frac{2}{\sqrt{3}} > 1$).
   - *Formalized counterexamples and sharp repair* (`FlowerLayout.lean`):
     `Papers.arxiv_2503_06334.theorem_LP_counterexample_boundary_coincidence`,
     `Papers.arxiv_2503_06334.theorem_LP_counterexample_penultimate_overlap`, and
     `Papers.arxiv_2503_06334.theorem_LP_repaired` (for $n \ge 4$ and $s_1, \dots, s_{n-3} < 1$ with $c_{n-2}$ not tangent to $C$ at $\infty$, the Layout Process yields a normalized closed $n$-flower with $s_{n-1} < 1$, and it is admissible iff **both** $s_0 < 1$ and $s_{n-2} < 1$).

2. **Explicit $\mathfrak{U}_7$ Expansion (Eq. (12), §4.4.5) — Spurious Factor of $3$ in Numerator**:
   - *Source statement*: Displays $u_5 = \mathfrak{U}_7(u_1, u_2, u_3, u_4) = \frac{3(3u_{1,2,3} - u_1 - u_3) + 1/\sqrt{3}}{3(3u_{1,2,3,4} - u_{1,2} - u_{1,4} - u_{3,4}) + 1}$.
   - *Note*: From the unnumbered $\mathfrak{U}_n$ formula in §4.4.5, $\mathfrak{U}_7(u_1,u_2,u_3,u_4) = \frac{1 + \mathfrak{C}_4}{\sqrt{3}\,\mathfrak{C}_5}$ with $\mathfrak{C}_4 = \sqrt{3}(3u_1 u_2 u_3 - u_1 - u_3)$ and $\mathfrak{C}_5 = 3(3u_{1,2,3,4} - u_{1,2} - u_{1,4} - u_{3,4}) + 1$ (Eq. (10)), dividing numerator and denominator by $\sqrt{3}$ yields numerator $(3u_1 u_2 u_3 - u_1 - u_3) + 1/\sqrt{3}$ without the leading factor of $3$. At $(1, 1, 1, 1)$, all prefix continuants are strictly positive (`flowerCTailPos [1, 1, 1, 1]`), yet $\mathfrak{U}_7(1, 1, 1, 1) = 1 + 1/\sqrt{3} \neq 3 + 1/\sqrt{3}$.
   - *Formalized counterexample and sharp repair* (`Continuants.lean`):
     `Papers.arxiv_2503_06334.flowerU_four_literal_counterexample` and
     `Papers.arxiv_2503_06334.flowerU_four`.

3. **Lemma 5.1 (Extremal Flowers Lemma, §5.2) — Final Entry Printed as $u_0$ Instead of $s_0$**:
   - *Source statement*: The displayed multiset prints the final entry as $\frac{n-2}{\sqrt{3}}$ rather than $1 - \frac{n-2}{\sqrt{3}}$.
   - *Note*: The quantity $\frac{n-2}{\sqrt{3}}$ is $u_0 = 1 - s_0$ rather than the schwarzian $s_0 = 1 - \frac{n-2}{\sqrt{3}} = \frac{\sqrt{3} - (n-2)}{\sqrt{3}}$. Even for $n = 3$, Lemma 4.3 (§4.4.1) gives $s = 1 - \frac{1}{\sqrt{3}} \neq \frac{1}{\sqrt{3}}$, and for every $n \ge 4$, $\frac{n-2}{\sqrt{3}} > 1$ violates standing admissibility $s < 1$.
   - *Formalized counterexample and sharp repair* (`UniformAndExtremal.lean`):
     `Papers.arxiv_2503_06334.extremal_lemma_literal_counterexample`,
     `Papers.arxiv_2503_06334.existsUnique_psl_smul_extremalFlower`, and
     `Papers.arxiv_2503_06334.lemma_extremal_flower_repaired`.

4. **Alternating 6-Flowers (§5.3) — Shifted Petal Indices for $r = 1/4$ and Tangent/Overlapping Petals**:
   - *Source statement*: States that for $s \le \mathfrak{s}_3$ in a normalized alternating $6$-flower, circle $c_4$ has radius $r_4 = 1/4$, and that $c_3, c_5$ are tangent at $s = \mathfrak{s}_3$ and overlap for $s > \mathfrak{s}_3$.
   - *Note*: Under the paper's $0$-based normalized flower indexing (§4.1), the normalized petal radii are $r_1 = 1$, $r_2 = \frac{1}{3u^2}$, $r_3 = \frac{1}{4}$, $r_4 = \frac{1}{3u^2}$, $r_5 = 1$. Hence $c_3$ (not $c_4$) has constant radius $1/4$, and petals $c_2, c_4$ (or $c_1, c_5$ under the shifted phase), rather than $c_3, c_5$, become externally tangent at $s = \mathfrak{s}_3$ and overlap for $s > \mathfrak{s}_3$.
   - *Formalized counterexample and sharp repair* (`SoccerDoyle.lean`):
     `Papers.arxiv_2503_06334.alternatingSixFlower_literal_index_counterexample`,
     `Papers.arxiv_2503_06334.alternatingSixFlower_normRad_three`,
     `Papers.arxiv_2503_06334.alternatingSixFlower_petals_two_four_areTangent_iff`,
     `Papers.arxiv_2503_06334.alternatingSixFlower_descartes_at_s3`,
     `Papers.arxiv_2503_06334.alternatingSixFlower_petals_two_four_overlap_iff`, and
     `Papers.arxiv_2503_06334.alternatingSixFlower_isUnivalent_iff`.

5. **Ring Lemma $u$-Sequence (§5.5) — Two Entries Equal to $2/\sqrt{3}$**:
   - *Source statement*: Displays $\{\sqrt{3}, \dots, \sqrt{3}, \frac{1}{\sqrt{3}}, \frac{2}{\sqrt{3}}, \sqrt{3}, \dots, \sqrt{3}, \frac{1}{\sqrt{3}}\}$, with only one $2/\sqrt{3}$ entry and $n - 3$ copies of $\sqrt{3}$.
   - *Note*: For every $n \ge 4$, the Ring Lemma $n$-flower has **two** distinct petals with $u = 2/\sqrt{3}$ (the stationary initial degree-$4$ petal $c_1$ and the smaller neighbor of the newly inserted petal, at `ringIndex n j = n - 3`) and $n - 4$ copies of $\sqrt{3}$. Moreover, at $n = 5$, the single-$2/\sqrt{3}$ tuple $(1/\sqrt{3}, \sqrt{3}, 1/\sqrt{3}, 2/\sqrt{3}, \sqrt{3})$ does not lie in `unbranchedFlowerSpace 5`.
   - *Formalized counterexample and sharp repair* (`RingLemma.lean`):
     `Papers.arxiv_2503_06334.ringFlower_literal_uSeq_counterexample` and
     `Papers.arxiv_2503_06334.ringFlower_uParam`.

---

## Notes on Figures and Numerical Examples

All geometric constructions, tangency relations, flower layouts, and parameter formulas depicted
in Figures 1–24 of `SchwarzSubmission.tex` (and illustrated numerically via `CirclePack`) are
formalized analytically over `OnePoint ℂ`, `PSL(2, ℂ)`, and `ℝ`. No external datasets or plots
are used; all results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
