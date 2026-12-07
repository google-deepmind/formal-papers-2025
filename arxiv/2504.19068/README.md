# Functions of Bounded Variation Arising from a Generalized Two-Normed Space (`arXiv:2504.19068v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, examples, propositions, and theorems of
`arXiv:2504.19068v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing Osmin Ferrer Villar,
Kandy Ferrer Sotelo, and Jaffeth Cure Arenas, *Functions of bounded variation arising from a
generalized two-normed space*, `arXiv:2504.19068v1` (27 April 2025).

### 1. Second-Slot Subadditivity on $\mathbb{W}^k \cap \mathbb{W}^l$ (`main.tex`, Section 4.1, Theorem 4.4(iii), lines 265, 272–278)

- **Compiled statement and proof (`arXiv:2504.19068v1`)**:
  For a generalized two-normed space $(\mathbb{W} \subset A \times B, \|\cdot, \cdot\|)$ and fixed
  $k, l \in B$, Theorem 4.4(iii) (`\label{ass}`, line 265) states
  $$V_a^b(g, \mathbb{W}^k \cap \mathbb{W}^l) \le V_a^b(g, \mathbb{W}^k) + V_a^b(g, \mathbb{W}^l)$$
  for $g \colon [a, b] \to \mathbb{W}^k \cap \mathbb{W}^l$ (line 272), and the proof (lines 274–277)
  expands the left-hand side as
  $$\sup \left\{ \sum_{i=1}^n \|g(t_i) - g(t_{i-1}), p\| \colon p \in \mathbb{W}^k \cap \mathbb{W}^l \right\}.$$

- **Mathematical note**:
  1. In Definition 4.1 (lines 228–235), the `2`-variation
     $$V_a^b(g, \mathbb{W}^k) = \sup \left\{ \sum_{i=1}^n \|g(t_i) - g(t_{i-1}), k\| \colon P \in \mathcal{P}([a, b]) \right\}$$
     depends explicitly on the vector $k \in B$ in the second slot of $\|\cdot, \cdot\|$, rather
     than on the subset $\mathbb{W}^k = \{a \in A \colon (a, k) \in \mathbb{W}\} \subseteq A$
     alone. On the Euclidean-scalar space $(\mathbb{C}^2 \times \mathbb{C}, \|\cdot, \cdot\|)$ of
     Example 3.2, the slices at $0 \in \mathbb{C}$ and
     $\sqrt{2} \in \mathbb{C}$ coincide ($\mathbb{W}^0 = \mathbb{W}^{\sqrt{2}} = \mathbb{C}^2$),
     yet the curve $g(x) = (x i, x i)$ on $[0, 1]$ has `2`-variation $0$ at $k = 0$ and `2`-variation
     $2$ at $k = \sqrt{2}$. Consequently, an arbitrary intersection $\mathbb{W}^k \cap \mathbb{W}^l
     \subseteq A$ does not by itself specify a direction in $B$.
  2. In the proof formula on line 274, when $A$ and $B$ are distinct spaces (such as
     $A = \mathbb{C}^2$ and $B = \mathbb{C}$ in Example 3.2), elements
     $p \in \mathbb{W}^k \cap \mathbb{W}^l \subseteq A$ do not belong to $B$. Moreover, even when
     $A = B = \mathbb{C}$ with $\mathbb{W} = \mathbb{C} \times \mathbb{C}$ and
     $\|x, y\| = |x| |y|$ (Proposition 3.7), taking $k = l = 1$,
     $[a, b] = [0, 1]$, and $g(t) = t$ yields $V_0^1(g, \mathbb{W}^1) + V_0^1(g, \mathbb{W}^1) =
     1 + 1 = 2$, whereas evaluating $\sum_{i=1}^n \|g(t_i) - g(t_{i-1}), p\|$ on the single-cell
     partition $P = \{0, 1\}$ at $p = 3 \in \mathbb{W}^1 \cap \mathbb{W}^1 = \mathbb{C}$ already
     produces $3 > 2$, and the set of such sums as $p$ ranges over $\mathbb{W}^1 \cap \mathbb{W}^1$
     is unbounded above by homogeneity `(G1)`.

- **Formalized counterexamples**:
  In `Papers/arxiv_2504_19068/Examples.lean` (`namespace Papers.arxiv_2504_19068`):
  - `complexPairTwoNorm_leftSlice_zero_eq_sqrt_two` and `twoVariation_zero_ne_twoVariation_sqrt_two`
    verify $\mathbb{W}^0 = \mathbb{W}^{\sqrt{2}}$ with $0 \ne 2$ for $g(x) = (x i, x i)$ on
    $[0, 1]$ in `complexPairTwoNorm`.
  - `ass_iii_proof_formula_exceeds_sum` and `not_bddAbove_ass_iii_proof_set` verify on
    `ofSeminormedSpaceSelf ℂ` ($[0, 1]$, $g(t) = t$, $k = l = 1$) that all hypotheses hold with
    $V_0^1(g, \mathbb{W}^1) + V_0^1(g, \mathbb{W}^1) = 2$, while $p = 3 \in \mathbb{W}^1 \cap
    \mathbb{W}^1$ gives partition sum $3 > 2$ and the set of sums over $p \in \mathbb{W}^1 \cap
    \mathbb{W}^1$ is not bounded above.

- **Amended statement formalized**:
  Because every right slice $\mathbb{W}_x = \{b \in B \colon (x, b) \in \mathbb{W}\}$ is a vector
  subspace of $B$, any $x \in \mathbb{W}^k \cap \mathbb{W}^l$ satisfies $(x, k + l) \in \mathbb{W}$,
  giving the subspace inclusion $\mathbb{W}^k \cap \mathbb{W}^l \subseteq \mathbb{W}^{k + l}$
  (`GeneralizedTwoNorm.inf_leftSlice_le_add` in `Papers/arxiv_2504_19068/Preliminaries.lean`).
  Applying Lewandowska's second-slot triangle inequality `(G2)` termwise along any partition of
  $[a, b]$ yields for every $g \colon [a, b] \to \mathbb{W}^k \cap \mathbb{W}^l$ the sharp
  second-slot subadditivity
  $$V_a^b(g, \mathbb{W}^{k + l}) \le V_a^b(g, \mathbb{W}^k) + V_a^b(g, \mathbb{W}^l),$$
  formalized in both extended-real and real forms as
  `GeneralizedTwoNorm.eTwoVariation_add_direction_le`,
  `GeneralizedTwoNorm.hasBoundedTwoVariation_add_direction`, and
  `GeneralizedTwoNorm.twoVariation_add_direction_le` in
  `Papers/arxiv_2504_19068/BoundedVariation.lean` (with equality realized on both `unitCastCurve`
  and `orthoLineCurve` in `Papers/arxiv_2504_19068/Examples.lean`).

## Source & Attribution

- **Title**: *Functions of bounded variation arising from a generalized two-normed space*
- **Author(s)**: Osmin Ferrer, Kandy Ferrer, Jaffeth Cure (manuscript byline: Osmin Ferrer Villar, Kandy Ferrer Sotelo, Jaffeth Cure Arenas)
- **Copyright**: Copyright © 2025 Osmin Ferrer, Kandy Ferrer, Jaffeth Cure (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19068 (`arXiv:2504.19068v1`, 27 April 2025); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, concrete examples, propositions, and theorems in Sections 3 and 4 of
`arXiv:2504.19068v1` are formalized in `namespace Papers.arxiv_2504_19068` and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom pillars
and no conditional open-conjecture hypotheses.

In Theorem 4.4(iii), where the compiled notation
$V_a^b(g, \mathbb{W}^k \cap \mathbb{W}^l)$ and its proof take a supremum over vectors
$p \in \mathbb{W}^k \cap \mathbb{W}^l \subseteq A$, we formalize the second-slot subadditivity
$V_a^b(g, \mathbb{W}^{k + l}) \le V_a^b(g, \mathbb{W}^k) + V_a^b(g, \mathbb{W}^l)$ induced by the
subspace inclusion $\mathbb{W}^k \cap \mathbb{W}^l \subseteq \mathbb{W}^{k + l}$ and Lewandowska's
axiom `(G2)`, alongside compiling counterexamples to the literal supremum-over-$p$ formula; see
`## Formalization Notes` for details.

## Section-to-Module Mapping

| Paper section (`arXiv:2504.19068v1`) | Lean module | Key formalized contents |
|:--- |:--- |:--- |
| Umbrella | `Papers/arxiv_2504_19068.lean` | Re-exports all paper modules (`Papers.arxiv_2504_19068`) |
| Section 3: Preliminaries | `Papers/arxiv_2504_19068/Preliminaries.lean` | `leftSliceSet`, `rightSliceSet`, `GeneralizedTwoNorm`, `GeneralizedTwoNormSpace`, `sliceSeminorm`, `complexPairTwoNorm` (Example 3.2), `orthoPairTwoNorm` (proper-subset benchmark), `IsTwoKBounded`, `IsSymmetricRelSet`, `GeneralizedSymmetricTwoNorm`, `ofGahlerTwoNormedSpace` (Proposition 3.6), `ofSeminormedSpaces` and `ofSeminormedSpaceSelf` (Proposition 3.7), `abs_eval_sub_eval_le` (Proposition 3.8), `IsTwoKTendsto`, `IsTwoKCauchySeq`, `IsGeneralizedTwoKBanach` |
| Section 4: Main results (general theory) | `Papers/arxiv_2504_19068/BoundedVariation.lean` | `partitionTwoVariation` (Definition 4.1), `eTwoVariation`, `twoVariation`, `HasBoundedTwoVariation` (Definition 4.5), scalar homogeneity and subadditivity `twoVariation_smul`, `twoVariation_add_le`, and `twoVariation_add_direction_le` (Theorem 4.4), Gähler bridge `ofGahlerTwoNormedSpace_twoVariation` (Remark 4.7), classical bounded-variation bridge `hasBoundedTwoVariation_of_boundedVariationOn` (Proposition 4.8), oscillation bound `sliceNorm_sub_le_twoVariation_of_lt` (Proposition 4.9), `(2, k)`-boundedness `HasBoundedTwoVariation.isTwoKBounded` (Theorem 4.10), `ℂ`-submodule `bvSubmodule` / `BoundedTwoVariationFun` (Theorem 4.12), subinterval additivity `twoVariation_restrict_add_le` and `twoVariation_restrict_add_eq` (Theorem 4.13), symmetric two-norm `bvSymmetricTwoNorm` (Theorem 4.14) |
| Section 4: Main results (examples & counterexamples) | `Papers/arxiv_2504_19068/Examples.lean` | Diagonal curve `diagImagCurve` with `twoVariation_diagImagCurve = 2 * (b - a)` (Example 4.3) and `bvSymmetricTwoNorm_diagImagCurve_self = 8 * |a| * (b - a)`, rational-irrational jump curve `ratJumpCurve` proving `isTwoKBounded_ratJumpCurve` and `not_hasBoundedTwoVariation_ratJumpCurve` (Example 4.11), Theorem 4.4(iii) counterexamples, and proper-subset joint witness `orthoLineCurve_joint_witness` |
