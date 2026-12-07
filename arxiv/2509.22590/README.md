# New examples in the study of selectively separable spaces (`arXiv:2509.22590`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Alan Dow and Hayden Pecoraro, *New examples in the study of selectively
separable spaces* (`arXiv:2509.22590v2`, `Hseparable.tex`).

Every formalized declaration and proof is verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and no extra axioms or megatheorems. All
compiled theorems, propositions, lemmas, definitions, and proof claims in `Hseparable.tex` are
formalized, with two minor formalization adjustments documented in
[Formalization Notes](#formalization-notes): Proposition 7 (missing $\kappa > \aleph_0$, disproved
at $\kappa = \aleph_0$ and repaired) and Proposition 8 (making the section's standing crowdedness
convention explicit via `IsCrowdedBasis τ`).

## Formalization Notes

This section records the formalization adjustments made while formalizing Alan Dow and Hayden
Pecoraro, *New examples in the study of selectively separable spaces* (`arXiv:2509.22590v2`,
`Hseparable.tex`).

### 1. Uncountability hypothesis in Proposition 7

- **Location**: `Hseparable.tex:201-206` (Proposition 7, `arXiv:2509.22590v2`).
- **Compiled statement**: "For any regular cardinal $\kappa \le \mathfrak{c}$ and any
  $S \subset H(\mathfrak{c}^+)$ of cardinality less than $\kappa$, there is an elementary submodel
  $M$ of $H(\mathfrak{c}^+)$ satisfying that $S \subset M$, $|M| < \kappa$, and $M \cap \kappa$
  is an element of $\kappa$."
- **Formalization note**: Every elementary submodel $M$ of $H(\mathfrak{c}^+)$ contains all
  first-order definable finite von Neumann ordinals, and hence has cardinality $|M| \ge \aleph_0$.
  Consequently, when $\kappa = \aleph_0$ (which is regular and satisfies $\aleph_0 \le \mathfrak{c}$)
  and $S = \emptyset$ (so $|S| = 0 < \aleph_0$), no elementary submodel $M \prec H(\mathfrak{c}^+)$
  can satisfy $|M| < \kappa$.
- **Counterexample theorem**:
  `Papers.arxiv_2509_22590.prop2_false_at_aleph0` (`Papers/arxiv_2509_22590/MainLemma.lean`)
  provides a counterexample to the literal universal statement at $\kappa = \aleph_0$ and
  $S = \emptyset$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Repair and downstream impact**: Adding the uncountability hypothesis $\kappa > \aleph_0$
  (`Cardinal.aleph0 < κ`) yields the amended statement proved in
  `Papers.arxiv_2509_22590.exists_elementarySubmodel_hereditarilyLt_continuum_succ`
  (`Papers/arxiv_2509_22590/MainLemma.lean`). Since every application in the paper uses
  $\kappa = \mathfrak{b}$ (and $\aleph_0 < \mathfrak{b}$ unconditionally), all downstream
  constructions and theorems are unaffected.

### 2. Explicit crowdedness hypothesis in Proposition 8

- **Location**: `Hseparable.tex:221-231` (Proposition 8, `arXiv:2509.22590v2`).
- **Compiled statement**: Assumes a descending sequence $\{D_n : n \in \omega\}$ of $\tau$-dense
  subsets of $\mathbb{Q}$ for a clopen basis $\tau \supseteq \tau_0$ with $|\tau| < \mathfrak{b}$,
  and asserts the existence of $f \in \omega^\omega$ such that every $W \in \tau$ containing $q$
  meets $H^q_n = I(q, f) \cap D_n \cap (U(q, n) \setminus U(q, f(n)))$ for all but finitely many
  $n \in \omega$.
- **Formalization note**: The paper's own proof explicitly invokes crowdedness ("By assumption $q$
  is not $\tau$-isolated") from the standing setup of Section 2 to guarantee that
  $W \cap (U(q, n) \setminus U(q, n + 1))$ is non-empty for infinitely many $n$. If $q$ were
  $\tau$-isolated, then $W = \{q\} \in \tau$ would be disjoint from $H^q_n \subseteq I(q, f)
  \subseteq \mathbb{Q} \setminus \{q\}$ for every $n$.
- **Formalized statement**: `Papers.arxiv_2509_22590.dense_selector_of_card_lt_boundingNumber`
  (`Papers/arxiv_2509_22590/MainLemma.lean`) makes the standing crowdedness convention explicit via
  `IsCrowdedBasis τ` (and drops the unused hypothesis that $\{D_n : n \in \omega\}$ is descending).

## Source & Attribution

- **Title**: *New examples in the study of selectively separable spaces*
- **Author(s)**: Alan Dow, Hayden Pecoraro
- **Copyright**: Copyright © 2025 Alan Dow, Hayden Pecoraro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.22590 (`arXiv:2509.22590v2`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- **`Papers/arxiv_2509_22590.lean`**: Root export module re-exporting all submodules below.
- **`PaperLib/Topology/SelectionPrinciples/SelectiveSeparability.lean`**: Paper-independent
  definitions and hierarchy for $M$-, $H$-, $mH$-, and $wH$-separability (`Topology.IsMSeparableSpace`,
  `Topology.IsHSeparableSpace`, `Topology.IsMHSeparableSpace`, `Topology.IsWHSeparableSpace`),
  homeomorphism invariance, $\mathfrak{p} \le \mathfrak{b}$, and the cardinal/sequential criteria
  ($\pi(X) < \mathfrak{b} \implies H$-separable, countable Hausdorff Fréchet–Urysohn $\implies$
  $mH$-separable, $w(X) < \mathfrak{p} \implies$ Fréchet–Urysohn).
- **`Papers/arxiv_2509_22590/Defs.lean`**: Enumeration $\{q_n : n \in \omega\}$ of $\mathbb{Q}$,
  clopen rational topology $\tau_0$, clopen bases and countable partition extensions, $I(q, f)$
  and $I(q, f, n)$ (Definition 6), sequential closure idempotence $(A^{(1)})^{(1)} = A^{(1)}$ for
  bases of size $< \mathfrak{b}$, the dense partition $\{Q_t : t \in 2^{<\omega}\}$, and the
  unbounded family $\{f_\alpha : \alpha < \mathfrak{b}\}$.
- **`Papers/arxiv_2509_22590/MainLemma.lean`**: ZFC encodings into `ZFSet.{0}`, Proposition 7
  counterexample and repaired existence theorem, Proposition 8 (selectors for crowded clopen bases
  of cardinality $< \mathfrak{b}$), Proposition 9, Lemma 10 (and Claim 1), and Lemma 11.
- **`Papers/arxiv_2509_22590/BranchSelection.lean`**: Regularity of $\mathfrak{b}$, existence of
  $\tau_0$-converging sequences inside $Q_t$, prefix chain/antichain dichotomy, and selection of
  branches $\rho \in 2^\omega$ whose branch sets are almost disjoint from families of size
  $< \mathfrak{c}$.
- **`Papers/arxiv_2509_22590/StageConstruction.lean`**: Transfinite length-$\mathfrak{b}$ recursive
  construction of elementary submodels $\{M_\alpha : \alpha < \mathfrak{b}\}$, clopen bases
  $\{\tau_\alpha : \alpha < \mathfrak{b}\}$, branches $\{\rho_\alpha : \alpha < \mathfrak{b}\}$,
  dominating functions $\{\hat{f}_{\delta_\beta}\}$, and the limit topology $\tau_{\mathfrak{b}}$
  with $\pi(\mathbb{Q}, \tau_{\mathfrak{b}}) = \mathfrak{b}$ and non-$H$-separability.
- **`Papers/arxiv_2509_22590/ExampleBEqualsC.lean`**: Length-$\mathfrak{c}$ construction under
  $\mathfrak{b} = \mathfrak{c}$ proving Theorems 2 and 12.
- **`Papers/arxiv_2509_22590/ExamplePEqualsB.lean`**: Verification that $(\mathbb{Q},
  \tau_{\mathfrak{b}})$ is Fréchet–Urysohn under $\mathfrak{p} = \mathfrak{b}$ (Claims 2–6 and
  Theorems 3 and 14) together with Corollary 4 under $\mathfrak{c} \le \aleph_2$.
- **`Papers/arxiv_2509_22590/ExampleZFC.lean`**: Unconditional proof under standard Lean axioms
  that $(\mathbb{Q}, \tau_{\mathfrak{b}})$ is $mH$-separable (Theorems 1 and 13).

## Theorem Correspondence

| Paper Result (`Hseparable.tex`) | Lean Declaration | Module |
|:--- |:--- |:--- |
| Definition 5 (lines 118–126) | `Topology.IsMSeparableSpace`, `Topology.IsHSeparableSpace`, `Topology.IsMHSeparableSpace`, `Topology.IsWHSeparableSpace` | `PaperLib/.../SelectiveSeparability.lean` |
| Theorem 1 (lines 87–89) | `Papers.arxiv_2509_22590.exists_countable_t2_zeroDim_isWHSeparable_not_isHSeparable` | `ExampleZFC.lean` |
| Theorems 2 and 12 ($\mathfrak{b} = \mathfrak{c}$, lines 91–93, 516–520) | `Papers.arxiv_2509_22590.exists_countable_frechetUrysohn_not_isHSeparable_piWeight_continuum` | `ExampleBEqualsC.lean` |
| Theorems 3 and 14 ($\mathfrak{p} = \mathfrak{b}$, lines 95–97, 900–903) | `Papers.arxiv_2509_22590.exists_countable_frechetUrysohn_not_isHSeparable_piWeight_boundingNumber` | `ExamplePEqualsB.lean` |
| Corollary 4 ($\mathfrak{c} \le \omega_2$, lines 99–101) | `Papers.arxiv_2509_22590.exists_countable_frechetUrysohn_not_isHSeparable_piWeight_b_of_c_le_alephTwo` | `ExamplePEqualsB.lean` |
| Definition 6 ($I(q, f)$, lines 186–194) | `Papers.arxiv_2509_22590.I_set`, `Papers.arxiv_2509_22590.I_slice` | `Defs.lean` |
| Proposition 7 (lines 201–206) | `Papers.arxiv_2509_22590.prop2_false_at_aleph0` (disproof), `Papers.arxiv_2509_22590.exists_elementarySubmodel_hereditarilyLt_continuum_succ` (repaired) | `MainLemma.lean` |
| Proposition 8 (lines 221–231) | `Papers.arxiv_2509_22590.dense_selector_of_card_lt_boundingNumber` | `MainLemma.lean` |
| Proposition 9 (lines 278–296) | `Papers.arxiv_2509_22590.closure_of_ringRule` | `MainLemma.lean` |
| Lemma 10 & Claim 1 (lines 324–363) | `Papers.arxiv_2509_22590.exists_extension_mainLemma` | `MainLemma.lean` |
| Lemma 11 (lines 473–484) | `Papers.arxiv_2509_22590.not_isHSeparableSpace_of_dense_Q_part` | `MainLemma.lean` |
| Theorem 13 (lines 634–637) | `Papers.arxiv_2509_22590.exists_countable_isMHSeparable_not_isHSeparable`, `Papers.arxiv_2509_22590.exists_countable_t2_zeroDim_isMHSeparable_not_isHSeparable` | `ExampleZFC.lean` |
| Claims 2–6 (lines 1047–1164) | Verified inside `Papers.arxiv_2509_22590.frechetUrysohnSpace_tau_b` | `ExamplePEqualsB.lean` |

## Notes

- Proposition 7 (`Hseparable.tex:201-206`) omits $\kappa > \aleph_0$ and fails at $\kappa = \aleph_0$,
  $S = \emptyset$ (`prop2_false_at_aleph0`); adding `Cardinal.aleph0 < κ` repairs it
  (`exists_elementarySubmodel_hereditarilyLt_continuum_succ`), and all paper applications use
  $\kappa = \mathfrak{b} > \aleph_0$. Proposition 8 (`Hseparable.tex:221-231`) makes the section's
  standing crowdedness convention explicit via `IsCrowdedBasis τ`. See
  [Formalization Notes](#formalization-notes).
- Theorems 12 and 14 in `Hseparable.tex` (lines 516–520 and 900–903) restate Theorems 2 and 3 with
  some topological adjectives (`Hausdorff`, `0-dimensional`, `$\pi$-weight`) implicit from the
  introduction (lines 91–97); the formalized theorems establish all properties from lines 91–97.
