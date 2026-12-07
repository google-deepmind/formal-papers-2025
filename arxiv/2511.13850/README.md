# Condensations with Extra Properties (`arXiv:2511.13850v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the research article *Condensations with extra properties* by István Juhász,
Jan van Mill, and Lajos Soukup.

## Source & Attribution

- **Title**: *Condensations with extra properties*
- **Authors / Creators**: István Juhász, Jan van Mill, and Lajos Soukup
- **Source & Publication**: `arXiv:2511.13850v1` (<https://arxiv.org/abs/2511.13850>, staged TeX
  source `Condensations_4.tex`), published in *Canadian Mathematical Bulletin* (2026), DOI
  <https://doi.org/10.4153/s0008439526101726>
- **Source License / Public-Domain Dedication**: CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 4(c) of the CC0 1.0 Legal Code, the source work
  is provided "as-is", without warranties or representations of any kind, express or implied.
- **Adaptation / Modification Notice**: The Lean 4 modules under `Papers/arxiv_2511_13850/` and
  `Papers/arxiv_2511_13850.lean`, together with this `README.md`, are an AI-generated
  formalization adapted from the source preprint `arXiv:2511.13850v1`.
- **Non-Endorsement Notice**: This adaptation does not imply endorsement by, or affiliation with,
  the original authors or publisher.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `ContinuumHypothesis` (`PaperLib.SetTheory.Cardinal.ContinuumHypothesis`): passed as an
    explicit `Prop` hypothesis in
    `Papers.arxiv_2511_13850.ch_star_subset_separableCompactSpectrum`,
    `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_weight_le_aleph1_of_ch`,
    `Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_card_le_aleph1_of_ch`,
    `Papers.arxiv_2511_13850.minimal_spectrum_eq_Icc_union_of_ch`,
    `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_omega1Tree_branches_of_ch`, and
    `Papers.arxiv_2511_13850.separableCompactSpectrum_inter_Ioo_eq_omega1Tree_branches_of_ch`.
  - `Papers.arxiv_2511_13850.LindelofSeparableCondensationQuestion` (`PositiveResults.lean`):
    open Question 3.3 formalized as a `Prop` definition.
  - `Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactSeparableQuestion`
    (`NondiscreteSpaces.lean`) and
    `Papers.arxiv_2511_13850.ArhangelskiiBuzyakovaCompactGroupQuestion` (`TopologicalGroups.lean`):
    Arhangel'skii and Buzyakova's Question 2.7 and compact case of Question 2.8 formalized as
    `Prop` definitions and refuted unconditionally in Lean.

## Mathematical Scope & Proof Architecture

All Lean declarations in `Papers/arxiv_2511_13850.lean` and `Papers/arxiv_2511_13850/*.lean` are
verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
custom axioms, zero `sorry` placeholders, and zero imported megatheorems:

- **Unconditional results in Sections 2, 3, 4.2, and 4.3**: Every positive theorem, obstruction
  theorem, remark, and negative counterexample in Sections 2, 3, 4.2, and 4.3—including both
  main theorems announced in the abstract answering Arhangel'skii and Buzyakova's Question 2.7 and
  the compact case of Question 2.8 in the negative—is proved unconditionally in Lean with standard
  Lean axioms.
- **Open Question 3.3**: Formalized as the `Prop` definition
  `Papers.arxiv_2511_13850.LindelofSeparableCondensationQuestion` in `PositiveResults.lean`.
- **Conditional CH characterizations and forcing-consistency discussion in Section 4.1**: In
  `DiscreteSpectrum.lean` and `TreeBranchSpectrum.lean`, the unconditionally valid properties of the
  separable compact cardinality spectrum $\mathbf{S}$ are proved under standard Lean axioms; the
  characterizations of $\mathbf{S}$ under the Continuum Hypothesis take `ContinuumHypothesis` as an
  explicit `Prop` hypothesis; and the metamathematical forcing-consistency discussion citing
  Poór–Shelah, Kunen, and Juhász–Soukup–Szentmiklóssy (lines 215–245) is formalized via its sharp
  spectrum-gap consequences under standard Lean axioms (and under `ContinuumHypothesis`), rather
  than constructing internal forcing extensions from those cited external papers.

## Module Structure & Source Mapping

The top-level entry point `Papers/arxiv_2511_13850.lean` re-exports seven modules under
`Papers/arxiv_2511_13850/`:

| Source section (`Condensations_4.tex`) | Lean module | Contents |
| :--- | :--- | :--- |
| Sections 1–2 (`lines 68–89`) & Section 3 (`lines 90–149`) | `Papers/arxiv_2511_13850/PositiveResults.lean` | Fixed-point property of the Hilbert cube and non-existence of compatible topological group structures; Theorem 3.1 on separable condensations of topological sums $\bigoplus_{\alpha < \kappa} X_\alpha$; Theorem 3.2(1)–(3) Baire category and continuum-decomposition obstructions; Open Question 3.3; concrete witnesses on $\bigoplus_{n \in \mathbb{N}} [0, 1]$. |
| Section 4.1 (`lines 163–205`, `227–245`) | `Papers/arxiv_2511_13850/DiscreteSpectrum.lean` | Canonical discrete space $D(\kappa)$ (`DiscreteSpace κ`); separable compact cardinality spectrum $\mathbf{S}$ (`separableCompactSpectrum`); discrete condensation characterizations; cardinal-exponent inclusions (via Mrówka–Isbell $\Psi$-spaces and Cantor cubes) and countable supremum closure `(**)` with non-vacuity witness; Parovichenko weight-$\aleph_1$ characterization and $\aleph_1$-supremum closure `(***)` under `ContinuumHypothesis`; minimal-spectrum and GCH discrete-counterexample consequences. |
| Section 4.1 (`lines 208–216`) | `Papers/arxiv_2511_13850/TreeBranchSpectrum.lean` | Canonical cofinal branches `Order.cofinalBranches` of $\kappa$-trees; explicit $\omega_1$-tree `DisjointCountableChainsOmega1` of cardinality $\aleph_1$ with zero cofinal branches; `ContinuumHypothesis` characterizations of $\mathbf{S}$ and $\mathbf{S} \cap (\aleph_1, 2^{\aleph_1})$ via cofinal branches of $\omega_1$-trees. |
| Section 3 Remark 3.4 (`lines 150–154`), Abstract (`line 58`) & Section 4.2 (`lines 156–162`, `264–267`) | `Papers/arxiv_2511_13850/NondiscreteSpaces.lean` | Remark 3.4 demonstrating the necessity of $\sigma$-compactness in Theorem 3.2 via an extremally disconnected countable space with $\omega$-bounded $\omega$-resolvable Stone–Čech remainder; general nowhere-separable compact-summand bridge; nondiscrete counterexamples via $\beta\mathbb{N} \setminus \mathbb{N}$, `UncountableOnePointCube`, and the universe-polymorphic continuum `NowhereSeparableCone`; negative answer to Arhangel'skii–Buzyakova Question 2.7 (`ArhangelskiiBuzyakovaCompactSeparableQuestion`). |
| Section 4.2 (`lines 267–268`) | `Papers/arxiv_2511_13850/LexicographicContinuum.lean` | Countable infinite powers `ℕ → OnePoint α` over arbitrary uncountable discrete spaces of size at most $\mathfrak{c}$ (with concrete witness on discrete $\mathbb{R}$), and the first-countable, compact linearly ordered nowhere-separable continuum `LexUnitIntervalCube` ($[0, 1]^{\mathbb{N}}_{\mathrm{lex}}$) with its countable-sum counterexample. |
| Section 4.2 (`lines 268–269`) | `Papers/arxiv_2511_13850/MeasureAlgebraExamples.lean` | Countable-chain-condition (`ccc`) compact nowhere-separable counterexamples: the Stone space `UnitIntervalMeasureStoneSpace` of the reduced measure algebra of $\mathbb{I}$ and its connected `ccc` cone `UnitIntervalMeasureStoneCone`, together with Suslin-property product and countable-sum permanence and countable-sum counterexamples. |
| Abstract (`lines 59–60`) & Section 4.3 (`lines 273–294`) | `Papers/arxiv_2511_13850/TopologicalGroups.lean` | Formalization and refutation of the compact case of Arhangel'skii–Buzyakova Question 2.8 (`ArhangelskiiBuzyakovaCompactGroupQuestion`); discrete topological groups of cardinality $\aleph_\omega$ condensing onto compact spaces but not onto compact topological groups; Proposition 4.1 proving that $\mathbb{R}$ condenses onto a compact space (the figure-eight) but onto no compact homogeneous space; products $\mathbb{Z} \times (\mathbb{S}^1)^\tau$ giving locally compact topological groups of cardinality $2^\kappa$ ($\kappa \ge \aleph_0$) condensing onto compact spaces but onto no compact homogeneous space or compact topological group. |

## Main Formalized Results

1. **Hilbert-Cube Preliminaries (`PositiveResults.lean`)**:
   - `Papers.arxiv_2511_13850.hasFixedPointProperty_hilbertCube` and
     `Papers.arxiv_2511_13850.not_exists_isTopologicalGroup_hilbertCube` (plus additive
     counterpart): $[0, 1]^{\mathbb{N}}$ has the fixed-point property and therefore admits no
     compatible topological group structure despite being topologically homogeneous.
2. **Positive Condensation & Obstruction Theorems (`PositiveResults.lean`)**:
   - `Papers.arxiv_2511_13850.condensesOnto_separable_of_sigma_weight_le_continuum` (Theorem 3.1):
     for $\aleph_0 \le \#I \le 2^{\mathfrak{c}}$ and nonempty Tychonoff spaces $X_i$ with
     $w(X_i) \le \mathfrak{c}$, $\bigoplus_{i \in I} X_i$ condenses onto an infinite separable
     Tychonoff space of weight at most $\max(\log \#I, \sup_i w(X_i))$.
   - `Papers.arxiv_2511_13850.exists_areSomewhereHomeomorphic_of_sigmaCompact_condensesOnto`,
     `Papers.arxiv_2511_13850.infinite_areSomewhereHomeomorphic_of_compact_condensesOnto`, and
     `Papers.arxiv_2511_13850.infinite_clopen_component_homeomorph_of_continuum_condensesOnto`
     (Theorem 3.2(1)–(3)).
3. **Separable Compact Spectrum & $\omega_1$-Trees (`DiscreteSpectrum.lean`, `TreeBranchSpectrum.lean`)**:
   - `Papers.arxiv_2511_13850.repaired_star_subset_separableCompactSpectrum` and
     `Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_countable`:
     $[\aleph_0, \mathfrak{c}] \cup \{2^\kappa : \aleph_0 < \kappa \le \mathfrak{c}\} \subseteq
     \mathbf{S}$ and countable supremum closure of $\mathbf{S}$ (with witness
     `Papers.arxiv_2511_13850.witness_sSup_mem_separableCompactSpectrum_of_countable`).
   - `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_weight_le_aleph1_of_ch`,
     `Papers.arxiv_2511_13850.sSup_mem_separableCompactSpectrum_of_card_le_aleph1_of_ch`, and
     `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_omega1Tree_branches_of_ch`:
     characterizations and $\aleph_1$-closure of $\mathbf{S}$ under `ContinuumHypothesis`.
   - `Papers.arxiv_2511_13850.discreteSpace_condensesOnto_separable_not_compact_iff` and
     `Papers.arxiv_2511_13850.discreteSpace_counterexample_of_minimal_spectrum`: discrete
     counterexample characterization for $\mathfrak{c} < \kappa < 2^{\mathfrak{c}}$ outside
     $\mathbf{S}$.
4. **Nondiscrete Counterexamples to Question 2.7 (`NondiscreteSpaces.lean`, `LexicographicContinuum.lean`, `MeasureAlgebraExamples.lean`)**:
   - `Papers.arxiv_2511_13850.remark_nonSigmaCompact_nowhereSeparable_condensesOnto_compact_separable`
     (Remark 3.4).
   - `Papers.arxiv_2511_13850.sigma_nat_natStoneCechRemainder_counterexample`,
     `Papers.arxiv_2511_13850.sigma_nat_pi_onePoint_discrete_counterexample` (with witness
     `Papers.arxiv_2511_13850.witness_sigma_nat_pi_onePoint_discrete_counterexample`),
     `Papers.arxiv_2511_13850.sigma_nat_uncountableOnePointCube_counterexample`,
     `Papers.arxiv_2511_13850.sigma_nat_lexUnitIntervalCube_counterexample`,
     `Papers.arxiv_2511_13850.exists_firstCountable_linearOrder_continuum_counterexample`,
     `Papers.arxiv_2511_13850.sigma_nat_unitIntervalMeasureStoneSpace_counterexample`,
     `Papers.arxiv_2511_13850.sigma_nat_unitIntervalMeasureStoneCone_counterexample`,
     `Papers.arxiv_2511_13850.sigma_nat_nowhereSeparableCone_counterexample`,
     `Papers.arxiv_2511_13850.exists_locallyCompact_condensesOnto_separable_not_compact_separable`,
     and `Papers.arxiv_2511_13850.not_arhangelskiiBuzyakovaCompactSeparableQuestion`.
5. **Topological Group Counterexamples to Question 2.8 (`TopologicalGroups.lean`)**:
   - `Papers.arxiv_2511_13850.exists_discrete_group_aleph_omega_counterexample` and
     `Papers.arxiv_2511_13850.not_arhangelskiiBuzyakovaCompactGroupQuestion`: discrete group of
     cardinality $\aleph_\omega$ condensing onto a compact space but onto no compact topological
     group, refuting the compact case of Arhangel'skii–Buzyakova Question 2.8.
   - `Papers.arxiv_2511_13850.real_condensesOnto_compact_and_not_compact_homogeneous`
     (Proposition 4.1): $\mathbb{R}$ condenses onto an infinite compact Tychonoff space, but onto
     no compact Hausdorff homogeneous space.
   - `Papers.arxiv_2511_13850.exists_locallyCompact_group_two_pow_condensesOnto_compact_not_compact_group`:
     for every $\kappa \ge \aleph_0$ (as required by the paper's standing convention in Section 1,
     `line 69`, that all spaces under discussion are infinite, matching `line 293` where
     $\tau \ge \omega$), a locally compact Tychonoff group of cardinality $2^\kappa$ condenses onto
     a compact Tychonoff space, but onto no compact Tychonoff homogeneous space or compact Tychonoff
     topological group.

## Formalization Notes

Two minor typographical/boundary discrepancies in the introductory set-theoretic summary of
Section 4.1 in `Condensations_4.tex` (`arXiv:2511.13850v1`) neither
affect the main results of the paper nor obstruct downstream claims; both are formalized via
standard-Lean-axioms counterexamples alongside their sharp repaired statements:

1. **Exponent upper bound in condition `(*)` (`Condensations_4.tex:179`, `arXiv:2511.13850v1`)**:
   - *Compiled source statement*: Condition `(*)` writes
     $[\omega, \mathfrak{c}] \cup \{2^\kappa : \omega < \kappa \le 2^{\mathfrak{c}}\} \subset \mathbf{S}$.
     Since every separable Hausdorff space $Y$ satisfies $|Y| \le 2^{\mathfrak{c}}$ (`line 168`),
     taking $\kappa = 2^{\mathfrak{c}}$ yields $2^{2^{\mathfrak{c}}} > 2^{\mathfrak{c}}$ outside
     $\mathbf{S}$; the upper bound $2^{\mathfrak{c}}$ on $\kappa$ is a typographical slip for
     $\mathfrak{c}$ (confirmed at `lines 187–188`, where under CH the authors write that `(*)`
     reduces to $\{\omega, \omega_1, 2^{\omega_1}\} \subset \mathbf{S}$).
   - *Lean formalization (`Papers/arxiv_2511_13850/DiscreteSpectrum.lean`)*:
     `Papers.arxiv_2511_13850.not_mem_separableCompactSpectrum_two_power_two_power_continuum`
     and `Papers.arxiv_2511_13850.not_literal_star_subset_separableCompactSpectrum` refute the
     literal upper bound $2^{\mathfrak{c}}$, while
     `Papers.arxiv_2511_13850.repaired_star_subset_separableCompactSpectrum` (and its CH
     specialization `Papers.arxiv_2511_13850.ch_star_subset_separableCompactSpectrum`) proves the
     repaired inclusion
     $[\aleph_0, \mathfrak{c}] \cup \{2^\kappa : \aleph_0 < \kappa \le \mathfrak{c}\} \subseteq \mathbf{S}$.

2. **Infinite-branch lower bound in the $\omega_1$-tree characterization (`Condensations_4.tex:210`, `arXiv:2511.13850v1`)**:
   - *Compiled source statement*: Under CH, the spectrum $\mathbf{S}$ is written as
     $\mathbf{S} = \{|\mathrm{br}(T)| : T \text{ is a tree with } \mathrm{ht}(T) = |T| = \omega_1\}$.
     Under the paper's standing convention that all topological spaces under discussion are
     infinite (`line 69`; reflected on `lines 168` and `188` where $\min \mathbf{S} = \omega$),
     every cardinal in $\mathbf{S}$ is infinite ($\ge \aleph_0$). However, a tree $T$ of height
     $\omega_1$ and cardinality $\aleph_1$ can have finitely many or zero cofinal branches (for
     example, the disjoint union over all successor $\gamma < \omega_1$ of well-ordered chains of
     order type $\gamma$), yielding $|\mathrm{br}(T)| = 0 \notin \mathbf{S}$. In the paper's
     subsequent analysis of $(\omega_1, 2^{\omega_1}) \cap \mathbf{S}$ (`line 189`), every
     cardinal is uncountable and this boundary case does not arise.
   - *Lean formalization (`Papers/arxiv_2511_13850/TreeBranchSpectrum.lean`)*:
     `Papers.arxiv_2511_13850.DisjointCountableChainsOmega1` (with
     `Papers.arxiv_2511_13850.isOmega1Tree_disjointCountableChainsOmega1`,
     `Papers.arxiv_2511_13850.cardinalMk_disjointCountableChainsOmega1`,
     `Papers.arxiv_2511_13850.cofinalBranches_disjointCountableChainsOmega1_eq_empty`, and
     `Papers.arxiv_2511_13850.cardinalMk_cofinalBranches_disjointCountableChainsOmega1`) and
     `Papers.arxiv_2511_13850.not_literal_tree_branch_eq_separableCompactSpectrum` formalize the
     zero-branch $\omega_1$-tree counterexample, while
     `Papers.arxiv_2511_13850.separableCompactSpectrum_eq_omega1Tree_branches_of_ch` (requiring
     $\aleph_0 \le |\mathrm{br}(T)|$) and
     `Papers.arxiv_2511_13850.separableCompactSpectrum_inter_Ioo_eq_omega1Tree_branches_of_ch`
     (unrestricted equality on $(\aleph_1, 2^{\aleph_1})$) prove the repaired characterizations
     under `ContinuumHypothesis`.
