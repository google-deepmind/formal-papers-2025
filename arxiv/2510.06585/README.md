# Reversible Computations are Computations (`arXiv:2510.06585`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Reversible Computations are Computations* by Clément Aubert and Jean
Krivine (`arXiv:2510.06585v4`).

## Formalization Notes

The notes below record statement and example discrepancies identified while formalizing the compiled
LaTeX source of Clément Aubert and Jean Krivine, *Reversible Computations are Computations*,
`arXiv:2510.06585v4` (ENTICS final version submitted 2026-02-27, updated 2026-03-03; DOI
[10.46298/entics.16677](https://doi.org/10.46298/entics.16677)). Every item below is accompanied by
compiling Lean 4 counterexamples on genuine carriers satisfying the paper's standing assumptions
(countable event sets and rooted configuration structures) together with sharp amended statements.

---

### 1. Infinite-Configuration Connectedness in Theorem 5.3

- **Source location**: `main.tex`, lines 438–446 (Definition 5.1), lines 474–491 (Definition 5.2),
  and lines 495–497 (Theorem 5.3), in `arXiv:2510.06585v4` (submitted 2026-02-27).
- **Note**: Definition 5.1 defines $\mathit{Conf}(\mathbb{E})$ as all conflict-free, causally
  downward-closed subsets of $E$, while Definition 5.2 defines **Connected** by single-event removal
  ($x \neq \emptyset \Rightarrow \exists a \in x,\; x \setminus \{a\} \in \mathbb{C}$). Over a
  countably infinite event set $E = \mathbb{N}$ (satisfying Definition 2.1), the chain prime event
  structure $\mathbb{E} = (\mathbb{N}, \le, \emptyset)$ satisfies Definition 5.1 as well as
  Winskel's finite-causes condition ($\{m \mid m \le n\}$ is finite for every $n \in \mathbb{N}$),
  yet $x = \mathbb{N} \in \mathit{Conf}(\mathbb{E})$ has no causally maximal element: for every
  $a \in \mathbb{N}$, $a \le a + 1 \in \mathbb{N} \setminus \{a\}$, so
  $\mathbb{N} \setminus \{a\} \notin \mathit{Conf}(\mathbb{E})$ (in Winskel [Win82] and van
  Glabbeek–Plotkin [GlaPlo09], single-step connectedness applies to finite configurations).
- **Lean counterexample**: `Papers.arxiv_2510_06585.natChainES`,
  `isPrimeEventStructure_natChainES`, `finite_causalDownSet_natChainES`,
  `not_isConnected_configOfES_natChainES`, and `not_isStable_configOfES_natChainES` in
  `Papers/arxiv_2510_06585/StableOrbits.lean`.
- **Amended statements**:
  1. Restricted to finite configurations (`finConfigOfES`), stability holds unconditionally for
     every prime event structure (`isStable_finConfigOfES`).
  2. On full $\mathsf{C}(\mathbb{E})$ (`configOfES`), rootedness, bounded-union closure,
     intersection closure, ternary coherence, and arbitrary pairwise-compatible union closure hold
     unconditionally (`isRooted_configOfES`, `isBoundedUnionClosed_configOfES`,
     `isInterClosed_configOfES`, `isTernaryCoherent_configOfES`,
     `isPairwiseUnionClosed_configOfES`), while connectedness holds if and only if every nonempty
     configuration admits a causally maximal element (`isConnected_configOfES_iff`,
     `isStable_configOfES_of_forall_maximal`, and over finite event sets
     `isDomainStable_configOfES_of_finite` and `isStable_configOfES_of_finite`).

---

### 2. Empty Pairwise-Consistent Set and Directedness Clauses in Definition 5.4

- **Source location**: `main.tex`, lines 530–553 (Definition 5.4), in `arXiv:2510.06585v4`
  (submitted 2026-02-27).
- **Note**:
  1. Line 535 defines $Y \subseteq X$ to be **Pairwise consistent** *"if $Y \neq \emptyset$ and all
     its pairs of distinct elements form a consistent set"*. Excluding $Y = \emptyset$ makes the
     least element $\bot$ (in particular $\emptyset$ in every rooted configuration structure)
     vacuously a complete prime, since $\bot \sqsubseteq y$ for any $y$ chosen from a nonempty $Y$.
     On the single-event rooted domain-stable configuration structure
     $\mathbb{C} = (\{*\}, \{\emptyset, \{*\}\})$, $\emptyset$ then has empty immediate-predecessor
     set $\mathit{pred}_{\mathbb{C}}(\emptyset) = \emptyset$ (contradicting Proposition 7.1 and
     leaving $\delta_{\mathbb{C}}(\emptyset)$ undefined), and in Theorem 9.2 at $x = \emptyset$,
     $y^\dagger = \emptyset$, switching along $\lfloor \emptyset \rfloor$ negates the sign of
     $\emptyset$ so both primes become $+1$, whereas
     $\emptyset \odot \mathbb{C}[\emptyset] = \mathbb{C}[\emptyset]$ retains one $-1$ and one $+1$.
  2. Line 536 defines $Y \subseteq X$ to be **Directed** *"when $Y \neq \emptyset$ and
     $\bigsqcup^{\mathbb{P}} Y \in Y$"*. If every directed set already contains its least upper
     bound, then $x \sqsubseteq \bigsqcup^{\mathbb{P}} Y$ immediately witnesses $y =
     \bigsqcup^{\mathbb{P}} Y \in Y$ with $x \sqsubseteq y$, making every element of every partial
     order compact (for instance making $\mathbb{N}$ compact in $\mathcal{P}(\mathbb{N})$ with an
     infinite downset).
- **Lean counterexamples**: `Papers.arxiv_2510_06585.isLiteralCompletePrime_bot`,
  `immPreds_false_eq_empty`, and `isLiteralCompact_every` in
  `Papers/arxiv_2510_06585/EventStructures.lean`; `unitConf`, `isDomainStable_unitConf`,
  `isLiteralCompletePrime_empty_unitConf`, and `not_polarizedIsomorphic_unitLiteralPolarizedES` in
  `Papers/arxiv_2510_06585/SwitchAdequacy.lean`.
- **Amended definitions**: Following Winskel [Win82], `IsPairwiseConsistent` allows $Y = \emptyset$
  (so coherent posets have a bottom element $\bigsqcup \emptyset$ and $\bot$ is never a complete
  prime, `IsCompletePrime.not_bot`), and `IsDirectedSubset` is defined via nonemptiness together
  with `DirectedOn (· ≤ ·) Y`.

---

### 3. Finitary Support and Arbitrary Pairwise-Compatible Unions in Winskel's Domain Theorem

- **Source location**: `main.tex`, lines 474–491 (Definition 5.2), lines 572–574 (Theorem 5.6,
  citing Winskel [Win82]), lines 576–581 (Theorem 5.7), and line 583, in `arXiv:2510.06585v4`
  (submitted 2026-02-27).
- **Note**: Over finite event sets $E$, the five conditions of Definition 5.2
  (`IsStable`) imply that $(X, \subseteq)$ is a finitary, coherent, prime algebraic domain. Over a
  countably infinite event set $E = \mathbb{N}$, however, Definition 5.2 imposes only binary/ternary
  bounds and single-event connectedness without Winskel's algebraicity (finitary support) or
  completeness for infinite pairwise-compatible families [Win82, Definition 1.2.1; GlaPlo09,
  Definition 5.3]:
  1. The ascending finite-prefix family $\{\{k \in \mathbb{N} \mid k < n\} \mid n \in \mathbb{N}\}$
     satisfies all five conditions of Definition 5.2 (`IsStable`), yet the pairwise-consistent
     family of all configurations has no upper bound in the structure (failing `IsCoherentPoset`).
  2. The co-initial tail family $\{\emptyset\} \cup \{\{m \in \mathbb{N} \mid k \le m\} \mid
     k \in \mathbb{N}\}$ satisfies all five conditions of Definition 5.2 as well as coherence and
     prime algebraicity, yet $\mathbb{N}$ is compact with an infinite principal downset (failing
     `IsFinitaryPoset`).
  3. Following Theorem 5.7 (lines 576–581), line 583 states the Winskel equivalence
     $\mathsf{C}(\mathsf{E}(\mathbb{C})) \sim \mathbb{C}$: while the poset isomorphism
     $(\mathit{Conf}(\mathsf{E}(\mathbb{C})), \subseteq) \cong (\mathbb{C}, \subseteq)$ holds for
     all domain-stable $\mathbb{C}$, the ambient event-bijection equivalence of Section 2 (line 134)
     requires every event of $E$ to occur in some configuration ($\bigcup \mathbb{C} = E$): on
     $E = \{*\}$ with $\mathbb{C} = \{\emptyset\}$, $\mathsf{E}(\mathbb{C})$ has empty event set
     while $E$ has cardinality $1$.
- **Lean counterexamples**: `Papers.arxiv_2510_06585.natFinChainsConf`,
  `isStable_natFinChainsConf`, `not_isCoherentPoset_natFinChainsConf`, `natTailsConf`,
  `isStable_natTailsConf`, `isCoherentPoset_natTailsConf`, `isPrimeAlgebraicPoset_natTailsConf`, and
  `not_isFinitaryPoset_natTailsConf` in `Papers/arxiv_2510_06585/StableOrbits.lean`;
  `emptyUnitConf` and `not_configEquiv_configOfES_esOfConf_emptyUnitConf` in
  `Papers/arxiv_2510_06585/PrimePreservation.lean`.
- **Amended statements**: `ConfigurationStructure.IsDomainStable` adjoins finitary event support
  (`IsFinitaryConfig`) and arbitrary pairwise-compatible union closure (`IsPairwiseUnionClosed`) to
  `IsStable`. Over finite event sets `IsDomainStable` is equivalent to `IsStable`
  (`ConfigurationStructure.isDomainStable_iff_isStable`); for arbitrary event sets,
  `IsDomainStable.isPrimeAlgebraicDomain` establishes Winskel's domain theorem,
  `esOfConfConfigsOrderIso` and `configEquiv_configOfES_esOfConf_activeRestriction` establish
  unconditional Winskel equivalence on configurations and on active events (`configEquiv_configOfES_esOfConf`
  on full ambient $E$ when `⋃₀ C.configs = Set.univ`), and symmetric residuation along finite
  configurations preserves both literal `IsStable` (`ConfigurationStructure.IsStable.symmResiduation`)
  and `IsDomainStable` (`ConfigurationStructure.IsDomainStable.symmResiduation`).

---

### 4. Coherence, Bounded Binary Joins, and Finite-Downset Hypotheses in Proposition 7.1

- **Source location**: `main.tex`, lines 623–636 (Proposition 7.1), citing Baldan, Corradini, and
  Gadducci [Bal_etal17, Lemma 13], in `arXiv:2510.06585v4` (submitted 2026-02-27).
- **Note**: Proposition 7.1 is stated for an arbitrary prime algebraic partial
  order $\mathbb{P}$ and an arbitrary element $x \in \mathbb{P}$ (whereas [Bal_etal17, Lemma 13]
  works in a coherent prime algebraic domain where upper-bounded pairs are consistent and restricts
  to compact elements):
  1. *Forward direction (bounded binary joins)*: in the 5-element poset
     $\{\bot < y_1, y_2 < p, q\}$ (`BowTieBot`), $y_1$ and $y_2$ have two minimal upper bounds $p$
     and $q$ (hence no least upper bound, so $\{y_1, y_2\}$ is not consistent under Definition 5.4),
     `BowTieBot` satisfies all three clauses of `IsPrimeAlgebraicDomain` under Definitions 5.4–5.5,
     every non-bottom element is a complete prime, yet $\mathit{pred}(p) = \{y_1, y_2\}$ has two
     distinct elements rather than one (the proof on line 633 assumes $y, y' \le p$ implies
     $\bigsqcup \{y, y'\}$ exists).
  2. *Forward direction (coherence at $\emptyset$)*: in the 2-element discrete poset $\{a, b\}$
     (`DiscreteTwo`), bounded pairs are singletons (hence consistent) and `DiscreteTwo` is finitary
     and prime algebraic, yet `DiscreteTwo` lacks $\bot = \bigsqcup \emptyset$ and every element $x$
     is a complete prime with $\mathit{pred}(x) = \emptyset$.
  3. *Converse direction (finite downset / compactness)*: in the countable configuration domain
     `ADomain` of downward-closed subsets of $\mathrm{Option}\,\mathbb{N}$ under
     $\mathrm{some}\,m \le \mathrm{some}\,n$ ($m \le n$) — which is finitary, coherent, prime
     algebraic, and has bounded binary joins — the non-compact top element $\mathrm{univ}$ has
     unique immediate predecessor $\{\mathrm{some}\,n \mid n \in \mathbb{N}\}$, yet
     $\mathrm{univ} = \{\mathrm{none}\} \cup \{\mathrm{some}\,n \mid n \in \mathbb{N}\}$ is not a
     complete prime.
- **Lean counterexamples**: `Papers.arxiv_2510_06585.BowTieBot`,
  `isPrimeAlgebraicDomain_bowTieBot`, `isCompletePrime_bowTieBot_p`, `immPreds_bowTieBot_p`,
  `not_exists_immPreds_bowTieBot_p_singleton`, `DiscreteTwo`, `immPreds_discreteTwo_a`, `ADomain`,
  `isPrimeAlgebraicDomain_aDomain`, `immPreds_aDomain_topElem`, and
  `not_isCompletePrime_aDomain_topElem` in `Papers/arxiv_2510_06585/EventStructures.lean`.
- **Amended statements**:
  1. For general partial orders: `isCompletePrime_iff_exists_immPreds_singleton`,
     `isCompletePrime_iff_of_isCompactElement` (compact elements of prime algebraic domains with
     bounded binary joins), and `isCompletePrime_iff_of_finite` (all elements of finite coherent
     prime algebraic posets with bounded binary joins) in `EventStructures.lean`.
  2. For domain-stable configuration structures `C`: connectedness forces any element of `C.configs`
     with a singleton immediate-predecessor set to be finite, so
     `isCompletePrime_configs_iff_exists_immPreds_singleton` holds for *all* `x : C.configs` without
     restricting `x` to compact elements (`PrimePreservation.lean`).

---

### 5. Finitary Event Support in Proposition 7.3

- **Source location**: `main.tex`, lines 644–650 (Proposition 7.3), in `arXiv:2510.06585v4`
  (submitted 2026-02-27).
- **Note**: Even when a configuration structure $\mathbb{C}$ over a countable event
  set satisfies all five axioms of Definition 5.2 (`IsStable`) *and* $(\mathbb{C}, \subseteq)$ is a
  finitary, coherent, prime algebraic domain (`IsPrimeAlgebraicDomain`), the order-theoretic least
  upper bound $\bigsqcup^{\mathbb{C}} \lfloor x \rfloor_{\mathbb{C}}$ need not coincide with the
  set-theoretic union $\bigcup \lfloor x \rfloor_{\mathbb{C}}$ (used on line 648) unless
  configurations have finitary event support (`IsFinitaryConfig`). Explicitly, for a non-principal
  ultrafilter $\mathcal{U}$ on $\mathbb{N}$, embedding $S \subseteq \mathbb{N}$ into
  $\mathcal{P}(\mathrm{Option}\,\mathbb{N})$ by adjoining $\mathrm{none}$ precisely when
  $S \in \mathcal{U}$ produces a configuration structure on countable $\mathrm{Option}\,\mathbb{N}$
  that satisfies `IsStable` and is order-isomorphic to $\mathcal{P}(\mathbb{N})$ (hence a finitary,
  coherent, prime algebraic domain), yet its complete primes are solely $\{\mathrm{some}\,n\}$
  ($n \in \mathbb{N}$), so $\mathrm{none} \in \mathrm{univ} \in \mathbb{C}$ is not introduced by any
  complete prime.
- **Lean counterexample**: `Papers.arxiv_2510_06585.ultrafilterConf`,
  `isStable_ultrafilterConf`, `setNatOrderIsoUltrafilterConf`,
  `isPrimeAlgebraicDomain_ultrafilterConf`, and
  `not_exists_completePrime_none_mem_ultrafilterConf` in
  `Papers/arxiv_2510_06585/PrimePreservation.lean`.
- **Amended statements**: `mem_iff_exists_primeDeriv` under `C.IsDomainStable` (and
  `ConfigurationStructure.IsStable.mem_iff_exists_primeDeriv` over `[Finite E]`) in
  `Papers/arxiv_2510_06585/PrimePreservation.lean`.

---

### 6. Image of $\{a\}$ Under $\sigma_{\{a, c\}}$ in Example 7.10 Following Theorem 7.9

- **Source location**: `main.tex`, lines 732–738 (Example 7.10), and `figures/conflict-to-cause.tex`,
  line 48, in `arXiv:2510.06585v4` (submitted 2026-02-27).
- **Example discrepancy**: For $\mathbb{C} = \{\emptyset, \{a\}, \{b\}, \{a, b\}, \{a, c\},
  \{b, d\}\}$ and $x = \{a, c\}$, line 737 writes $\sigma_x(\{a\}) = \{c\} \subseteq
  \sigma_{\{a, c\}}(\{b, d\}) = \{a, b, c, d\}$ (with a dashed arrow from $\{a\}$ to $\{c\}$ in
  `figures/conflict-to-cause.tex`). In $\mathbb{C}$, however, $\delta_{\mathbb{C}}(\{a\}) = a$ and
  $\delta_{\mathbb{C}}(\{a, c\}) = c$, while in $\{a, c\} \odot \mathbb{C} = \{\emptyset, \{c\},
  \{b, c\}, \{a, c\}, \{a, b, c\}, \{a, b, c, d\}\}$ one has
  $\delta_{\{a, c\} \odot \mathbb{C}}(\{c\}) = c$ and
  $\delta_{\{a, c\} \odot \mathbb{C}}(\{a, c\}) = a$. By Definition 7.6,
  $\sigma_{\{a, c\}}(\{a\}) = \{a, c\}$ and $\sigma_{\{a, c\}}(\{a, c\}) = \{c\}$ (whereas $\{c\} =
  \{a\} \triangle \{a, c\}$ is the symmetric-difference image rather than the derivative-matching
  residuation map). The illustrated inclusion from Equation (5) of Theorem 7.9 holds
  with the corrected value: $\sigma_{\{a, c\}}(\{a\}) = \{a, c\} \subseteq \{a, b, c, d\} =
  \sigma_{\{a, c\}}(\{b, d\})$.
- **Lean verification and counterexample**: `Papers.arxiv_2510_06585.conflictToCauseConf`,
  `resMapEquiv_conflictToCause_a`, `resMapEquiv_conflictToCause_ac`,
  `resMapEquiv_conflictToCause_a_ne_singleton_c`, `resMapEquiv_conflictToCause_bd`, and
  `conflictToCause_effect_a_bd` in `Papers/arxiv_2510_06585/PrimePreservation.lean`.

---

### 7. Boundary Conflict Symmetry in Definition 8.1

- **Source location**: `main.tex`, lines 770–785 (Definition 8.1), lines 799–802 (Theorem 8.3),
  line 845 (Corollary 8.4), lines 875–878 (Theorem 9.2), and lines 913–915 (Corollary 9.3), in
  `arXiv:2510.06585v4` (submitted 2026-02-27).
- **Note**: In Definition 8.1, the switched conflict relation $a \mathrel{\#'} b$ is written with
  two clauses (along with a minor lowercase typo $x$ for $X$ on line 780):
  1. $a \mathrel{\#} b$ and $\{a, b\} \cap X = \emptyset$, or
  2. $a < b$, $a \in X$, and $b \notin X$.

  Because clause (2) is not symmetrized by $b < a$, $b \in X$, and $a \notin X$, the relation $\#'$
  fails to be symmetric whenever an event inside $X$ causally precedes an event outside $X$ (as in
  Example 8.2 / `figures/event-structure1.tex` for $\{b, c\} < \{b, c, d\}$, and on the two-event
  chain $\mathbb{C} = \{\emptyset, \{0\}, \{0, 1\}\}$ switched at $X = \{\{0\}\}$, where
  $\{0\} \mathrel{\#'} \{0, 1\}$ holds while $\{0, 1\} \mathrel{\#'} \{0\}$ does not). Consequently,
  under the unsymmetrized definition, $X \odot \mathsf{E}(\mathbb{C})$ is neither a prime event
  structure nor isomorphic to $\mathsf{E}(x \odot \mathbb{C})$, and the corresponding polarized
  switch fails Theorem 9.2 and its corollary as well.
- **Lean counterexamples**: `Papers.arxiv_2510_06585.literalSwitch` and
  `not_isPrimeEventStructure_literalSwitch_bool` in `Papers/arxiv_2510_06585/EventStructures.lean`;
  `boolChainConf`, `not_isPrimeEventStructure_literalSwitch_esOfConf_bool`,
  `not_eventStructureIsomorphic_literalSwitch_bool`, `literalPolarizedSwitch`,
  `not_isPolarizedEventStructure_literalPolarizedSwitch_bool`, and
  `not_polarizedIsomorphic_literalPolarizedSwitch_bool` in
  `Papers/arxiv_2510_06585/SwitchAdequacy.lean`.
- **Amended definition and theorems**: `switch` in `EventStructures.lean` symmetrizes the boundary
  conflict clause (`(S.Causes a b ∧ a ∈ X ∧ b ∉ X) ∨ (S.Causes b a ∧ b ∈ X ∧ a ∉ X)`), under which
  `isPrimeEventStructure_switch`, `isEventStructureIso_resMapEquiv`,
  `esOfConf_symmResiduation_isomorphic`, `ConfigurationStructure.IsStable.isPrimeEventStructure_switch_esOfConf`,
  `isPolarizedIso_resMapEquiv`, `polarizedIsomorphic_polarizedSwitch`, and
  `ConfigurationStructure.IsStable.isPolarizedEventStructure_polarizedSwitch_esOfConf` all hold.

## Source & Attribution

- **Title**: *Reversible Computations are Computations*
- **Author(s)**: Clément Aubert, Jean Krivine
- **Copyright**: Copyright © 2025–2026 C. Aubert, J. Krivine (`\def\copynames{C. Aubert, J. Krivine}` in `main.tex`, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06585 (`arXiv:2510.06585v4`, ENTICS final publication version submitted 2026-02-27, updated 2026-03-03); DOI: https://doi.org/10.46298/entics.16677; *Electronic Notes in Theoretical Informatics and Computer Science*, Volume 5 — Proceedings of MFPS XLI (December 20, 2025), `entics:16677`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. Mathematical definitions, theorems, proofs, examples, and diagrams have been translated and formalized in Lean 4, with statement refinements documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, properties, propositions, theorems, corollaries, concrete examples,
and TikZ diagram constructions in Sections 2–9 of `arXiv:2510.06585v4` (Sections 1 and 10 are
introductory and discussion prose) are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), using **zero external megatheorems** and **zero open-conjecture
or conditional hypotheses**. All declarations reside in `namespace Papers.arxiv_2510_06585` and
are re-exported by [Papers/arxiv_2510_06585.lean](Papers/arxiv_2510_06585/).

Where countable-infinity edge cases or boundary clauses in the compiled paper require standard
domain-theoretic hypotheses from Winskel's framework (finitary event support and arbitrary
pairwise-compatible union closure on infinite event sets, empty-set pairwise consistency, finite
principal downsets and bounded binary joins in the unique-predecessor characterization, active-event
support for ambient event bijections, and symmetrization of the boundary conflict clause in the
event-structure switch), both the compiling counterexamples on countable or finite carriers and the
sharp general theorems (together with `[Finite E]` specializations under literal `IsStable`) are
formalized; see `## Formalization Notes` for details.

## Paper-to-Module Mapping

| Paper Section | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2 | Configuration structures, inclusion bounds, compatibility, equivalence, classical residuation $x \cdot \mathbb{C}$ & monoid action, reachable-residual LTS, 3-event examples (`three-ex.tex`, `after-b.tex`) | [ConfigurationStructures.lean](Papers/arxiv_2510_06585/ConfigurationStructures.lean) | `ConfigurationStructure`, `IsConfigEquiv`, `ConfigEquiv`, `residuation`, `residuation_monoid_action`, `reachableResiduals`, `ResidualStep`, `exConf0`, `exConf1`, `exConf2` |
| Section 3 | $(\mathcal{P}(E), \triangle)$ abelian group (`AsBoolRing (Set E)`), symmetric residuation $x \odot \mathbb{C}$ & `AddAction` group action, conservative extension, orbit equivalence $\sim_\odot$, Figure 1 4-element orbit (`orbit4.tex`) & nontrivial fixed points (`fixed-point.tex`) | [ConfigurationStructures.lean](Papers/arxiv_2510_06585/ConfigurationStructures.lean) | `powersetSymmDiffAddCommGroup`, `finSymmDiffSubgroup`, `symmResiduation`, `symmResiduation_symmResiduation`, `mem_symmResiduation_of_mem_residuation`, `orbit`, `OrbitEquiv`, `exConf3`, `exFixedPointConf` |
| Section 4 | Pointed configuration structures $\mathbb{C}[x^\dagger]$, pointed symmetric residuation, free action, negative/positive events & backward/forward configurations, Figure 2 pointed fixed-point resolution (`ex-polarized.tex`) | [ConfigurationStructures.lean](Papers/arxiv_2510_06585/ConfigurationStructures.lean) | `PointedConfigurationStructure`, `pointedSymmResiduation`, `pointedSymmResiduation_eq_iff`, `isInitial_pointedSymmResiduation_iff`, `exPointedFixed` |
| Section 5 | Prime event structures, stability (`IsStable`) & domain-stability (`IsDomainStable`), prime algebraic domains, Winskel's functors $\mathsf{C}$ and $\mathsf{E}$ and equivalence, Stable Orbits (Theorem 5.8), Figure 3 (`es-cs.tex`) | [EventStructures.lean](Papers/arxiv_2510_06585/EventStructures.lean), [StableOrbits.lean](Papers/arxiv_2510_06585/StableOrbits.lean) | `EventStructure`, `IsPrimeAlgebraicDomain`, `ConfigurationStructure.IsStable`, `ConfigurationStructure.IsDomainStable`, `configOfES`, `finConfigOfES`, `esOfConf`, `esOfConf_configOfES_isomorphic`, `esOfConfConfigsOrderIso`, `ConfigurationStructure.IsStable.symmResiduation`, `ConfigurationStructure.IsDomainStable.symmResiduation` |
| Section 6 (Definition 6.1) | Polarized event structures $\mathbb{E}[\pi]$, negative-event configuration condition, polarized Winskel construction $\mathsf{E}(\mathbb{C}[x^\dagger])$ (Proposition 6.2) | [EventStructures.lean](Papers/arxiv_2510_06585/EventStructures.lean), [StableOrbits.lean](Papers/arxiv_2510_06585/StableOrbits.lean) | `PolarizedStructure`, `polarizedESOfPointed`, `isPolarizedEventStructure_polarizedESOfPointed` |
| Section 7 | Unique immediate predecessor characterization (Proposition 7.1), prime derivatives $\delta_{\mathbb{C}}$, event introduction (Proposition 7.3) & unicity (Proposition 7.4), residuation bijection $\sigma_x$, algebraic effects on causal structure (Theorem 7.9), 4-event examples (`ex-residuation.tex`, `conflict-to-cause.tex`) | [EventStructures.lean](Papers/arxiv_2510_06585/EventStructures.lean), [PrimePreservation.lean](Papers/arxiv_2510_06585/PrimePreservation.lean) | `immPreds`, `isCompletePrime_iff_exists_immPreds_singleton`, `isCompletePrime_configs_iff_exists_immPreds_singleton`, `primeDeriv`, `mem_iff_exists_primeDeriv`, `existsUnique_primeDeriv_eq`, `configEquiv_configOfES_esOfConf_activeRestriction`, `configEquiv_configOfES_esOfConf`, `resMapEquiv`, `effects_of_symmResiduation`, `recConf`, `conflictToCauseConf` |
| Section 8 | Switch operation $X \odot \mathbb{E}$ on prime event structures, involutivity & configuration transport, switch adequacy $\mathsf{E}(x \odot \mathbb{C}) \cong \lfloor x \rfloor_{\mathbb{C}} \odot \mathsf{E}(\mathbb{C})$ (Theorem 8.3) & Corollary 8.4, Figure 4 (`sum-example_bis.tex`) | [EventStructures.lean](Papers/arxiv_2510_06585/EventStructures.lean), [SwitchAdequacy.lean](Papers/arxiv_2510_06585/SwitchAdequacy.lean) | `switch`, `isPrimeEventStructure_switch`, `mem_configs_switch_iff`, `switch_switch`, `figES1`, `isEventStructureIso_resMapEquiv`, `esOfConf_symmResiduation_isomorphic`, `ConfigurationStructure.IsStable.isPrimeEventStructure_switch_esOfConf`, `isEventStructureIso_figSumExample` |
| Section 9 | Polarized switch $X \odot \mathbb{E}[\pi]$, polarized switch adequacy $\lfloor x \rfloor_{\mathbb{C}} \odot \mathsf{E}(\mathbb{C}[y^\dagger]) \cong \mathsf{E}(x \odot \mathbb{C}[y^\dagger])$ (Theorem 9.2) & Corollary 9.3, countably infinite reversible concurrent showcase | [EventStructures.lean](Papers/arxiv_2510_06585/EventStructures.lean), [SwitchAdequacy.lean](Papers/arxiv_2510_06585/SwitchAdequacy.lean) | `polarizedSwitch`, `isPolarizedEventStructure_polarizedSwitch`, `isPolarizedIso_resMapEquiv`, `polarizedIsomorphic_polarizedSwitch`, `ConfigurationStructure.IsStable.isPolarizedEventStructure_polarizedSwitch_esOfConf`, `infPipeline_joint_adequacy` |

## Verification

From the repository root, build and verify the umbrella target and its dependencies with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_06585
lake exe axioms --module Papers.arxiv_2510_06585
```
