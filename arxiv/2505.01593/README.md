# Bilateral base-extension semantics (`arXiv:2505.01593v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (under standard Lean axioms) of *Bilateral base-extension semantics* by
Victor Barroso-Nascimento and Maria Osório (`arXiv:2505.01593v1`, May 2025).

## Formalization Notes

All items below refer to the compiled LaTeX source
`sn-article.tex` (`arXiv:2505.01593v1`).

### 1. Bilateral Kripke semantic clauses for `→ (+)` and `↤ (-)`, and semantic entailment notation (§1.2.2)

- **Source location**: `sn-article.tex`, §1.2.2, Definition 8, items 11 and 14 (`sn-article.tex:1050`
  and `1062`) and Definition 9 (`sn-article.tex:1096–1103`) in `arXiv:2505.01593v1`.
- **Note**:
  1. Items 11 and 14 of Definition 8 quantify over all accessible states $w' \geq w$, yet the
     bodies evaluate the subformulas at $w$ rather than $w'$ ($\mathcal{M}, w \vDash^+ \phi \to \psi$
     iff for all $w' \geq w$, either $\mathcal{M}, w \nvDash^+ \phi$ or $\mathcal{M}, w \vDash^+ \psi$,
     and symmetrically for $\mathcal{M}, w \vDash^- \phi \mapsfrom \psi$). Because preorders are
     nonempty at $w$ itself when reflexive, the universal quantifier over $w' \geq w$ drops out:
     `→ (+)` collapses to classical/material implication at $w$, and `↤ (-)` collapses
     symmetrically. Consequently, the $\mapsfrom$-free non-intuitionistic formula $(p \to q) \lor p$
     becomes positively valid in every bilateral Kripke model (and the $\to$-free formula
     $(p \mapsfrom q) \land q$ becomes negatively valid), contradicting `sn-article.tex:1092`'s
     characterization of $\vDash^+$ on $\mapsfrom$-free formulas as intuitionistic derivability and
     $\vDash^-$ on $\to$-free formulas as dual intuitionistic derivability.
  2. In Definition 9 (`sn-article.tex:1100–1101`), the consequents on the right-hand side of
     $\Gamma; \Delta \vDash^+ \chi$ and $\Gamma; \Delta \vDash^- \chi$ print $\phi$ instead of $\chi$.
- **Lean witness and repair** (`Papers/arxiv_2505_01593/Syntax.lean`):
  - `kripkeForcesLiteral` transcribes the literal $w$-unshifted text of `sn-article.tex:1050` and
    `1062`; `kripkeForcesLiteral_imp_or_self` proves that $((p \to q) \lor p)$ is positively forced
    at every world of every preorder under `kripkeForcesLiteral`, and
    `kripkeForcesLiteral_and_coimp_self` proves that $((p \mapsfrom q) \land q)$ is negatively
    forced at every world of every preorder under `kripkeForcesLiteral`.
  - `kripkeForces` uses Wansing's intended persistent $u \geq w$ evaluation for `→ (+)` and `↤ (-)`,
    under which `not_kripkeValidOn_fin_two_imp_or_self`, `not_kripkeValid_imp_or_self`, and
    `not_nd2IntStarDerives_imp_or_self` refute $(p \to q) \lor p$ whenever $p \neq q$ (and
    dually `not_kripkeValidOn_fin_two_and_coimp_self`, `not_kripkeValid_and_coimp_self`, and
    `not_nd2IntStarDerives_and_coimp_self` refute $(p \mapsfrom q) \land q$), and
    `kripkeSoundness` proves soundness of `N2Int*`. `kripkeEntails` uses the consequent $\chi$ on
    the right-hand side.

### 2. Left-premise conclusion atom in Proposition 2(4) (`R1 - s`) (§2.3)

- **Source location**: `sn-article.tex`, §2.3, proof of Proposition 2, item 4 (`sn-article.tex:1849`)
  in `arXiv:2505.01593v1`.
- **Note**: In the natural deduction proof tree for $R1 - s$, the left premise (discharging
  $\llbracket p \rrbracket$) is printed with conclusion atom $r$ rather than $s$ (while the rule
  conclusion and right premise are both $s$). Under that literal base, $(p \land q)$ fails to have
  naive refutation support whenever $p \neq r$: extending the base with a single rule deriving $-p$
  from $-q$ makes both $\emptyset; p \Vdash^- p$ and $\emptyset; q \Vdash^- p$ hold while every
  negative derivation in the extended base retains a nonempty set of open refutation assumptions.
- **Lean witness and repair** (`Papers/arxiv_2505_01593/NaiveSemantics.lean`):
  - `andLiteralRule1` and `andLiteralCounterBase` encode the literal `sn-article.tex:1849` rule
    with left premise $r$, and `not_naiveBaseSupports_andLiteralCounterBase` proves that
    `¬ naiveBaseSupports (andLiteralCounterBase p q r) .neg ((Formula.atom p).and (.atom q))`
    whenever `p ≠ r`.
  - Replacing the left premise conclusion atom by $s$ (`andCounterRule1`, `andCounterBase`) gives
    the Proposition 2(4) counterexample `exists_base_naive_and_elim_pos_counterexample`.

### 3. Finiteness / fresh-atom condition in Completeness (§2.5)

- **Source location**: `sn-article.tex`, §2.5, Theorem 4 (`sn-article.tex:2669`) in
  `arXiv:2505.01593v1`.
- **Note**: Theorem 4 states $\Gamma; \Delta \Vdash^* \phi \implies
  \Gamma; \Delta \vdash^*_{\mathsf{N2Int}^*} \phi$ for arbitrary sets of formulas $\Gamma, \Delta$
  without requiring $\Gamma$ and $\Delta$ to be finite (or requiring infinitely many atoms outside
  $(\Gamma \cup \Delta \cup \{\phi\})^{Sub}$). When $\At = \mathbb{N}$ (countably infinite, matching
  `sn-article.tex:270`) and $\Gamma = \Delta = \{\mathrm{atom}(n) \mid n \in \mathbb{N}\}$, $\chi = \bot$:
  1. Every base extension supporting $\Gamma$ positively and $\Delta$ negatively supports both
     $\vdash^+ p$ and $\vdash^- p$ for every $p \in \At$, so $\Gamma; \Delta \Vdash^+ \bot$ holds by
     clause $(\bot +)$.
  2. By compactness of $\mathsf{N2Int}^*$ and soundness with respect to a single-world Kripke model
     where every atom is both forced and refuted, $\Gamma; \Delta \vdash^+_{\mathsf{N2Int}^*} \bot$
     does not hold.
  3. Moreover, no injective atomic mapping $\alpha: (\Gamma \cup \Delta \cup \{\bot\})^{Sub} \to
     \At$ fixing all atoms can exist when every atom already lies in $\Gamma$.
- **Lean witness and repair** (`Papers/arxiv_2505_01593/Completeness.lean`):
  - `completeness_infinite_counterexample` proves over `At := ℕ` that
    `besEntails .pos (Set.range Formula.atom) (Set.range Formula.atom) .bot` holds whereas
    `ND2IntStarDerives .pos (Set.range Formula.atom) (Set.range Formula.atom) .bot` fails, and
    `no_atomicMapping_all_atoms` proves no atomic mapping exists on the subformula closure.
  - Adding the standard finiteness assumption on contexts over an infinite atom supply yields
    `besCompleteness` and `nd2IntDerives_besCompleteness` (and more generally
    `besCompleteness_of_countable` whenever `(Γ ∪ Δ ∪ {χ}).Countable` and infinitely many atoms
    lie outside `Formula.atomsClosure (Γ ∪ Δ ∪ {χ})`).

## Source & Attribution

- **Title**: *Bilateral base-extension semantics*
- **Author(s)**: Victor Barroso-Nascimento, Maria Osório
- **Copyright**: Copyright © 2025 Victor Barroso-Nascimento, Maria Osório (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.01593 (`arXiv:2505.01593v1`, 2025-05-02); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers §1.2 and §2 (§1.2.1–§2.6: every formalizable proposition, lemma,
theorem, corollary, bilateral definition, and worked counterexample in
`sn-article.tex`, `arXiv:2505.01593v1`) under
`namespace Papers.arxiv_2505_01593`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) and zero `sorry`s. Section §1.1 (Definitions 1–4, introductory
background review of Sandqvist's unilateral intuitionistic base-extension semantics) is expository
background not formalized separately. All three source discrepancies and repairs (§1.2.2, §2.3,
and §2.5) are documented with compiling Lean counterexamples in `## Formalization Notes`:

- **§1.2 Syntax and Kripke semantics for `2Int`**: inductive bilateral propositional formulas over
  an arbitrary atom type `At`, natural deduction systems `N2Int` and `N2Int*` together with their
  deductive equivalence (`nd2IntDerives_iff_nd2IntStarDerives`), and persistent bilateral Kripke
  semantics with soundness (`kripkeSoundness`), plus `Fin 2` counterexamples documenting the
  literal vs persistent Kripke clauses (§1.2.2, `## Formalization Notes` §1).
- **§2.1–2.2 Bilateral bases and semantics**: bilateral atomic rules and bases, atomic proof and
  refutation deduction trees with discharged assumptions, atomic cut and axiom elimination, base
  support `baseSupports`, material/logical entailment, atomic support-derivability equivalence,
  monotonicity, generalized disjunction/conjunction elimination, and bilateral ex falso.
- **§2.3 Naive semantic clauses**: naive clauses `(N ⊥ +)`, `(N ⊤ -)`, `(N ∨ +)`, `(N ∧ -)` and all
  four counterexamples of Proposition 2 (`not_naiveBesEntails_bot_neg`,
  `not_naiveBesEntails_top_pos`, `exists_base_naive_or_elim_neg_counterexample`,
  `exists_base_naive_and_elim_pos_counterexample`), together with the literal-premise witness for
  Proposition 2(4) (`not_naiveBaseSupports_andLiteralCounterBase`, `## Formalization Notes` §2).
- **§2.4 Soundness**: soundness of `N2Int*` (`besSoundness`) and `N2Int`
  (`nd2IntDerives_besSoundness`).
- **§2.5 Completeness**: injective atomic mappings, Sandqvist-style bilateral simulation bases, the
  simulation lemma (`simulationBase_supports_iff`), and completeness for finite contexts over any
  infinite atom type (`besCompleteness`, `nd2IntDerives_besCompleteness`) as well as countable
  sets leaving infinitely many fresh atoms (`besCompleteness_of_countable`). As documented in
  `## Formalization Notes` §3, completeness without a finiteness or fresh-atom condition on `Γ; Δ` fails for
  infinite contexts (`completeness_infinite_counterexample`).
- **§2.6 Semantic harmony**: involutive duality of rules, deduction trees, bases, and formulas,
  fundamental atomic duality (`AtomicDerives.dual_iff`), weak bilateral semantic harmony
  (`baseSupports_dual_iff`), strong bilateral semantic harmony (`baseEntails_dual_iff`), global
  harmony (`besEntails_dual_iff`, `besValid_dual_iff`), and syntactic horizontal duality in
  `N2Int*` and `N2Int`.

## Section-to-Module Map

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1.2, §2.6 (formula duality) | `Papers/arxiv_2505_01593/Syntax.lean` | `Sign`, `Formula`, `Formula.dual`, `Formula.dualSet`, `ND2IntDerives`, `ND2IntStarDerives`, `nd2IntDerives_iff_nd2IntStarDerives`, `kripkeForces`, `kripkeSoundness` |
| §2.1, §2.6 (atomic duality) | `Papers/arxiv_2505_01593/Base.lean` | `AtomicPremise`, `AtomicRule`, `Base`, `Base.dual`, `Base.dual_subset_iff`, `AtomicTree`, `AtomicDerives`, `AtomicDerives.dual_iff`, `exampleBase` |
| §2.1–2.2, §2.4 | `Papers/arxiv_2505_01593/Semantics.lean` | `baseSupports`, `baseEntails`, `besEntails`, `besValid`, `baseEntails_atom_iff_atomicDerives`, `baseSupports_mono`, `or_elim_baseSupports`, `and_elim_neg_baseSupports`, `bot_pos_exfalso`, `top_neg_exfalso`, `besSoundness` |
| §2.3 | `Papers/arxiv_2505_01593/NaiveSemantics.lean` | `naiveBaseSupports`, `naiveBaseEntails`, `naiveBesEntails`, `not_naiveBesEntails_bot_neg`, `not_naiveBesEntails_top_pos`, `exists_base_naive_or_elim_neg_counterexample`, `exists_base_naive_and_elim_pos_counterexample` |
| §2.5 | `Papers/arxiv_2505_01593/Completeness.lean` | `IsAtomicMapping`, `exists_atomicMapping`, `simulationBase`, `simulationBase_supports_iff`, `besCompleteness`, `nd2IntDerives_besCompleteness`, `completeness_infinite_counterexample` |
| §2.6 | `Papers/arxiv_2505_01593/Harmony.lean` | `baseSupports_atom_dual_iff`, `baseSupports_dual_iff`, `baseEntails_dual_iff`, `besEntails_dual_iff`, `besValid_dual_iff`, `nd2IntStarDerives_dual_iff`, `nd2IntDerives_dual_iff` |
