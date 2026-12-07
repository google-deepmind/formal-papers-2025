# Continuous Algebra: Algebraic Semantics for Continuous Propositional Logic

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Purbita Jana and Prateek (Prateek
Kwatra), *"Continuous Algebra: Algebraic Semantics for Continuous Propositional Logic"*,
`arXiv:2501.13114` (`2025-12-22` revision).

Every definition, example, non-example, proposition, lemma, and theorem across Sections 2–6 of the
source paper is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external megatheorem assumptions.
All paper-specific declarations reside in `namespace Papers.arxiv_2501_13114` and are re-exported
through `Papers/arxiv_2501_13114.lean`.

## Formalization Notes

The notes below record two localized statement discrepancies identified in Purbita Jana and Prateek
(Prateek Kwatra), *"Continuous Algebra: Algebraic Semantics for Continuous Propositional Logic"*,
`arXiv:2501.13114` (`2025-12-22` revision, `Continuous_algebra_1.tex`), along with their compiling
Lean 4 counterexamples and amended statements in `namespace Papers.arxiv_2501_13114`. Neither
discrepancy affects the validity of the paper's main structural or completeness theorems once
repaired as below.

---

### 1. Section 4, Example 4.2(2) — Non-Existence of an $\ell$-Group Structure on $\mathbb{Z}/2\mathbb{Z}$

- **Source location**: `Continuous_algebra_1.tex`, Section 4, Example 4.2(2), line 686
  (`arXiv:2501.13114`, `2025-12-22` revision).
- **Note**: Example 4.2 lists examples of $\ell u$-groups that are not
  $2$-divisible $\ell u$-groups, giving $(\mathbb{Z}/2\mathbb{Z}, +, -, 0, \max, \min, 1)$ as item
  2. While $(\mathbb{Z}/2\mathbb{Z}, +)$ is not $2$-divisible (since $x + x = 0 \neq 1$ for every
  $x \in \mathbb{Z}/2\mathbb{Z}$), Definition 4.1 requires an $\ell u$-group to be a lattice-ordered
  abelian group satisfying $(x \vee y) + z = (x + z) \vee (y + z)$. Every lattice-ordered group is
  torsion-free: if $1 \in \mathbb{Z}/2\mathbb{Z}$ satisfied $(x \vee y) + z = (x + z) \vee (y + z)$,
  the induced partial order would be translation-invariant; comparing $1$ and $0$ via
  $1 = (1 \vee 0) + (1 \wedge 0)$ and $1 + 1 = 0$ forces $1 = 0$, a contradiction.
- **Lean counterexamples** (`Papers/arxiv_2501_13114/DivisibleLGroup.lean`):
  - `Papers.arxiv_2501_13114.not_exists_lGroup_zmod_two`: proves there exists no `Lattice (ZMod 2)`
    satisfying `∀ x y z : ZMod 2, (x ⊔ y) + z = (x + z) ⊔ (y + z)`.
  - `Papers.arxiv_2501_13114.not_isOrderedAddMonoid_zmod_two`: proves there exists no
    `PartialOrder (ZMod 2)` making `ZMod 2` an `IsOrderedAddMonoid`.
- **Repaired witness** (`Papers/arxiv_2501_13114/DivisibleLGroup.lean`):
  - Replacing $\mathbb{Z}/2\mathbb{Z}$ by the additive group of integers
    $(\mathbb{Z}, +, -, 0, \max, \min, 1)$ yields a genuine $\ell u$-group with strong unit $1$ that
    is not $2$-divisible (`Papers.arxiv_2501_13114.isStrongOrderUnit_one_int'` and
    `Papers.arxiv_2501_13114.not_isTwoDivisible_int`), alongside the paper's multiplicative witness
    $(\mathbb{Q}_{>0}, \times, {}^{-1}, 1, \max, \min, 2)$
    (`Papers.arxiv_2501_13114.isStrongOrderUnit_two_additive_posRat` and
    `Papers.arxiv_2501_13114.not_isTwoDivisible_additive_posRat`).

---

### 2. Section 5, Term Translation Clause 5 — Double Unit Shift in $\kappa \tau_i \mapsto {}^*(y + \hat{\tau}_i)$

- **Source location**: `Continuous_algebra_1.tex`, Section 5, line 930 and Clause 5 on
  line 938, used in Propositions 5.2 (`\label{l5.2}`, lines 942–955) and 5.3 (`\label{l5.3}`, lines
  956–973) (`arXiv:2501.13114`, `2025-12-22` revision).
- **Note**: Line 930 defines the semantic evaluation of ${}^*$ on $\ell u^*$-terms
  in a $2$-divisible $\ell u$-group $(G, +, -, 0, \wedge, \vee, u)$ by
  $({}^*\tau)^G := f^{-1}(u + \tau^G)$, where $f : G \to G$ is the doubling automorphism
  $g \mapsto g + g$. Immediately below, Clause 5 of the term translation $\tau \mapsto \hat{\tau}$
  from $S_t$ to $T_{t+1}$ (line 938) defines $\kappa\tau_i \mapsto {}^*(y + \hat{\tau}_i)$, and
  Propositions 5.2–5.3 evaluate the extra variable $y$ at the strong unit ($[\bar{1}]$ or $u$).
  Combining both definitions shifts by $u$ twice: for $(G, u) = (\mathbb{R}, 1)$ with
  $\Gamma(\mathbb{R}, 1, *) = [0, 1]$ and $\tau = \kappa\bar{0}$, we have
  $\tau^{[0, 1]} = (0 + 1)/2 = 1/2$, whereas evaluating ${}^*(y + 0)$ at $y = 1$ under
  $({}^*\sigma)^{\mathbb{R}} = \tfrac{1}{2}(1 + \sigma^{\mathbb{R}})$ yields
  $\tfrac{1}{2}(1 + (1 + 0)) = 1 \neq 1/2$. Notably, the paper's own inductive proofs at lines 952,
  971, 1087, and 1193 treat the translated term as ${}^*\hat{\tau}_i$ rather than
  ${}^*(y + \hat{\tau}_i)$.
- **Lean counterexamples** (`Papers/arxiv_2501_13114/LUStarTerms.lean`):
  - `Papers.arxiv_2501_13114.not_prop53_literal_translation_unitInterval`: on the $2$-divisible
    $\ell u$-group $(\mathbb{R}, 1)$ with $\Gamma(\mathbb{R}, 1, *) = \mathrm{Set.Icc}\ (0 : \mathbb{R})\ 1$
    and $\tau = \kappa\bar{0}$ over $S_1$, proves $\tau^{[0, 1]}(g) = 1/2$ while the literal Clause-5
    translation `τ.toLUStarTermLiteral` evaluated at $y = 1$ equals $1 \neq 1/2$.
  - `Papers.arxiv_2501_13114.not_prop52_literal_translation_unitInterval`: proves the analogous
    inequality $[\tau^{[0, 1]}(a)] \neq (\text{literal }\hat{\tau})^{G_{[0, 1]}}([a], [\bar{1}])$ in
    the Chang group $G_{[0, 1]}$.
- **Repaired translation and semantic bridges** (`Papers/arxiv_2501_13114/LUStarTerms.lean`):
  - `Papers.arxiv_2501_13114.ContinuousTerm.toLUStarTerm` defines Clause 5 as
    $\kappa\tau_i \mapsto {}^*\hat{\tau}_i$ (keeping line 930's $({}^*\sigma)^G = f^{-1}(u + \sigma^G)$
    intact, and proving in `Papers.arxiv_2501_13114.eval_toLUStarTerm_eq_evalHalf_literal` that
    this coincides identically with evaluating the literal syntax ${}^*(y + \hat{\tau}_i)$ at $y = u$
    when ${}^*$ denotes pure halving $f^{-1}(\sigma^G)$).
  - Under `ContinuousTerm.toLUStarTerm`, Propositions 5.2 and 5.3 hold unconditionally in full
    generality (`Papers.arxiv_2501_13114.val_changGroupEmbed_eval_eq_toLUStarTerm_eval`,
    `Papers.arxiv_2501_13114.val_changGroupEmbed_eval_eq_toLUStarTermFin_eval`,
    `Papers.arxiv_2501_13114.val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval`, and
    `Papers.arxiv_2501_13114.val_gammaContinuousAlgebra_eval_eq_toLUStarTermFin_eval`).

## Source & Attribution

- **Title**: *Continuous Algebra: Algebraic Semantics for Continuous Propositional Logic*
- **Author(s)**: Purbita Jana, Prateek (Prateek Kwatra)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2501.13114 (`arXiv:2501.13114v3`, `2025-12-22` revision); arXiv math.LO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Section-to-Module Mapping

The formalization covers the entire mathematical content of the paper under standard Lean axioms:

| Paper Section | Module | Summary of Formalized Results |
|:--- |:--- |:--- |
| Section 2 (lines 62–232) | `Papers/arxiv_2501_13114/ContinuousAlgebra.lean` | Definition of `ContinuousAlgebra` (`MVAlgebra` enriched with $\kappa$ satisfying C7 and C8); universal $\ell$-group uniqueness and automatic C8 (`c7_unique`, `c8_of_c7`, `mvHom_map_kappa`); Properties 1–4, partial order, and continuous chains (`IsContinuousChain`); De Morgan dual (`DualContinuous`, `dualKappa`, Proposition 2.1); unit-interval chains $[0, 1]$ and $[1, 0]$ (Example 2.1), product $[0, 1]^2$ (Example 2.2), non-examples $\mathrm{Bool}$, $[1, 2] \cap \mathbb{Q}$, finite Łukasiewicz chains (Theorem 2.1), and Chang's infinitesimal chain (Example 2.5); dyadic continuous subalgebra (Proposition 2.2). |
| Subsection 2.1 (lines 233–398) | `Papers/arxiv_2501_13114/PropositionalLogic.lean` | Languages $\mathscr{L}$ (`CPLFormula`) and $\mathscr{L}'$ (`LukFormula`); recursive $[0, 1]$ truth assignments, models, semantic entailment $\vDash$, and tautologies; Hilbert-style axiom schemata A1–A6 and reversed modus ponens (`CPLFormula.Provable`, `CPLFormula.Derivable`); substitution of CPL formulas into Łukasiewicz proofs; all nine syntactic derivations of Proposition 2.3; Lindenbaum–Tarski continuous algebra $\mathscr{L}/\!\equiv$ (`CPLLindenbaum`, Theorem 2.2) and theoremhood characterization $\vdash \alpha \iff [\alpha] = \neg\bot$ (Proposition 2.4). |
| Section 3 & Subsection 3.1 (lines 399–648) | `Papers/arxiv_2501_13114/IdealsAndSubdirect.lean` | Continuous ideals and prime ideals (`IsContinuousIdeal`, `IsPrimeContinuousIdeal`); continuous homomorphisms, kernels, ranges, composition, and injectivity criteria (`ContinuousHom`, Propositions 3.1–3.4); congruence $\equiv_I$, quotient continuous algebras, and prime-quotient chain characterization (`instContinuousAlgebraQuotient`, `isContinuousChain_quotient_iff_isPrime`, Proposition 3.5); direct products, projections, ideal-intersection criterion for subdirect products (`isSubdirectProduct_iff_exists_ideals`, Propositions 3.6–3.8), and subdirect representation by continuous chains (`isSubdirectProduct_primeQuotients`, `exists_subdirectProduct_of_continuousChains`, Theorem 3.1). |
| Section 4 (lines 649–832) | `Papers/arxiv_2501_13114/DivisibleLGroup.lean` | $\ell u$-group axioms and $2$-divisibility (`IsTwoDivisible`); positive examples $(\mathbb{R}, 1)$, $(\mathbb{Q}, 1)$, $(\mathbb{R}_{>0}, 2)$ (Example 4.1) and non-examples $(\mathbb{Q}_{>0}, 2)$, $(\mathbb{Z}, 1)$, plus the torsion counterexample for $\mathbb{Z}/2\mathbb{Z}$ (Example 4.2); order cancellation and orthogonal decomposition (Propositions 4.1–4.2); four-way characterization of $2$-divisible $\ell u$-groups (`twoDivisible_lGroup_tfae`, Theorem 4.1); strict monotonicity of ${}^*$ (Proposition 4.3); unit-interval functor $\Gamma(G, u, *)$ (`gammaContinuousAlgebra`, Theorem 4.2); $2$-divisible Chang group $G_A$ (`ChangGroup`, `isTwoDivisible_changGroup`, `changGroupLinearOrder`). |
| Section 5 (lines 833–910) | `Papers/arxiv_2501_13114/ContinuousTerms.lean` | Continuous alphabet $S_t$, formation sequences (`IsContinuousFormationSeq`), well-formed term strings (`IsContinuousTermString`), proper-prefix freeness and unique readability (`continuousTermString_unique_readability`, Theorem 5.1); syntax tree bijection `continuousTermEquivString`, evaluation `ContinuousTerm.eval`, continuous equations `SatisfiesEquation`, distance-to-zero reduction (`satisfiesEquation_iff_dist_eq_zero`, Proposition 5.1), and chain completeness (`forall_satisfiesEquation_iff_chains`, Theorem 5.2). |
| Section 5 (lines 911–973) | `Papers/arxiv_2501_13114/LUStarTerms.lean` | $\ell u^*$-alphabet $T_t$, formation sequences, and unique readability (`luStarTermString_unique_readability`, Theorem 5.3); evaluation `LUStarTerm.eval` in $2$-divisible $\ell u$-groups; literal vs. repaired translation $\tau \mapsto \hat{\tau}$ (`ContinuousTerm.toLUStarTermLiteral` vs. `ContinuousTerm.toLUStarTerm`) with unit-interval counterexamples and proved semantic bridges for Chang groups and $\Gamma(G, u, *)$ (`val_changGroupEmbed_eval_eq_toLUStarTerm_eval`, `val_gammaContinuousAlgebra_eval_eq_toLUStarTerm_eval`, Propositions 5.2–5.3). |
| Section 6 (lines 974–1228) | `Papers/arxiv_2501_13114/Completeness.lean` | Dyadically scaled linear-cone elimination over `ChangGroup C` (`exists_scaled_linear_cone_changGroup`), Chang's completeness theorem for continuous algebras (`satisfiesEquation_tfae`, `forall_satisfiesEquation_iff_unitInterval`, `forall_satisfiesStringEquation_iff_unitInterval`, Theorem 6.1), formula-to-term translation (`CPLFormula.toContinuousTerm`, `CPLLindenbaum.eval_toContinuousTerm_mk_var`), algebraic weak completeness of CPL (`CPLFormula.provable_empty_of_isTautology`, `CPLFormula.provable_empty_iff_isTautology`, Theorem 6.2), and concrete non-vacuity and sharpness witnesses. |
