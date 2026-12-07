# Conditionals Based on Selection Functions, Modal Operators and Probabilities (`arXiv:2511.22377v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Tommaso Flaminio, Lluis Godo, and Giuliano Rosella, *Conditionals Based on Selection Functions,
Modal Operators and Probabilities*, `arXiv:2511.22377v1` (EPTCS 437, 2025, pp. 128–139).

## Source & Attribution

- **Title**: *Conditionals Based on Selection Functions, Modal Operators and Probabilities*
- **Author(s)**: Tommaso Flaminio, Lluis Godo, Giuliano Rosella (listed as `Gluliano Rosella` in the arXiv metadata record)
- **Copyright**: Copyright © 2025 Tommaso Flaminio, Lluis Godo, Giuliano Rosella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.22377 (`arXiv:2511.22377v1`); DOI: https://doi.org/10.4204/EPTCS.437.14; EPTCS 437, 2025, pp. 128–139
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, fact, proposition, theorem, and example of the compiled paper (`tark25.tex`,
Sections 1–5) is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`, with zero external axioms) inside
`namespace Papers.arxiv_2511_22377` over arbitrary finite Boolean algebras
`{A : Type*} [BooleanAlgebra A] [Finite A]`:

- **Section 2 — Selection functions and conditionals** (`Papers/arxiv_2511_22377/SelectionConditional.lean`):
  atoms `Atom A`, selection functions `SelectionFunction A`, the selection function-based
  conditional operator `selCond` (Eq. (1)), all nine semantic constraints on selection
  functions (`IsEmptySelection`, `IsNormalSelection`, `IsIdentitySelection`,
  `IsCentering1Selection`, `IsCentering2Selection`, `IsCenteredSelection`, `IsUniqueSelection`,
  `IsWellOrderedSelection`, `IsNestedSelection`), Fact 1 (`fact1_selection_conditional_iff`),
  variably strict ($\mathrm{C0}$), Lewis counterfactual ($\mathrm{C1}$), and Stalnaker
  ($\mathrm{C2}$) conditionals, preferential selection functions induced by world-indexed preorders
  (`preorderSelection`), and concrete Stalnaker and non-unique counterfactual witnesses on
  `Set (Fin 3)`.
- **Foundations on Boolean probabilities and belief functions** (`Papers/arxiv_2511_22377/BooleanProb.lean`):
  finitely additive Boolean algebra probability measures (`MeasureTheory.IsBooleanProbMeasure`),
  compatibility with `ProbabilityTheory.IsFinitelyAdditiveProb` (`isBooleanProbMeasure_set_iff`),
  inclusion-exclusion characterization, atomic decomposition and reconstruction
  (`isBooleanProbMeasure_eq_sum_atomsBelow`, `probOfAtomWeights`), positive probabilities
  (`IsPositiveBooleanProb`, `uniformBooleanProb`), and Dempster–Shafer mass distributions and
  belief functions (`IsMassDistribution`, `beliefOfMass`, Eq. (3),
  `MeasureTheory.IsBeliefFunction`, superadditivity `beliefOfMass_superadditive`, total
  monotonicity `beliefOfMass_inclusionExclusion_le`, canonical belief-function characterization
  `isBeliefFunction_beliefOfMass_iff`, and additivity characterization
  `isBooleanProbMeasure_beliefOfMass_iff`).
- **Section 3 — Modalities and probabilities** (`Papers/arxiv_2511_22377/ModalBelief.lean`):
  antecedent-indexed Kripke accessibility relations `accessRel`, normal necessity and possibility
  operators `boxOp` and `diamondOp`, `ModalAlgebra` instance and Kripke complex-algebra isomorphism
  (`indexedModalComplexEquiv`), Fact 2 (`boxOp_eq_selCond`), Fact 3
  (`forall_card_atomsBelow_eq_one_iff_forall_boxOp_eq_diamondOp`), Fact 4
  (`prob_selCond_eq_prob_boxOp`), imaged mass distributions and imaged belief functions
  (`imagedMass`, `imagedBelief`, Eq. (4)), canonical `MeasureTheory.IsBeliefFunction` bridges
  (Eq. (2), `isBeliefFunction_prob_selCond_of_isNormalSelection`), Fact 5 (`fact5_characterization`),
  and Proposition 1 (`prop1_prob_selCond_equivalences`).
- **Section 4 — General $\lambda$-updates** (`Papers/arxiv_2511_22377/LambdaUpdate.lean`):
  mass redistribution functions (`DistributionFunction`, `IsDistributionFunction`,
  `IsTotalDistributionFunction`), Gärdenfors uniform weights (`uniformDist`), Bayesian
  conditionalization (`bayesDist`, `imagedProb_bayesDist_eq_div`), $\lambda$-imaged atomic and event
  probabilities (`imagedAtomProb`, `imagedProb`, Eq. (5), Eq. (6), `imagedProb_eq_double_sum`),
  Fact 6 (`isBooleanProbMeasure_imagedProb`), Fact 7 (`prob_selCond_le_imagedProb`), Theorem 1
  (`prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection` and
  `prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isEmptySelection`), Example 1 on three atoms
  (`example1_lambda_strict_lt_fin3`, `example1_uniform_fin3_values`), and the joint Stalnaker
  non-vacuity witness on `Set (Fin 3)` (`joint_stalnaker_lambda_witness_fin3`).

Statement discrepancies and `a = ⊥` boundary notes in `arXiv:2511.22377v1` are documented with
compiling counterexamples in [Formalization Notes](#formalization-notes).

## Modules

- `Papers.arxiv_2511_22377.SelectionConditional` (`Papers/arxiv_2511_22377/SelectionConditional.lean`)
- `Papers.arxiv_2511_22377.BooleanProb` (`Papers/arxiv_2511_22377/BooleanProb.lean`)
- `Papers.arxiv_2511_22377.ModalBelief` (`Papers/arxiv_2511_22377/ModalBelief.lean`)
- `Papers.arxiv_2511_22377.LambdaUpdate` (`Papers/arxiv_2511_22377/LambdaUpdate.lean`)

## Formalization Notes

The items below record minor typographical and `a = ⊥` boundary discrepancies observed while
formalizing Tommaso Flaminio, Lluis Godo, and Giuliano Rosella, *Conditionals Based on Selection
Functions, Modal Operators and Probabilities*, `arXiv:2511.22377v1` (EPTCS 437, 2025, pp. 128–139,
`tark25.tex`). Each item pairs the exact compiled source location in
`arXiv:2511.22377v1` with a compiling counterexample on a finite Boolean algebra satisfying the
standing assumptions of the paper and the repaired Lean statement.

### 1. Fact 1, Row 9: Boolean Join vs. Metalevel Equality (`tark25.tex`, line 217)

- **Compiled source (`arXiv:2511.22377v1`, Section 2, Fact 1, line 217)**:
  The ninth equivalence characterizing nesting (`f(a ∨ b, α) ⊆ a` or `f(a ∨ b, α) ⊆ b` or
  `f(a ∨ b, α) = f(a, α) ∨ f(b, α)`) writes its left-hand side as
  `((a ∨ b) ⊳_f a) ∨ ((a ∨ b) ⊳_f b) ∨ (((a ∨ b) ⊳_f c) = ((a ⊳_f c) ∧ (b ⊳_f c)))`.
  Here the first two disjuncts are elements of the Boolean algebra `A` joined by `∨`, whereas the
  third disjunct is written with `=` and `= ⊤` is omitted.
- **Analysis and counterexample**:
  If the displayed line is read as a metalevel `Prop` disjunction
  `(∀ a b c, (a ⊔ b) ⊳_f a = ⊤ ∨ (a ⊔ b) ⊳_f b = ⊤ ∨ (a ⊔ b) ⊳_f c = (a ⊳_f c) ⊓ (b ⊳_f c))`,
  it requires all worlds `α ∈ at(A)` to take the same branch of the nesting condition simultaneously.
  On any finite Boolean algebra with at least two distinct atoms—in particular on `Set Bool` with
  the Stalnaker selection function `stalnakerWitnessBool` satisfying identity, well-ordering,
  nesting, centering, uniqueness, normality, and emptiness—taking `a = {true}`, `b = {false}`, and
  `c = {true}` refutes the metalevel disjunction (`nesting_prop_disjunction_counterexample` and
  `not_forall_selCond_prop_disjunction_of_exists_ne_atom` in
  `Papers/arxiv_2511_22377/SelectionConditional.lean`).
- **Repaired statement**:
  Interpreting the third disjunct via Boolean material bi-implication `bihimp` (`↔`, as in Row 8 and
  Lewis's logic $\mathrm{C0}$ cited in `tark25.tex` line 204) and equating the threefold Boolean
  join to `⊤`,
  `∀ a b c : A, selCond f (a ⊔ b) a ⊔ selCond f (a ⊔ b) b ⊔ bihimp (selCond f (a ⊔ b) c) (selCond f a c ⊓ selCond f b c) = ⊤`,
  is equivalent to `IsNestedSelection f` (`selCond_nesting_bihimp_eq_top_iff` in
  `Papers/arxiv_2511_22377/SelectionConditional.lean`).

### 2. Eq. (3): Typographical Summand Index (`tark25.tex`, line 290)

- **Compiled source (`arXiv:2511.22377v1`, Section 3, Eq. (3), line 290)**:
  The general Dempster–Shafer belief function induced by a mass distribution `m : A → [0, 1]` is
  displayed as `Bel(a) = \sum_{b \subseteq a} m(a)` (with summand `m(a)` rather than `m(b)`),
  whereas six lines later Eq. (4) (`tark25.tex` line 296) writes the
  intended formula `Bel_a(b) = \sum_{c \subseteq b} m_a(c)`.
- **Analysis and counterexample**:
  Summing the unindexed constant `m(a)` over `{b ∈ A | b ≤ a}` yields `|{b | b ≤ a}| · m(a)`
  (`unindexedLowerSum_eq_card_mul`), which fails normalization `Bel(⊤) = 1` on genuine mass
  distributions over `Set Bool` (`unindexedLowerSum_singletonTrueMass_univ_ne_one` and
  `unindexedLowerSum_vacuousMass_univ_ne_one` in `Papers/arxiv_2511_22377/BooleanProb.lean`).
- **Repaired statement**:
  `beliefOfMass m a = ∑ b ∈ iicFinset a, m b` (`Papers/arxiv_2511_22377/BooleanProb.lean`) uses the
  summand `m b`, matching Eq. (4) and satisfying normalization `beliefOfMass_top`
  and superadditivity `beliefOfMass_superadditive`.

### 3. Eq. (2) and Mass Normalization `m(⊥) = 0` (`tark25.tex`, lines 280–283, 288)

- **Compiled source (`arXiv:2511.22377v1`, Section 3, Eq. (2) and line 288)**:
  Line 288 defines a mass distribution as `m : A → [0, 1]` with `∑_{a ∈ A} m(a) = 1` (without
  imposing `m(⊥) = 0`), and Eq. (2) states that `P(a ⊳_f ·) = P(□_a^f ·)` is a
  Dempster–Shafer belief function.
- **Analysis and witness**:
  Under the canonical Dempster–Shafer axioms (`MeasureTheory.IsBeliefFunction`, which includes
  `Bel(⊥) = 0`), `beliefOfMass m` is a belief function if and only if `m ⊥ = 0`
  (`isBeliefFunction_beliefOfMass_iff` in `Papers/arxiv_2511_22377/BooleanProb.lean`). Consequently,
  `P(a ⊳_f ·) = Bel_a(·)` satisfies `MeasureTheory.IsBeliefFunction` if and only if
  `imagedMass f P a ⊥ = 0` (`isBeliefFunction_prob_selCond_iff`), which holds for all `a ≠ ⊥` under
  normality (`isBeliefFunction_prob_selCond_of_isNormalSelection`), whereas at `a = ⊥` under
  emptiness `f(⊥, α) = ⊥` one has `P(⊥ ⊳_f ⊥) = P(⊤) = 1 ≠ 0`
  (`not_isBeliefFunction_prob_selCond_bot_of_isEmptySelection`), even though total monotonicity of all
  finite orders holds unconditionally for every `a : A` (`prob_selCond_inclusionExclusion_le`).
  Likewise, for the Section 3 prose remark on uniqueness (`tark25.tex`, line 330), recovering
  `IsUniqueSelection f` (which constrains `a = ⊥`) from `P(a ⊳_f ·)` being a probability measure
  for all `a ≠ ⊥` requires `IsEmptySelection f` and `IsNormalSelection f`
  (`forall_ne_bot_isBooleanProbMeasure_prob_selCond_iff_isUniqueSelection`), while Fact 3
  (`tark25.tex`, line 259) and Proposition 1(ii) (`tark25.tex`, line 318) quantify `|f(a, α)| = 1`
  universally over `α ∈ at(A)` as used in the proof (`tark25.tex`, line 263).

### 4. Section 4 Distribution Function Normalization at `a = ⊥` (`tark25.tex`, lines 347–355)

- **Compiled source (`arXiv:2511.22377v1`, Section 4, lines 347–355)**:
  A distribution function `λ : A × at(A) → [0, 1]^{|at(A)|}` for `f` is introduced with
  `λ(a, α)(β) = 0 ↔ β ∉ f(a, α)` and `∑_{β ∈ f(a, α)} λ(a, α)(β) = 1` stated for all `a ∈ A` and
  `α ∈ at(A)`, while every update definition and result in Section 4 (Eq. (5),
  Eq. (6), Fact 6, Fact 7, and Theorem 1, lines 359–416) restricts `a` to
  `A \ {⊥}`.
- **Analysis and counterexample**:
  Whenever `f` satisfies emptiness (`f(⊥, α) = ⊥`, line 183)—in particular whenever `f` satisfies
  identity (`f(a, α) ≤ a`, line 187), including all variably strict, Lewis counterfactual, and
  Stalnaker selection functions—the set of atoms below `f(⊥, α)` is empty, so the sum over
  `β ∈ f(⊥, α)` equals `0 ≠ 1` on any nontrivial finite Boolean algebra. Consequently, no total
  distribution function (`IsTotalDistributionFunction`) exists for `stalnakerWitnessBool` on
  `Set Bool` (`not_exists_isTotalDistributionFunction_of_isEmptySelection` and
  `not_exists_totalDistributionFunction_stalnakerWitnessBool` in
  `Papers/arxiv_2511_22377/LambdaUpdate.lean`).
- **Repaired statement**:
  `IsDistributionFunction f lam` (`Papers/arxiv_2511_22377/LambdaUpdate.lean`) imposes the support
  and unit-sum normalization on nonzero antecedents `a ≠ ⊥` (matching `a ∈ A \ {⊥}` throughout
  lines 359–416), which is satisfiable on a nontrivial finite Boolean algebra if and only if `f`
  satisfies normality (`exists_isDistributionFunction_iff_isNormalSelection`, witnessed canonically
  by Gärdenfors uniform weights `uniformDist`). Corollaries under `IsTotalDistributionFunction` are
  also provided directly.

### 5. Theorem 1: Unconstrained Selection at `a = ⊥` (`tark25.tex`, lines 410–416)

- **Compiled source (`arXiv:2511.22377v1`, Section 4, Theorem 1, lines 410–416)**:
  For a finite Boolean algebra `A`, a selection function `f` satisfying normality, a distribution
  function `λ`, and a positive probability `P`, Theorem 1 states:
  `(for all a ∈ A \ {⊥} and b ∈ A, P(a ⊳_f b) = P^λ_a(b)) ⇔ f satisfies uniqueness`.
- **Analysis and counterexample**:
  Normality (`f(a, α) ≠ ⊥` for `a ∈ A \ {⊥}`, line 185) and the equality
  `∀ a ∈ A \ {⊥}, ∀ b ∈ A, P(a ⊳_f b) = P^λ_a(b)` inspect `f(a, α)` only for `a ≠ ⊥`, whereas
  uniqueness (`|f(a, α)| ≤ 1` for all `a ∈ A` and `α ∈ at(A)`, line 195) also constrains `a = ⊥`.
  On `Set Bool` with `uniformBooleanProb (Set Bool)`, `nonEmptyBotUniqueNonbotWitnessBool` sets
  `f a α = {true}` for `a ≠ ∅` and `f ∅ α = Set.univ`; together with `uniformDist`, it satisfies
  normality, the full total distribution function axioms (`IsTotalDistributionFunction`, including
  at `a = ∅`), positivity of `P`, and `P(a ⊳_f b) = P^λ_a(b)` for all `a ≠ ∅` and `b`, while
  `|f(∅, α)| = 2 > 1` refutes `IsUniqueSelection` (`thm1_unconstrained_bot_counterexample` in
  `Papers/arxiv_2511_22377/LambdaUpdate.lean`).
- **Repaired statements**:
  1. Without restricting `f(⊥, α)`, equality `∀ a ≠ ⊥, ∀ b, P(a ⊳_f b) = P^λ_a(b)` is equivalent to
     uniqueness on nonzero antecedents `IsUniqueOnNonbotSelection f`
     (`prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection` and
     `prob_selCond_eq_imagedProb_iff_isUniqueOnNonbotSelection_of_isTotalDistributionFunction`).
  2. Under emptiness `IsEmptySelection f` (in particular under `IsIdentitySelection f`), `f(⊥, α) = ⊥`
     automatically has `0 ≤ 1` atoms, recovering the equivalence with full `IsUniqueSelection f`
     (`prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isEmptySelection` and
     `prob_selCond_eq_imagedProb_iff_isUniqueSelection_of_isIdentitySelection` in
     `Papers/arxiv_2511_22377/LambdaUpdate.lean`).
