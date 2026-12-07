# Automating the Derivation of Unification Algorithms: A Case Study in Deductive Program Synthesis

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Richard Waldinger's paper *"Automating the Derivation of Unification
Algorithms: A Case Study in Deductive Program Synthesis"* (`arXiv:2508.11136`; *Journal of Symbolic
Computation*, January–February 2027).

## Formalization Notes

The notes below record six minor statement discrepancies encountered while formalizing the compiled
LaTeX source `unify.tex` of Richard Waldinger, *"Automating the Derivation of Unification
Algorithms: A Case Study in Deductive Program Synthesis"* (`arXiv:2508.11136`; *Journal of Symbolic
Computation*, January–February 2027). None of these items affects the soundness, completeness, or
termination of the paper's synthesized unification algorithm (`unify.tex`, lines 5904–5959), which
is verified in full in `UnificationDerivation.lean`.

---

### 1. Truncated Display for Nonatomic Component Equality (`unify.tex`, lines 345–349)

- **Source location**: `unify.tex`, lines 345–349 (`arXiv:2508.11136`, Subsection *"Left and Right
  Functions"*).
- **Description**: Immediately after the prose sentence *"Two nonatomic expressions $d$ and $e$ are
  equal if their corresponding left and right components are equal"*, the displayed formula reads
  $$\lnot(\mathit{is\text{-}atom}(d)) \land \lnot(\mathit{is\text{-}atom}(e)) \Rightarrow \mathit{left}(d) = \mathit{left}(e)),$$
  with an unmatched closing parenthesis and without `d = e` or `right(d) = right(e)`. Taken
  literally as an implication, the display does not hold for distinct nonatomic expressions such as
  $d = \mathit{nil} \bullet \mathit{nil}$ and $e = {*} \bullet {*}$, which satisfy
  $\mathit{left}(d) = \mathit{nil} \neq {*} = \mathit{left}(e)$.
- **Counterexample in Lean**: `Papers.arxiv_2508_11136.SExpr.exists_not_isAtom_and_left_ne`
  (`Expressions.lean`).
- **Amended statement in Lean**:
  `Papers.arxiv_2508_11136.SExpr.eq_iff_left_eq_and_right_eq_of_not_isAtom` (`Expressions.lean`),
  establishing $d = e \Leftrightarrow (\mathit{left}(d) = \mathit{left}(e) \land
  \mathit{right}(d) = \mathit{right}(e))$ for all nonatomic expressions $d$ and $e$.

---

### 2. Forward Direction of the Reduction Instance Property (`unify.tex`, lines 865–883, `prop:instance-reduce`)

- **Source location**: `unify.tex`, lines 865–883 (`arXiv:2508.11136`, Subsection *"Unifiers"*,
  label `prop:instance-reduce`).
- **Description**: The *instance property* of the reduction relation is stated as the equivalence
  $$\mathit{reduce}(\theta_0, v, \theta) \Leftrightarrow \mathit{reduce}(\theta_0, v \triangleleft \theta_0, \theta)$$
  for substitutions $\theta_0, \theta$ and variable sets $v$. On lines 873–877 of the proof, the
  one-way inclusion $v \triangleleft \theta_0 \subseteq v \cup \mathit{range}(\theta_0)$
  (`prop:vars-range-subset`) is treated as a bidirectional equivalence ("precisely when"). While the
  reverse implication $\mathit{reduce}(\theta_0, v \triangleleft \theta_0, \theta) \Rightarrow
  \mathit{reduce}(\theta_0, v, \theta)$ holds unconditionally, the forward implication fails when
  $v$ intersects $\mathit{dom}(\theta_0)$: for distinct variables $x \neq y$, taking the proper
  idempotent environment $\theta_0 = \{x \mapsto y\}$, variable set $v = \{x\}$, and proper
  idempotent extension $\theta = \{y \mapsto x\}$ (satisfying $\theta_0 \sqsupseteq_{\mathrm{gen}}
  \theta$, since $\{x \mapsto y\} \diamond \{y \mapsto x\} = \{y \mapsto x\}$) gives
  $\mathit{range}(\theta) = \{x\} \subseteq \{y\} \cup \{x\} = \mathit{range}(\theta_0) \cup v$,
  whereas $v \triangleleft \theta_0 = \{y\}$ yields $\mathit{range}(\theta_0) \cup
  (v \triangleleft \theta_0) = \{y\}$, which does not contain $x$. Notice that in the subsequent
  proof of `prop:mgiu-instance` (`unify.tex`, lines 1048–1058), $\mathit{reduce}$ is applied only to
  an already-instantiated variable set $v = \mathit{vars}(e_1, e_2) \triangleleft \theta_0$, for
  which the iterated equivalence holds unconditionally.
- **Counterexample in Lean**: `Papers.arxiv_2508_11136.exists_reduce_and_not_reduce_applyVarSet`
  and `Papers.arxiv_2508_11136.reduce_single_and_not_reduce_applyVarSet` (`Unifiers.lean`).
- **Amended statements in Lean**:
  - Unconditional reverse implication: `Papers.arxiv_2508_11136.Reduce.of_applyVarSet`
    (`Unifiers.lean`).
  - Equivalence when $\mathit{dom}(\theta_0)$ is disjoint from $v$:
    `Papers.arxiv_2508_11136.reduce_iff_reduce_applyVarSet_of_disjoint` (`Unifiers.lean`).
  - Unconditional iterated stabilization $\mathit{reduce}(\theta_0, (v \triangleleft \theta_0)
    \triangleleft \theta_0, \theta) \Leftrightarrow \mathit{reduce}(\theta_0, v \triangleleft
    \theta_0, \theta)$ (and unconditional `mgiu` instance invariance):
    `Papers.arxiv_2508_11136.reduce_applyVarSet_applyVarSet_iff` and
    `Papers.arxiv_2508_11136.mgiu_apply_iff` (`Unifiers.lean`).

---

### 3. Strict vs. Weak Variable-Set Inclusion on Component Pairs (`unify.tex`, lines 1293–1299)

- **Source location**: `unify.tex`, lines 1293–1299 (`arXiv:2508.11136`, Subsection *"Mathematical
  Induction"*, paragraph *"Relations on Tuples"*).
- **Description**: Using the strict variable-set relation $\langle d_1, d_2 \rangle \prec_{\mathit{vars}}
  \langle e_1, e_2 \rangle \Leftrightarrow \mathit{vars}(\langle d_1, d_2 \rangle) \subset
  \mathit{vars}(\langle e_1, e_2 \rangle)$ defined on lines 1282–1285, lines 1293–1299 state that
  for nonatomic $e_1$ and $e_2$, $\langle \mathit{left}(e_1), \mathit{left}(e_2) \rangle
  \prec_{\mathit{vars}} \langle e_1, e_2 \rangle$ and $\langle \mathit{right}(e_1),
  \mathit{right}(e_2) \rangle \prec_{\mathit{vars}} \langle e_1, e_2 \rangle$. As noted earlier on
  lines 404–405 for single expressions, proper subexpressions need not have strictly fewer
  variables when variables are repeated across branches: for $e_1 = x \bullet x$ and
  $e_2 = x \bullet x$, all three variable sets equal $\{x\}$, so strict inclusion $\subset$ does
  not hold. Later in the unification derivation (`unify.tex`, lines 4392–4393), only weak inclusion
  $\subseteq$ is used.
- **Counterexample in Lean**:
  `Papers.arxiv_2508_11136.SExpr.exists_not_isAtom_not_pairLtVars_left_right`
  (`WellFoundedRelations.lean`).
- **Amended statements in Lean**:
  - Strict tuple size decrease $\prec_{\mathit{size}}$:
    `Papers.arxiv_2508_11136.SExpr.pairLtSize_left_of_not_isAtom` and
    `Papers.arxiv_2508_11136.SExpr.pairLtSize_right_of_not_isAtom` (`WellFoundedRelations.lean`).
  - Weak tuple variable-set inclusion $\subseteq$:
    `Papers.arxiv_2508_11136.SExpr.vars_pair_left_subset_of_not_isAtom` and
    `Papers.arxiv_2508_11136.SExpr.vars_pair_right_subset_of_not_isAtom`
    (`WellFoundedRelations.lean`).

---

### 4. Omitted Distinctness Condition in the Tableau Replacement-Range Assertion (`unify.tex`, lines 3592–3595)

- **Source location**: `unify.tex`, lines 3592–3595 (`arXiv:2508.11136`, Subsection *"Introduction
  of the Replacement"*).
- **Description**: In the subject-domain introduction (`unify.tex`, line 524, `prop-repl-range`),
  the equality $\mathit{range}(\{x \mapsto e\}) = \mathit{vars}(e)$ is stated under the condition
  that $x$ and $e$ are distinct, with $\{x \mapsto x\} = \{\}$. In the tableau step on lines
  3592–3595, the assertion box writes $\mathit{is\text{-}var}(X) \Rightarrow
  \mathit{range}(\{X \mapsto E\}) = \mathit{vars}(E)$ without the guard $X \neq E$. For $E = X$,
  $\mathit{range}(\{X \mapsto X\}) = \mathit{range}(\{\}) = \emptyset \neq \{X\} = \mathit{vars}(X)$.
  In the surrounding derivation (`unify.tex`, lines 3580–3614), $e_1 \neq e_2$ already holds as a
  case assumption (and even without it, weak inclusion $\mathit{range}(\{X \mapsto E\}) \subseteq
  \mathit{vars}(E)$ suffices to discharge the subset goal).
- **Counterexample in Lean**: `Papers.arxiv_2508_11136.Subst.range_replacement_self_ne_vars`
  (`Substitutions.lean`).
- **Amended statements in Lean**:
  - Exact equality for $X \neq E$:
    `Papers.arxiv_2508_11136.Subst.range_replacement_of_isVar_of_ne` (`Substitutions.lean`).
  - Unconditional upper bound $\mathit{range}(\{X \mapsto E\}) \subseteq \mathit{vars}(E)$:
    `Papers.arxiv_2508_11136.Subst.range_replacement_subset` (`Substitutions.lean`).

---

### 5. Nonatomic-vs.-Atom Prose Remark on Argument Reversal (`unify.tex`, line 4059)

- **Source location**: `unify.tex`, line 4059 (`arXiv:2508.11136`, Subsubsection *"Reversing the
  Expression Arguments"*).
- **Description**: Summarizing the goal $\mathit{size}(e_2) < \mathit{size}(e_1)$ on line 4050, the
  prose remarks: *"In particular, we can reverse arguments if the second argument is a variable (of
  size 0) and the first a constant (of size 1), or if the second argument is an atom and the first
  is not."* Under the paper's definition of $\mathit{size}$ (`unify.tex`, lines 367–373, where every
  constant has size $1$, every variable has size $0$, and each $\bullet$ node adds $1$), a
  nonatomic expression built purely from variables such as $e_1 = x \bullet y$ has size
  $1 + 0 + 0 = 1$, which equals the size of a constant atom $e_2 = c$. Thus $\mathit{size}(e_2) <
  \mathit{size}(e_1)$ and $\langle \theta_0, e_2, e_1 \rangle \prec_U \langle \theta_0, e_1, e_2
  \rangle$ do not hold when $e_2$ is a constant atom. Consistent with this, the final synthesized
  program (`unify.tex`, lines 5941–5946) returns $\bot$ when $\mathit{is\text{-}const}(e_2)$ and
  reverses arguments only when $\mathit{is\text{-}var}(e_2)$.
- **Counterexample in Lean**: `Papers.arxiv_2508_11136.not_uRel_swap_cons_var_const`
  (`UnificationOrder.lean`).
- **Amended statement in Lean**: `Papers.arxiv_2508_11136.uRel_swap_of_not_isAtom_of_isVar` and
  `Papers.arxiv_2508_11136.uRel_swap_of_size_lt` (`UnificationOrder.lean`).

---

### 6. Omitted Properness Guard in an Intermediate Tableau Assertion Box (`unify.tex`, lines 4192–4199)

- **Source location**: `unify.tex`, lines 4192–4199 (`arXiv:2508.11136`, Subsubsection
  *"Introduction of the Instance Recursive Call"*).
- **Description**: When introducing the *vars-range proper-subset property* (`prop:vars-range-proper-subset`,
  originally stated on line 580 for a *proper* idempotent substitution $\theta$), the tableau
  assertion box on lines 4192–4199 writes
  $$\bigl(\mathit{range}(\Theta) \cup \mathit{vars}(E \triangleleft \Theta) \subset
    \mathit{range}(\Theta) \cup \mathit{vars}(E)\bigr) \Leftarrow
    \bigl(\mathit{idem}(\Theta) \land \lnot\,\mathit{misses}(\Theta, E)\bigr),$$
  omitting $\mathit{is\text{-}proper}(\Theta)$ (which does appear in the goal rows immediately
  preceding and following on lines 4179 and 4214). Because the improper failure substitution $\bot$
  is included in the domain of substitutions (`unify.tex`, lines 441–444 and 529), taking
  $\Theta = \bot$ and $E = \langle \mathit{nil}, \mathit{nil} \rangle$ satisfies
  $\mathit{idem}(\bot)$ ($\bot \diamond \bot = \bot$) and $\lnot\,\mathit{misses}(\bot, E)$
  ($E \triangleleft \bot = {*} \neq E$), while both union sets equal $\emptyset$.
- **Counterexample in Lean**:
  `Papers.arxiv_2508_11136.fail_isIdempotent_not_misses_and_not_rangeVarsRel`
  (`UnificationOrder.lean`).
- **Amended statements in Lean**: `Papers.arxiv_2508_11136.Subst.range_union_vars_apply_ssubset`
  (`Substitutions.lean`) and `Papers.arxiv_2508_11136.rangeVarsRel_apply_of_not_misses_pair`
  (`UnificationOrder.lean`), including the explicit hypothesis `θ₀.IsProper` matching lines 580 and
  4214.

## Source & Attribution

- **Title**: *Automating the Derivation of Unification Algorithms: A Case Study in Deductive Program Synthesis*
- **Author(s)**: Richard Waldinger
- **Copyright**: Copyright © 2026 Richard Waldinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11136 (`arXiv:2508.11136v3`); Journal of Symbolic Computation, January-February 2027
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

All compiled mathematical content of `arXiv:2508.11136` (`unify.tex`, lines 1–5973 and 6937–7172)
is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
external axiom extensions and no unproved or conditional conjecture hypotheses:

1. **Subject-domain theory of symbolic expressions, substitutions, and unifiers**:
   - Lisp-style S-expressions (`SExpr C V`) over arbitrary constant and variable types
     `{C : Type u}` and `{V : Type v}` (with zero decidable-equality typeclass restrictions),
     distinguished `nil` and `blackHole` (`*`) constants, decomposers `left`/`right`, subexpression
     relations `OccursProperly` (`ε`) and `OccursIn` (`ε̲`), symbol-count `size`, finite variable
     sets `vars`, and tuple encodings.
   - Proper finite-domain substitutions (`ProperSubst C V`) and totalized substitutions
     (`Subst C V`, adjoining the improper failure substitution `Subst.fail` (`⊥`) mapping every
     expression to `SExpr.blackHole`), substitution application (`◁`), variable-set action,
     `dom`/`range`/`vars`/`Misses`, parallel addition (`+`), single-variable and expression-indexed
     replacements (`{e₁ ↦ e₂}`), sequential composition (`◆`), permutation substitutions and
     standardizing apart over `[Infinite V]`, idempotence (`θ ◆ θ = θ` iff
     `Disjoint θ.dom θ.range`), and the vars-range subset and proper-subset theorems.
   - Unifiers (`Subst.IsUnifier`), unifiability (`SExpr.Unifiable`), strong (`θ₁ ◆ θ₂ = θ₂`) and
     weak (`∃ δ, θ₁ ◆ δ = θ₂`) more-generality, relative most-general idempotence (`Mgi`),
     variable-set reductions (`Reduce`), and most-general idempotent reducing unifiers (`Mgiu`),
     together with all worked benchmark examples from the paper.
2. **Deductive program synthesis and deductive-tableau calculus**:
   - Quantifier-free first-order signatures (`Signature`), computable primitive specifications
     (`PrimitiveSpec`), mutually recursive terms with conditional expressions (`SynTerm`) and
     formulas (`SynFormula`), proper term substitutions (`TermSubst`), standardizing apart,
     nonempty-carrier interpretations (`Interp`), hole contexts (`FormulaHoleCtx`,
     `TermHoleFormulaCtx`), equivalence and equality substitutivity, and theory validity.
   - Declarative program specifications (`Spec`, `ProgramSatisfies`), deductive tableaus
     (`TableauRow`, `AllowableOutput`, `IsCorrectInModel`, `IsCorrect`), soundness of duality,
     implication/conjunction/disjunction splitting, instantiation, permutation renaming, orphaned
     output removal, valid-assertion introduction, goal-goal / assertion-assertion / assertion-goal
     resolution across all four present/missing output-entry combinations, equivalence replacement,
     equality replacement (paramodulation), well-founded inductive assertions, and recursive
     program extraction (`wellFounded_recursive_synthesis`).
3. **Derivation, termination, and verification of the unification algorithm**:
   - All case-analysis and inductive synthesis branches of the unification derivation, the
     lexicographic well-founded unification relation `uRel` (`≺_lex(range-vars, size1)`) and its
     symmetric counterpart `uRelSecond`, sharpness counterexamples showing why idempotence and
     properness are essential for termination, and nested nonatomic reduction without `misses`
     guards.
   - The final three-argument environment-passing unification algorithm `unify`, its exact
     conditional unfolding equation `unify_eq` matching `unify.tex` lines 5904–5959 on idempotent
     environments, total correctness (`unify_mgiu`, `unify_unifyIO`), soundness and completeness
     (`unify_isProper_iff_exists_unifier`, `unify_eq_fail_iff_no_proper_extension`), the standard
     two-argument specialization `unifyEmpty`, the symmetric right-first (`unifyRightFirst`) and
     occurs-check-first (`unifyOccursFirst`) synthesized variants, concrete multi-variable
     benchmarks, and an explicit instantiation of the first-order deductive-tableau framework on
     the unification domain (`UnifySig`, `unifyPrimSpec`, `unifyInterp`, `unifySpec`,
     `unifyBodySynTerm`, `unifyTableau_inductiveStep_holds`,
     `unify_synthesized_via_wellFounded_recursion`).

All declarations reside inside `namespace Papers.arxiv_2508_11136`.

---

## Section-to-Module Mapping

| Paper Section (`unify.tex`) | Lean Module | Main Contents |
|:--- |:--- |:--- |
| Section 1, *"Expressions"* (lines 327–433) | `Papers/arxiv_2508_11136/Expressions.lean` | `SConst`, `SExpr`, `left`/`right`, `OccursProperly`, `OccursIn`, `size`, `vars`, Lisp tuples |
| Section 1, *"Substitutions"* (lines 434–586) | `Papers/arxiv_2508_11136/Substitutions.lean` | `ProperSubst`, `Subst`, `apply`, `dom`, `range`, `Misses`, `add`, `replacement`, `comp`, `IsPermutation`, `IsIdempotent` |
| Section 1, *"Unifiers"* (lines 587–1064) | `Papers/arxiv_2508_11136/Unifiers.lean` | `IsUnifier`, `Unifiable`, `MoreGeneral`, `WeaklyMoreGeneral`, `Mgi`, `Reduce`, `Mgiu`, worked examples |
| Section 2, *"Subject Domain Theory"* (lines 1070–1143) | `Papers/arxiv_2508_11136/SyntaxTerms.lean`, `Papers/arxiv_2508_11136/SyntaxModels.lean` | `Signature`, `PrimitiveSpec`, `SynTerm`, `SynFormula`, `TermSubst`, `Interp`, hole contexts, substitutivity |
| Section 2, *"Mathematical Induction"* (lines 1144–1459) | `Papers/arxiv_2508_11136/WellFoundedRelations.lean` | Sequences, stabilization convergence, `HasNoDecreasingSeq`, `InducedRel`, `IsWeaklyDecreasingSeq`, `LexPair`, `InducedLex`, `ltLexVarsSize` |
| Section 2, *"Specifications"* through *"Recursive Programs"* (lines 1461–2286) | `Papers/arxiv_2508_11136/DeductiveTableau.lean` | `Spec`, `ProgramSatisfies`, `TableauRow`, `AllowableOutput`, `IsCorrect`, splitting, resolution, replacement, `wellFounded_recursive_synthesis` |
| Section 3, *"The Specification"* through *"Nonatomic Expressions"* (lines 2295–5884) | `Papers/arxiv_2508_11136/UnificationOrder.lean` | `UnifyIO`, non-recursive synthesis branches, `rangeVarsRel`, `sizeFirstRel`, `uRel`, `wellFounded_uRel`, recursive decrease & reduction theorems |
| Section 3, *"The Final Program"* & *"The Snark Proof"* (lines 5886–5973) | `Papers/arxiv_2508_11136/UnificationDerivation.lean` | `unify`, `unify_eq`, `unify_mgiu`, `unifyEmpty`, `unifyRightFirst`, `unifyOccursFirst`, benchmarks, first-order tableau synthesis bridge |
| Umbrella re-export | `Papers/arxiv_2508_11136.lean` | Re-exports all nine modules above |

---

## Key Definitions and Theorems

- `Papers.arxiv_2508_11136.Mgiu`: most-general idempotent reducing unifier relation
  `Mgiu θ₀ e₁ e₂ θ`, requiring `e₁.apply θ = e₂.apply θ`, `θ₀.MoreGeneral θ`, `Mgi θ₀ e₁ e₂ θ`, and
  `Reduce θ₀ (Subst.applyVarSet (SExpr.varsPair e₁ e₂) θ₀) θ`.
- `Papers.arxiv_2508_11136.uRel` and `Papers.arxiv_2508_11136.wellFounded_uRel`: the
  lexicographic unification ordering combining strict finite variable-set inclusion on
  `θ₀.range ∪ (SExpr.pair e₁ e₂).vars` with `<` on `e₁.size`, proved well-founded over arbitrary
  carrier types `C` and `V`.
- `Papers.arxiv_2508_11136.unify`, `Papers.arxiv_2508_11136.unify_eq`, and
  `Papers.arxiv_2508_11136.unify_mgiu`: the extracted three-argument unification algorithm, its
  verbatim conditional unfolding equation on idempotent environments, and its proof of total
  correctness `θ₀.IsIdempotent → Mgiu θ₀ e₁ e₂ (unify θ₀ e₁ e₂)`.
- `Papers.arxiv_2508_11136.unify_isProper_iff_exists_unifier` and
  `Papers.arxiv_2508_11136.unifyEmpty_mostGeneral_unifier`: completeness of `unify` relative to
  proper unifying extensions of `θ₀` and classical most-general-unifier universality for
  `unifyEmpty e₁ e₂ := unify .empty e₁ e₂`.
- `Papers.arxiv_2508_11136.goalGoalResolution_isCorrect`,
  `Papers.arxiv_2508_11136.assertionGoalResolution_isCorrect`,
  `Papers.arxiv_2508_11136.equivReplacement_left_isCorrect`,
  `Papers.arxiv_2508_11136.eqReplacement_left_isCorrect`, and
  `Papers.arxiv_2508_11136.wellFounded_recursive_synthesis`: soundness of the deductive-tableau
  inference rules and well-founded recursive program extraction, instantiated end-to-end on the
  unification specification in `Papers.arxiv_2508_11136.unifyTableau_inductiveStep_holds` and
  `Papers.arxiv_2508_11136.unify_synthesized_via_wellFounded_recursion`.

---
