# From MBQI to Enumerative Instantiation and Back (`arXiv:2506.22584`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of the logical framework, algorithms, soundness and termination
properties, and worked examples from *From MBQI to Enumerative Instantiation and Back* by
Marek Dančo, Petra Hozzová, and Mikoláš Janota (`arXiv:2506.22584`), proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *From MBQI to Enumerative Instantiation and Back*
- **Author(s)**: Marek Dančo, Petra Hozzová, Mikoláš Janota
- **Copyright**: Copyright © 2025 Marek Dančo, Petra Hozzová, Mikoláš Janota (*"Copyright for this paper by its authors. Use permitted under Creative Commons License Attribution 4.0 International (CC BY 4.0)."*)
- **Source**: https://arxiv.org/abs/2506.22584 (`arXiv:2506.22584v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, algorithmic properties, and worked
examples in Sections 2–3 of `arXiv:2506.22584` (`main.tex`),
built directly on canonical first-order logic carriers from `Mathlib.ModelTheory`,
`TauCeti.ModelTheory.Complexity`, and `CslibFrontier.Logics.FirstOrder.Basic`:

- **Section 2 (Preliminaries, `main.tex:130-166`)**: First-order MBQI input formulas
  $G \land \bigwedge_j \forall \bar{x}^j.\,\varphi_j$ (Eq. (1)), semantic and ground
  counterexamples, soundness of `satisfiable` termination when every $\neg \varphi_j^{\mathcal{M}}$
  is unsatisfiable, model equivalence under ground instantiation, and strict model exclusion.
- **Section 3 (Algorithm 1 & Motivating UFLIA Benchmark, `main.tex:168-238`)**: Execution
  semantics and traces of Algorithm 1 (*MBQI with Relevant Domain*), soundness for both
  `satisfiable` and `unsatisfiable` outcomes, pairwise distinctness of explored models across
  iterations, termination and completeness on finite ground-model spaces, the uncountability
  remark for real numerals, and full analysis of the motivating SMT-LIB UFLIA benchmark
  $\forall x.\, x > 0 \to f(x) = -1000 \cdot f(x - 1) \land f(0) = 1 \land f(20) < 0$
  (unsatisfiability, exact necessity and sufficiency of instantiating $\{1, \dots, 20\}$, and a
  20-iteration Algorithm 1 `unsat` trace).
- **Section 3.1 (Finding a Counterexample, `main.tex:264-350`)**: Total lexicographic
  preference ordering on relevant-domain terms, the preferred-term prefix $\mathcal{P}(T_{x,j})$
  (first third), minimal-term extraction, syntactic and semantic Equations (2) and (3) in
  $L[[\mathcal{M}]]$, unsatisfiable-core variable-clause existence, monotonicity of domain
  loosening ($\mathcal{NC} \to \mathcal{C} \to \emptyset$), strict decrease of the potential
  $2|\mathcal{NC}| + |\mathcal{C}|$, guaranteed termination in at most $2|\bar{x}^j|$ steps
  with sound ground counterexample extraction for any core-selection oracle, and a concrete
  3-variable witness demonstrating simultaneous per-variable hybridization across all three tiers.
- **Section 3.2 (Relevant Domain, `main.tex:351-485`)**: Domain nodes ($T_{x,j}$, $T_f$,
  $T_{f,i}$, $T_u$), top-level symbol function $\mathit{tls}(t)$ and domain map $T^*(t)$, the
  merging rules table, equivalence closure via `Relation.EqvGen`, default-constant (`0`)
  nonemptiness, order-independence, monotonicity under ground extension, a concrete witness of
  relevant-domain incompleteness, and a complete analysis of the worked example in
  `main.tex:467-485` (see Formalization Notes below).

Section 4 (*Preliminary Experiments*, Table 1) reports empirical solver counts across 22 IMO
benchmarks using PySMT/Z3, cvc5, SMTInterpol, and Vampire, and Section 5 is a prose conclusion;
neither contains mathematical claims requiring formal proof.

## Module & Declaration Map

| Module | Source section (`main.tex`) | Key declarations (`Papers.arxiv_2506_22584.*`) |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2506_22584/Defs.lean) | §2 (`141-165`), §3 (`193`, `402-439`) | `QuantifiedFormula`, `MBQIProblem`, `arithUFLanguage`, `ArithUFModel`, `termDepth` |
| [MBQI.lean](Papers/arxiv_2506_22584/MBQI.lean) | §2 (`154-165`), §3 Alg. 1 (`183-238`) | `satisfiable_of_no_counterexample`, `instantiation_preserves_models`, `counterexample_excludes_model`, `MBQITrace`, `MBQIRunResult`, `mbqi_sound_sat`, `mbqi_sound_unsat`, `mbqiTrace_models_nodup`, `mbqi_terminates_of_finite_models`, `not_surjective_countable_to_real`, `ufliaExample_unsat`, `ufliaExample_partial_sat_of_missing`, `ufliaExample_partial_unsat_of_subset`, `ufliaExample_mbqi_unsat_trace`, `mbqi_sat_run_witness` |
| [Counterexample.lean](Papers/arxiv_2506_22584/Counterexample.lean) | §3.1 (`264-332`) | `TermPriorityKey`, `TermPreference`, `preferredTerms`, `preferredTerms_subset`, `preferredTerms_downward_closed`, `leastTermWithValue`, `eqClausesFormula`, `looseningFormula`, `realize_looseningFormula_iff`, `realize_eqClausesFormula_iff`, `LooseningState`, `IsUnsatCore`, `exists_var_in_unsatCore`, `coreGuidedLoosening_terminates_sound`, `hybrid_three_tier_witness` |
| [RelevantDomain.lean](Papers/arxiv_2506_22584/RelevantDomain.lean) | §3.2 (`351-485`) | `DomainNode`, `TStarMode`, `topLevelSymbol`, `termDomainNode`, `problemMergePairs`, `mergeClosure`, `relevantDomain`, `relevantDomain_nonempty`, `mergeClosure_mono_addGround`, `rawRelevantDomain_mono_addGround`, `relevantDomain_incomplete_witness`, `workedExample_literal_discrepancy`, `workedExample_repaired_exact` |

## Formalization Notes

1. **Ground uninterpreted applications in the Section 3.2 worked example (`main.tex:402-421`, `467-485`, `arXiv:2506.22584`)**:
   In the printed definitions of $\mathit{tls}(t)$ (`main.tex:403-412`) and $T^*(t)$
   (`main.tex:415-421`), the branch mapping an uninterpreted function application
   $g(t_1, \dots, t_n)$ to $g$ (and hence $T_g$) is guarded by *"and $t$ is not ground"*, while
   every ground term $u$ is mapped to $T_u$. On the worked example formula
   $(f(3, a) \ge 4 + g(b)) \land (\forall x, y.\, f(x, y) < x + g(y)) \land (\forall x.\, g(x) = g(x + 2))$
   (`main.tex:469`), the ground subterms $f(3, a)$ and $g(b)$ therefore map under the literal
   rules to $T_{f(3,a)}$ and $T_{g(b)}$ rather than $T_f$ and $T_g$. Consequently, the literal
   merging table produces `merge(T_4, T_{g(b)})` and `merge(T_{f(3,a)}, T_{4 + g(b)})`, leaving
   $T_4$ and $T_{4 + g(b)}$ disconnected from $T_{x,1}$ and yielding
   $\mathcal{U}(T_{x,1}) = \{3\}$ rather than $\{3, 4, 4 + g(b)\}$; moreover, adding
   $g(2) = g(4)$ (`main.tex:483-484`) still leaves $T_{x,1}$ and $T_{y,1}$ in disjoint classes
   under the literal rules. This is proved formally in
   `Papers.arxiv_2506_22584.workedExample_literal_discrepancy`.

   Removing the *"and $t$ is not ground"* guard for positive-arity uninterpreted applications
   $g(t_1, \dots, t_n)$ ($n \ge 1$) — formalized as `TStarMode.repaired` — maps $f(3, a) \mapsto T_f$
   and $g(b) \mapsto T_g$ while preserving $T_a, T_b$ for 0-ary uninterpreted constants and
   $T_{4 + g(b)}$ for ground arithmetic terms. Under `TStarMode.repaired`, the merging rules
   reproduce the exact two disjoint unions
   $\{T_{x,1}, T_{f,1}, T_g, T_f, T_4, T_3, T_{4+g(b)}\}$ and
   $\{T_{y,1}, T_{f,2}, T_{g,1}, T_a, T_b, T_{x,2}, T_2\}$, the exact relevant domains
   $\mathcal{U}(T_{x,1}) = \{3, 4, 4 + g(b)\}$ and
   $\mathcal{U}(T_{y,1}) = \mathcal{U}(T_{x,2}) = \{2, a, b\}$ (`main.tex:474-479`), and the
   subsequent union merge upon adding the simplified ground instantiation $g(2) = g(4)$
   (`main.tex:483-484`), proved in `Papers.arxiv_2506_22584.workedExample_repaired_exact`.

2. **Core-membership phrasing in Section 3.1 (`main.tex:300-304`, `arXiv:2506.22584`)**:
   In `main.tex:300`, the prose remarks that when Equation (2) is unsatisfiable, *"one of the new
   clauses must be unsatisfiable"*, and immediately explains that the algorithm extracts a
   variable-restriction clause from an unsatisfiable core of Equation (2). Individually, each
   clause $\bigvee_{t \in \mathcal{P}(T_{x,j})} x = t^{\mathcal{M}}$ is satisfiable whenever
   $\mathcal{P}(T_{x,j}) \neq \emptyset$; what holds unconditionally whenever
   $\neg \varphi_j^{\mathcal{M}}$ is satisfiable is that every unsatisfiable core of
   Equation (2)/(3) must contain at least one variable-restriction clause, proved in
   `Papers.arxiv_2506_22584.exists_var_in_unsatCore`.
