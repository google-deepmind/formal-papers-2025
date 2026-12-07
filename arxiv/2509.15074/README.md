# Weighted Automata for Exact Inference in Discrete Probabilistic Programs (`arXiv:2509.15074`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dominik Geißler and Tobias Winkler, *"Weighted Automata for Exact Inference in Discrete Probabilistic Programs"* (`arXiv:2509.15074v1`). All definitions, lemmas, theorems, and examples in `main.tex` (`arXiv:2509.15074v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or literature axioms.

## Source & Attribution

- **Title**: *Weighted Automata for Exact Inference in Discrete Probabilistic Programs*
- **Author(s)**: Dominik Geißler, Tobias Winkler
- **Copyright**: Copyright © 2025 Dominik Geißler, Tobias Winkler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.15074 (`arXiv:2509.15074v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2509_15074`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_15074/Semirings.lean` | ω-continuous semirings, formal power series `FPS`, matrix Kleene star `matStar`, Definition 1 (`WeightedAutomaton`), Example 1 semiring isomorphisms |
| `Papers/arxiv_2509_15074/WeightedAutomata.lean` | Linear `ℝ₊V`-automata `FinLinAut`, Definition 2 (`IsPGA`), Parikh/word-lifting semantics, `DistPGA`, basic distribution PGAs (`geomPGA`, `diracPGA`, `unifPGA`) |
| `Papers/arxiv_2509_15074/MassComputation.lean` | Kuich Theorem 4.1 over `ℝ≥0∞`, active-state trimming, LP/M-matrix characterization, executable rational solver `computeMassRat`, Lemma 1 (`computeMassRat_correct`, `computeMassRat_computableInPolyTime`) |
| `Papers/arxiv_2509_15074/Guards.lean` | Definition 3 (`ReDiP`), Table 1 guards (`Guard`), Definition 4 (`nfaModelsGuard`, `dfaModelsGuard`), `FinDFA`, `guardDFA`, Lemma 2 (`guardDFA_modelsGuard`, `guardDFA_numStates_le`) |
| `Papers/arxiv_2509_15074/BlockStar.lean` | Block-diagonal, block-upper-triangular, and Schur-complement Kleene star identities; variable substitution `substVar`; `bernPGA` and Example 1 mass (`exampleFPS`, `exampleFPS_mass`) |
| `Papers/arxiv_2509_15074/AutomataConstructions.lean` | Label substitution (`labelSubsOne`, `labelSubsZero`), concatenation (`concat`), weighted union (`weightedUnion`), Definition 5 (`transSubst`), `X += Y` / `X += iid(D, Y)` gadgets, `normalizePGA` |
| `Papers/arxiv_2509_15074/AutomataFiltering.lean` | Definition 6 (`prodNFA`, `prodDFA`), Lemma 4 (`prodDFA_coeff_behavior`, `prodDFA_guard_coeff_behavior`), Definition 7 (`decrPos`, `decrAut`) |
| `Papers/arxiv_2509_15074/Semantics.lean` | Table 2 (`evalProg`), Lemma 3 (`evalProg_isPGA`), repaired Theorem 1 (`complexity_semantics`) + disproofs (`complexity_literal_false`, `complexity_requires_base_and_states`), Example 3 (`motivatingProg_mass`, `motivatingProg_highRisk_prob`) |
| `Papers/arxiv_2509_15074/OperationalSemantics.lean` | Definition 8 (`opMarkovChain` via `TauCeti.Probability.markovChainLaw`), Theorem 2 (`operational_soundness`, `operational_soundness_requires_isNormalized`), Example 4 (`ex4_identities`), executable witness `geomHalfRat_mass_witness` |

## Claim-to-Declaration Map

All line numbers refer to `main.tex` (`arXiv:2509.15074v1`):

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2509_15074` |
| :--- | :--- |
| Example 1 (`ex:fps`, L557) | `fpsBoolEquivLanguage`, `fpsENNRealEquivMvPowerSeries`, `exampleFPS`, `exampleFPS_mass` |
| Definition 1 (Weighted Automaton, L580) | `OmegaContinuousSemiring`, `WeightedAutomaton`, `WeightedAutomaton.behavior` |
| Example 2 (Relevant Automata, L607) | `FinLinAut`, `FinNFA`, `FinDFA`, `geomPGA`, `bernPGA`, `diracPGA`, `unifPGA` |
| Definition 2 (`def:pga`, L629) | `FinLinAut.IsPGA`, `FinLinAut.IsNormalized`, `DistPGA` |
| Lemma 1 (`thm:computeMass`, L644) | `RatLinAut`, `computeMassRat`, `computeMassRat_correct`, `computeMassRat_computableInPolyTime`, `geomHalfRat_mass_witness` |
| Definition 3 (`def:syntax-redip`, L709) | `ReDiP`, `ReDiP.skip`, `ReDiP.HasNoIID` |
| Table 1 (`tab:guards`, L752) | `Guard`, `Guard.eval`, `Guard.evalBool` |
| Definition 4 (`def:modelingGuard`, L770) | `nfaModelsGuard`, `dfaModelsGuard` |
| Lemma 2 (Properties of `ℬ_φ`, L781) | `guardDFA`, `guardDFA_modelsGuard`, `guardDFA_numStates_le` |
| Lemma 3 (`thm:endofunction`, L801) | `evalProg_isNormalized`, `evalProg_mass_le`, `evalProg_isPGA` |
| Table 2 (`tab:semantics`, L809) | `evalProg`, `coeff_evalProg_*` |
| Definition 5 (Transition Substitution, L918) | `FinLinAut.transSubst`, `FinLinAut.transSubst_behavior`, `FinLinAut.transSubst_mass` |
| Definition 6 (Product, L957) | `FinLinAut.prodNFA`, `FinLinAut.prodDFA` |
| Lemma 4 (`thm:filter`, L973) | `FinLinAut.prodDFA_coeff_behavior`, `FinLinAut.prodDFA_guard_coeff_behavior` |
| Definition 7 (`def:decr`, L1001) | `FinLinAut.decrPos`, `FinLinAut.decrAut`, `FinLinAut.decrAut_coeff_behavior` |
| Example 3 (`ex:semanticsMotivating`, L1058) | `motivatingPrior`, `motivatingProg`, `motivatingProg_coeff`, `motivatingProg_mass`, `motivatingProg_highRisk_prob` |
| Theorem 1 (`thm:complexity-semantics`, L1088) | `complexity_semantics`, `complexity_semantics_size`, `complexity_literal_false`, `complexity_requires_base_and_states` (see Formalization Notes) |
| Definition 8 (`def:operationalMarkovChain`, L1114) | `OpState`, `stepRun`, `stepPMF`, `opKernel`, `initMeasure`, `opMarkovChain` |
| Theorem 2 (`thm:opequiv`, L1139) | `opMarkovChain_eventuallyTerm_eq`, `opMarkovChain_eventuallyError_eq`, `opMarkovChain_compl_eventuallyError_eq`, `operational_soundness`, `operational_soundness_requires_isNormalized` |
| Example 4 (`ex:mc-semantics`, L1151) | `ex4Prior`, `ex4Prog`, `ex4Prog_coeff`, `ex4Prog_mass`, `ex4_identities` |

## Upstream Libraries Reused

- **Mathlib**: `MvPowerSeries`, `Language`, `DFA`, `NFA`, `PMF`, `ProbabilityTheory.Kernel`, `MeasureTheory.Measure`, `Matrix`, `ENNReal`, `NNReal`, `Finsupp`.
- **TauCeti**: `TauCeti.Probability.Process.MarkovChain` (`TauCeti.Probability.markovChainLaw`, `Measure.markovChainLaw_map_eval`, `Measure.markovChainLaw_setOf_apply_eq_comp`, `TauCeti.Probability.markovChainLaw_map_pair_succ`, `TauCeti.Probability.markovChainLaw_map_eval_zero`).
- **Cslib / CslibFrontier**: `Cslib.LinearAlgebra.ratSolve`, `Cslib.LinearAlgebra.LinearSystemInput`, `Turing.MultiTapeTM.ComputableInPolyTime`, and `enc_structure` for the executable polynomial-time mass solver in `MassComputation.lean`.

## Formalization Notes

1. **Theorem 1 (`thm:complexity-semantics`, `main.tex:1088-1097`, `arXiv:2509.15074v1`)**:
   The paper states that the output automaton size is $O(|\mathcal{A}| \cdot |\mathcal{A}_D|^{|P|} \cdot n^{|P|\eta})$, where $n$ is the maximum constant occurring in $P$ and $\eta$ is the maximum guard size. Because the guard DFA $\mathcal{B}_{X < n}$ has $n + 1$ states (not $n$), iterated filtering multiplies the transition count by $n + 1$ per step rather than $n$. On the normalized proper PGA `A = geomPGA (1/2) ()` (with $|A| = 1$) and `P_k = (observe (X < 2))^{k+1}` (with $|P_k| = k + 1$, $n = 2$, $\eta = 1$, and $|\mathcal{A}_D| = 1$), the exact output transition count is $3^{k+1}$, which exceeds $C \cdot 2^{k+1}$ for every constant $C$.
   - **Compiling disproofs (standard Lean axioms)**: `Papers.arxiv_2509_15074.complexity_literal_false` refutes the literal `arXiv:2509.15074v1` bound $O(|\mathcal{A}| \cdot |\mathcal{A}_D|^{|P|} \cdot n^{|P|\eta})$. Additionally, `Papers.arxiv_2509_15074.complexity_requires_base_and_states` proves that even after replacing $n$ by $n + 1$, both an exponential inductive base factor (witnessed by `(X--)^{k+1}`, where $n = 0$, $S_D = 1$, yet size grows as $\ge 2^{k+1}$) and the state-count term $|Q(\mathcal{A})| + |\mathcal{A}|$ (witnessed by `diracPGA 0 ()`, where $|\mathcal{A}| = 0$, followed by `X += 1`) remain necessary.
   - **Repaired uniform bound**: `Papers.arxiv_2509_15074.complexity_semantics` and `Papers.arxiv_2509_15074.complexity_semantics_size` establish the sharp upper bound
     $|Q(\llbracket P \rrbracket(\mathcal{A}))| + |\llbracket P \rrbracket(\mathcal{A})| \le (|Q(\mathcal{A})| + |\mathcal{A}|) \cdot (13 \cdot S_D \cdot (n + 1)^{\max(\eta, 1)})^{|P|}$,
     where $S_D = \max(|Q(\mathcal{A}_D)| + |\mathcal{A}_D|, 1)$. This bound restores the inductive base factor $13^{|P|}$ (needed because `decr` scales transitions by up to $3$ and `transSubst` gadgets by up to $13$ per step) and the state-count term $|Q(\mathcal{A})| + |\mathcal{A}|$ (needed because concatenation adds $|Q(\mathcal{A})|$ transitions even when $|\mathcal{A}| = 0$).


2. **Lemma 1 (`thm:computeMass`, `main.tex:644-659`, `arXiv:2509.15074v1`)**:
   The proof sketch in `main.tex:651-658` writes the least-fixed-point linear program directly over all states of $\mathcal{A}$ via $M \cdot B + F = B$. When an automaton contains a state that is unreachable from initial states and can reach a final weight $F > 0$ while carrying a cycle of weight $\ge 1$, the global system $M \cdot B + F = B$ has no nonnegative real solution even though the automaton's total mass is finite (and similarly a reachable non-coaccessible cycle of weight $\ge 1$ violates $\rho(M) < 1$ for $(I - M)$ even though $B = 0$ on non-coaccessible states remains a solution).
   - **Compiling counterexample (standard Lean axioms)**: `Papers.arxiv_2509_15074.unreachable_divergent_counterexample`.
   - **Active-state trimmed algorithm and proofs**: `Papers.arxiv_2509_15074.computeMassRat` first trims to active states (forward-reachable from $I > 0$ and backward-coaccessible from $F > 0$) and then solves the active augmented linear system in polynomial time (`computeMassRat_correct`, `computeMassRat_computableInPolyTime`, using binary rational weights `encRat` and binary variable indices `encOption encNat`, with concrete executable witness `geomHalfRat_mass_witness`).

3. **Normalization convention in Sections 4–5 (`main.tex`, `arXiv:2509.15074v1`)**:
   While the opening of Section 4 (`main.tex:796-800`) fixes a PGA $\mathcal{A}$ without stating normalization globally, normalization (initial and final weights are scalar constants in $\mathbb{R}_+$) is explicitly stated in Lemma 3 (`main.tex:801-807`), Sections 4.1–4.2 (`main.tex:842, 884`), Lemma 4 (`main.tex:975`), and Definition 7 (`main.tex:1003`), and is implicitly assumed in Theorem 2 (`main.tex:1141`). In the Lean formalization this assumption is carried explicitly as `FinLinAut.IsNormalized`, proved to be preserved by every program transformer in Lemma 3 (`evalProg_isNormalized`), included as a hypothesis of Theorem 2 (`operational_soundness`), and shown necessary for the Table 2 transformer in `operational_soundness_requires_isNormalized`.
