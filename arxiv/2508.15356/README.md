# ε-Stationary Nash Equilibria in Multi-player Stochastic Graph Games (`arXiv:2508.15356`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of **arXiv:2508.15356** (*ε-Stationary Nash Equilibria in Multi-player Stochastic Graph Games* by Ali Asadi, Léonard Brice, Krishnendu Chatterjee, and K. S. Thejaswini), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *ε-Stationary Nash Equilibria in Multi-player Stochastic Graph Games*
- **Author(s)**: Ali Asadi, Léonard Brice, Krishnendu Chatterjee, K. S. Thejaswini
- **Copyright**: \Copyright{Ali Asadi, L\'eonard Brice, Krishnendu Chatterjee, K. S. Thejaswini}
- **Source**: https://arxiv.org/abs/2508.15356v2 (`arXiv:2508.15356v2`); arXiv:2508.15356v2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Conjecture 1 (`conjecture:1`, `main.tex:1022-1028`) is formalized as a `Prop` definition (`PolyBitApproxNEConjecture`), not as an axiom.

## Summary of Main Results & 1:1 Correspondence

Every compiled definition, problem, lemma, proposition, claim, theorem, and conjecture in `main.tex` (Sections 2–5 and Appendices A–C) is formalized inside `namespace Papers.arxiv_2508_15356`:

| Paper Item | Source Location (`main.tex`) | Lean Declaration | Module | Status |
| :--- | :--- | :--- | :--- | :--- |
| Binary bit-size `bit(n)`, `bit(p/q)` | §2 (`422–425`) | `bitSizeNat`, `bitSizeNat_eq_clog`, `bitSizeRat` | `Defs.lean` | Proved |
| Def. 1 (Game `𝒢`, plays, `𝔼_σ[μ_i]`) | §2 (`439–457`) | `StochasticGame`, `expectedPayoffFrom`, `integral_playPayoff_eq_expectedPayoffFrom` | `Defs.lean` | Proved |
| Def. 2 (MDP, Markov chain) | §2 (`461–464`) | `MarkovDecisionProcess`, `MarkovChainGame`, `toCslibMarkovChain` | `Defs.lean` | Proved |
| Def. 3 & 4 (NE, `ε`-NE) | §2 (`494–506`) | `StochasticGame.IsNashEquilibrium`, `IsEpsNashEquilibrium`, `IsConstrainedNashEquilibrium`, `IsEpsConstrainedNashEquilibrium` | `Defs.lean` | Proved |
| Prob. 1 & 2 (Constrained & Approx. CENE) | §2 (`508–529`) | `constrainedNEProblem`, `approxConstrainedNEProblem` | `ComplexityInstances.lean` | Defined |
| MDP pure optimal stationary strategy | §2 / §3.3 (`612, 811–822`) | `exists_pure_optimal_strategy`, `mdpValueFrom_bellman`, `mdpVal_attained_by_pure` | `MDPOptimality.lean` | Proved |
| Lemma `[BPR96, Thm. 1.3.5]` (`lem:radius-of-etr`) | §3.1 (`684–688`) | `exists_solution_abs_le_of_polySystem`, `parametricCoordinateCoeffNormExponent_le_doubleExp` | `PolySystemBall.lean` | Proved |
| Prop. (`ETRSentence`, ETR encoding) | §3.1 (`630–632`) | `etrSentence_constrainedNE` | `ETREncoding.lean` | Proved |
| Lemma (`lem:double-exponential-patience`) | §3.1 (`620–627`) | `exists_constrainedNE_doubleExp_lower_bound` | `DoubleExponentialPatience.lean` | Proved |
| Lemma `[Sol03, Thm. 6]` (MC continuity) | §3.2 (`786–791`) | `solan_continuity_reachability`, `solan_continuity_expectedReward` | `SolanContinuity.lean` | Proved |
| Lemma `[FM13, Lemma 5]` (Float dist. approx.) | §3.2 (`769–773`) | `fm13_lemma5_approx_dist`, `exists_floatDist_approx` | `FloatingPoint.lean` | Proved |
| Lemma (`lem:floating-point-eps-nash`) | §3.2 (`763–766`) | `exists_floatingPoint_epsConstrainedNE`, `exists_succinct_floatingPoint_epsConstrainedNE` | `FloatingPoint.lean` | Proved |
| Lemma `[FM13, Thm. 4]` (Approx. MC reachability) | §3.3 (`800–809`) | `approxReachProb`, `approxReachProb_spec`, `fm13_thm4_polyTime` | `StateElimination.lean`, `FloatPolyTime.lean` | Proved |
| Lemma (`Result:Approximate_MDPs`, `promise-coNP`) | §3.3 (`811–822`) | `approxMDPProblem`, `approxMDPProblem_mem_promiseCoNP` | `ComplexityInstances.lean`, `MDPUpperBound.lean` | Proved |
| **Theorem (`thm:np-np-upper-bound`)** (`FNP^NP` & `promise-NP^NP`) | §3 (`577–580, 849–874`) | `approxConstrainedNE_mem_FNPWithOracle`, `approxConstrainedNE_mem_PromiseNPWithOracle` | `UpperBoundComplexity.lean` | Proved |
| Claims `claim:beta`, `gamma`, `delta`, `eta` | App. A (`1080–1140`) | `smallProb_claim_beta`, `smallProb_claim_gamma`, `smallProb_claim_delta`, `smallProb_claim_eta`, `smallProb_alpha_eq` | `SmallProbGame.lean` | Proved |
| Lemma (`lem:doubleexpsmall`) | §4 / App. A (`992–995, 1057–1140`) | `smallProb_doubleExpSmall` | `SmallProbabilities.lean` | Proved |
| Lemma (`lem:double_exp_NE_exists`) | §4 / App. A (`1001–1004, 1142–1182`) | `smallProb_doubleExpNE_exists` | `SmallProbabilities.lean` | Proved |
| **Theorem (`thm:Gn`)** (Double-exp. small prob. needed) | §4 (`879–882`) | `thm_Gn` | `SmallProbabilities.lean` | Proved |
| Lemma (`lem:epsilon_implies_simple_exp`) | §4 / App. A (`1013–1017, 1184–1212`) | `smallProb_epsilon_implies_simple_exp` | `SmallProbabilities.lean` | Proved |
| Conjecture 1 (`conjecture:1`) | §4 (`1022–1028`) | `PolyBitApproxNEConjecture` | `SmallProbabilities.lean` | Stated (`Prop`) |
| Appendix B Prop. (`prop:formulaimpliesNE`) | App. B (`1215–1241`) | `appB_prop_formulaimpliesNE` (repaired `1 / 2^{n+1}`) | `LowerBoundAppendixB.lean` | Proved |
| Claims 5–7 & Prop. (`prop:NEimpliesFormula`) | App. B (`1243–1325`) | `appB_claim_literal_dichotomy`, `appB_claim_clause_has_high_literal`, `appB_prop_NEimpliesFormula` | `LowerBoundAppendixB.lean` | Proved |
| Appendix C Reduction `𝒢^φ` (poly-time Karp) | App. C (`1328–1401`) | `satGameOfNorm`, `satGameInstance`, `computableInPolyTime_satGameInstance`, `satGameOfNorm_wellFormed` | `LowerBoundReduction.lean` | Proved |
| Proposition 2 (`φ` SAT ⇒ exact CNE) | App. C (`1402–1423`) | `satGame_sat_implies_exact_CNE` | `LowerBoundAppendixC.lean` | Proved |
| Appendix C Claim (`claim:payoff_solver`) | App. C (`1453–1473`) | `satGame_claim_payoff_solver` | `LowerBoundAppendixC.lean` | Proved |
| Proposition 3 (`φ` UNSAT ⇒ no `2^{-3m}`-CNE) | App. C (`1430–1512`) | `satGame_unsat_implies_no_eps_CNE` | `LowerBoundAppendixC.lean` | Proved |
| **Theorem (`sec:lowerbounds` / App. C, NP-hardness)** | §5 / App. C (`1477–1483`) | `approxConstrainedNEProblem_npHard` | `LowerBoundAppendixC.lean` | Proved |
| Concrete joint non-vacuity witnesses | — | `witness_smallProbGame_n2`, `witness_satGame_yes`, `witness_satGame_no`, `witness_appB_sat_unsat_and_typo`, `witness_approxMDPProblem_yes_and_no` | `Witnesses.lean` | Proved |

## Formalization Notes

- **Appendix B outgoing probabilities at `s₀` (`main.tex:1234–1235, 1312, 1314, 1319, 1321`, `arXiv:2508.15356`)**: In the compiled proof of `prop:formulaimpliesNE` (`main.tex:1234–1235`), the outgoing probabilities from the initial stochastic vertex `s₀` to `t_⊥` and `s₁` are written as `1 / 2^{n+2}` (and `1 / 2^{k+2}` at `main.tex:1234`), with the identity `1/4 + … + 1/2^{n+1} + 1/2^{n+2} = 1/2` asserted at `main.tex:1235` (and the same `1/2^{n+2}` weight reused in Claim 7 at `main.tex:1312–1321`). Because `∑_{k=1}^n 1/2^{k+1} = 1/2 - 1/2^{n+1}`, adding `1/2^{n+2}` gives `1/2 - 1/2^{n+2} < 1/2` (and leaves the total outgoing probability from `s₀` equal to `1 - 1/2^{n+1} < 1`). The compiling witness `Papers.arxiv_2508_15356.appB_source_prob_typo_witness` in `LowerBoundAppendixB.lean` establishes this arithmetic gap on standard Lean axioms and proves that setting the transition probabilities on `(s₀, t_⊥)` and `(s₀, s₁)` to `1/2^{n+1}` yields exact sum `1` at `s₀` and exact payoff `1/2` for player `□`. Under this repair, both `appB_prop_formulaimpliesNE` and `appB_prop_NEimpliesFormula` hold unconditionally (resolving also the swapped "green"/"red" terminology between `main.tex:1287` and `main.tex:1303`, the Eq. (1) citation at `main.tex:1276` where Eq. (2) is used, and the `2^{m+2}mε` typo for `2^{n+1}mε` at `main.tex:1297, 1299, 1302`).

## Module Structure & Upstream Reuse

The package comprises 21 submodules re-exported by `Papers/arxiv-2508.15356.lean`:

- **Core game semantics & Markov chains**: `Defs.lean`, `MarkovChainTheory.lean`, `SolanContinuity.lean`, `MDPOptimality.lean` (reusing `Cslib.Probability.MarkovChain` and `TauCeti.Probability.markovChainLaw` for the Ionescu–Tulcea path measure bridge).
- **Existential theory of the reals & patience bound**: `PolySystemBall.lean`, `ETREncoding.lean`, `DoubleExponentialPatience.lean` (reusing `Cslib.Logic.RealArithmetic.Formula` and `CslibFrontier.Algebra.RealClosed.RealZeroRadius` / `parametric_coordinate_bound`).
- **Floating-point strategies, state elimination & complexity upper bounds**: `FloatingPoint.lean`, `StateElimination.lean`, `ComplexityInstances.lean`, `FloatPolyTime.lean`, `FloatPayoffEval.lean`, `MDPUpperBound.lean`, `UpperBoundOracle.lean`, `UpperBoundComplexity.lean` (reusing `Cslib.Computability.Complexity.PolyTime`, `CslibFrontier.Computability.Complexity.Classes.{NP,CoNP,Oracle,Promise}`, and `CslibFrontier.Computability.Complexity.Encodings`).
- **Double-exponentially small probabilities**: `SmallProbGame.lean`, `SmallProbabilities.lean`.
- **NP-hardness reductions (Appendices B & C) and witnesses**: `LowerBoundReduction.lean`, `LowerBoundAppendixC.lean`, `LowerBoundAppendixB.lean`, `Witnesses.lean` (reusing `Cslib.Logic.PL.{CNF,Clause,Literal}` and `CslibFrontier.Computability.Complexity.Classes.Promise.Reduction` / `ThreeSAT`).
