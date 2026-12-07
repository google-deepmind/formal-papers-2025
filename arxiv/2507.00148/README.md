# Sensitivity and Query Complexity under Uncertainty (`arXiv:2507.00148v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Deepu Benson, Balagopal Komarath, Nikhil Mande, Sai Soumya
Nalli, Jayalal Sarma, and Karteek Sreenivasaiah, *Sensitivity and Query Complexity under
Uncertainty* (`arXiv:2507.00148v1`).

## Source & Attribution

- **Title**: *Sensitivity and Query Complexity under Uncertainty*
- **Author(s)**: Deepu Benson, Balagopal Komarath, Nikhil Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah
- **Copyright**: Copyright © 2025 Deepu Benson, Balagopal Komarath, Nikhil Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.00148 (`arXiv:2507.00148v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules and Main Results

| Paper Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Def 1.2 (`def:hfe`), Defs 2.1–2.6, Kleene logic & `f̃` | `K3`, `hazardFreeExt`, `TernaryTree`, `uDepth`, `uSize`, `uSensitivity`, `uBlockSensitivity`, `uCertificateComplexity`, `uRandomizedComplexity`, `uQuantumComplexity` | `Defs.lean` |
| Def 1.5 (`mMUX_n`) | `mMuxFun`, `mMuxFun_isMonotone`, `mMuxFun_depth_eq` | `Defs.lean`, `QueryModels.lean` |
| Thm 3.1 (`thm:sbscc`), Obs 3.3–3.4 | `thm_sbscc` (`max(k₁, k₂) ≤ s_u ≤ bs_u ≤ cc_u ≤ k₁ + k₂ - 1`), `obs_exists_u_cert`, `obs_unstable_certificate_no_u` | `Sensitivity.lean` |
| Lemma 3.5 (`lem:firstInconsistency1`), Thm 3.6 (`thm: algo upper bound`) | `upperBoundTree`, `thm_algo_upper_bound`, `uDepth_le_two_mul_uSensitivity_sq` | `Sensitivity.lean` |
| Thm 1.3 (`thm:sensthm`; see Formalization Notes) | `tribes_depth_quadratic_gap` (counterexample to linear `D_u`) + `uDepth_le_two_mul_uSensitivity_sq` (`D_u ≤ 2 s_u^2`) | `Sensitivity.lean` |
| Thm 3.7 (`thm:senstr`) | `thm_senstr` | `SensitivityExt.lean` |
| Lemma 3.8 (`lem:usen-sen`) | `lem_usen_sen` (`s_u^(u)(f) ≤ 2 s(f) - 1`) | `SensitivityExt.lean` |
| Thm 3.9 (`thm:ccstr`) & `MAJ_{2n+1}` tightness | `thm_ccstr`, `majFun_sensitivity_bounds` | `SensitivityExt.lean` |
| Appendix B (Defs B.1–B.2, Claim B.3) | `stableSensitivity`, `stabilitySensitivity`, `claim_alt_sensitivity`, `alt_sensitivity_linear_equiv` | `SensitivityExt.lean` |
| Lemma 4.1 (`lem: yao`) | `lem_yao` | `QueryModels.lean` |
| Thm 4.2 (`thm: ambainis`) | `thm_ambainis` | `QueryModels.lean` |
| Lemma 4.3 (`lem: unstable randomized quantum bs`) | `lem_unstable_randomized_quantum_bs` | `QueryModels.lean` |
| Thm 4.4 / Thm 1.7 (`thm:hazard-free-relationships` / `thm: main`) | `thm_hazard_free_relationships` (`D_u ≤ 200 R_u^2`, `D_u ≤ 3001250 Q_u^4`) | `QueryModels.lean` |
| Lemma 1.4 (`lem:monsame`) | `lem_monsame` (`D_u = Θ(D)`, `R_u = Θ(R)`, `Q_u = Θ(Q)` for monotone `f`) | `QueryModels.lean` |
| Alg 2, Claims 4.6–4.8 (`claim:datainout`, `claim:nounqueriedud`, `claim:allsel`; see Formalization Notes) | `AdvMuxState`, `claim_datainout`, `claim_nounqueriedud`, `claim_allsel_counterexample`, `claim_allsel_of_rChanged`, `advMux_query_count_ge` | `MuxDepth.lean` |
| Thm 4.5 (`thm:muxevasive`) & Thm 1.6 (`thm:muxdepth`) | `thm_muxevasive`, `thm_muxdepth` (`D_u(MUX_n) = 2^n + n`) | `MuxDepth.lean` |
| Lemma 4.9 (`lemm:muxRandQuant`) | `lemm_muxRandQuant` (`R_u(MUX_n) = Θ(2^n)`, `Q_u(MUX_n) = Θ(2^{n/2})`) | `MuxRandQuant.lean` |
| Thm 4.10 (`app:nonmoneasy`) | `nonMonEasyFun_nonMonotone`, `nonMonEasyFun_nonDegenerate`, `nonMonEasyFun_uDepth_eq` (`D_u(f_n) = 2n + 1`) | `NonMonEasy.lean` |
| Lemma 5.1 (`lem:lalpha`) & Thm 1.8 (`thm:muxsize`) | `lem_lalpha`, `thm_muxsize` (`2·4^n ≤ size_u(MUX_n) ≤ 4^{n+1} - 3^n`) | `TreeSizeExt.lean` |
| Thm 1.9 (`thm:andsize`) | `thm_andsize` (`size_u(AND_n) = 2^{n+1} - 1`) | `TreeSize.lean` |
| Thm 5.2 (`thm:pisize`), Claim 5.3 & `cm_{3k}` | `thm_pisize`, `cmFun_uSize_lower_bound` | `TreeSize.lean` |
| Thm 1.10 (`thm:dttoudt`) & tightness | `thm_dttoudt`, `andFun_dtSize_tight`, `parityFun_uSize_tight` | `TreeSize.lean` |
| Thm 1.12 (`thm:kbitsize`) | `PartialTernaryTree`, `kBitTree`, `thm_kbitsize`, `thm_kbitsize_ternary` (`size ≤ s^{2^{k+1}-1}`, `depth ≤ 2^k d`) | `TreeSizeExt.lean` |
| Lemma 7.1 (`lem:neighbors`) & Thm 1.11 (`thm:senball`) | `lem_neighbors`, `thm_senball` | `LearningAndPRAM.lean` |
| Appendix A (Thm A.3, Lemmas A.4–A.5, `app:cooknisanun`) | `CREWPRAM`, `pramK_pramL_closed_form`, `lem_pram_KL_bound`, `thm_crew_pram_lower_bound`, `crewPRAM_nonvacuity` | `LearningAndPRAM.lean` |

## Upstream Carriers Reused

- `Cslib.Logics.Kleene.Basic`: `Cslib.Logic.Kleene.Value`, `InfoLE`, `ofBool`, `toOption`, lattice
  operations `⊓` and `⊔`.
- `Cslib.Computability.QueryComplexity.{Defs,Measures}`: `Cslib.BooleanFunction`, `Cslib.BitString`,
  `Block`, `PartialAssignment`, `Agrees`, `support`, `size`, `BitString.sensitivity`.
- `CslibFrontier.Computability.DecisionTree.{Basic,Leaves,Prune,Composition}`:
  `Cslib.DecisionTree`, `eval`, `depth`, `leafCount`, `nodeCount`, `queries`, `path`, `prune`,
  `seqFin`, `complexity`.
- `CslibFrontier.Computability.RandomizedCost` & `QueryComplexity.Randomized`:
  `Cslib.RandomizedCost`, `simplexComplexity`, `simplexDistributionalComplexity`,
  `exists_simplexDistributionalComplexity_eq_simplexComplexity` (Yao's minimax principle),
  `Solves.amplify` (strict-majority error reduction).
- `CslibFrontier.Computability.QueryComplexity.Quantum.{Search,ValueQuery,ValueAdversary,Composition,UnknownSearch}`:
  `State`, `ValueState`, `valueOracle`, `addStep`, `runValue`, `exists_sim_value`,
  `one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value` (Ambainis's adversary bound),
  `twice`, `orStage`, `orSearch`, `abs_measureProb_run_orSearch_sub_le` (unknown-count Grover).

## Formalization Notes

1. **Theorem 1.3 (`thm:sensthm`, `main.tex:205-207`, `arXiv:2507.00148`)**:
   In the Introduction, Theorem 1.3 informally lists `D_u(f)` among the parameters stated to be
   "linearly equivalent" to `s_u(f)`. In Section 3.1, the formal restatement (Theorem 3.1,
   `thm:sbscc`, lines 354–360) omits `D_u(f)`, and Theorem 3.6 (`thm: algo upper bound`,
   lines 461–469) proves the quadratic bound `D_u(f) ≤ cc_u(f) · bs_u(f) ≤ 2 · s_u(f)^2`.
   In `Sensitivity.lean`, `tribes_depth_quadratic_gap` verifies on standard Lean axioms that for
   every `m ≥ 1`, `s_u(Tribes_m) ≤ 2m` while `D_u(Tribes_m) ≥ m^2`, showing that `D_u(f)` cannot
   be bounded linearly in `s_u(f)`, while `uDepth_le_two_mul_uSensitivity_sq` proves the sharp
   quadratic bound `D_u(f) ≤ 2 · s_u(f)^2`.

2. **Claim 4.8 (`claim:allsel`, `main.tex:671-678`, `arXiv:2507.00148`)**:
   In the proof of Theorem 4.5 (`thm:muxevasive`), Claim 4.8 asserts that whenever the querier
   outputs an answer against Algorithm 2 (`algo:advmux`), all selector bits must have been
   queried (`Q_s = [n]`). The proof assumes that `U_d \ Q_d` became empty via a data query
   (line 619), setting `r` and returning `0`. However, `U_d \ Q_d` can also become empty via a
   selector query removing the remaining unqueried data bits from `U_d` (line 614). In
   `MuxDepth.lean`, `AdvMuxState.claim_allsel_counterexample` exhibits a 3-query sequence for
   `n = 2, k = 0` (querying `x_{11}`, `x_{10}`, then `s_0`) that satisfies all invariants of
   Algorithm 2 with `U_d \ Q_d = ∅`, `Q_s = {0} ≠ [2]`, and forces `MUX̃_2(z) = 1` on every
   consistent input with `0` uncertain bits. The sharp repair is proved in
   `AdvMuxState.claim_allsel_of_rChanged` (when line 619 fired, `Q_s = [n]`) and
   `AdvMuxState.advMux_query_count_ge` (when line 619 never fired, `q := |Q_s| > k` and
   `|Q_s| + |Q_d| ≥ q + 2^{n - q + k} ≥ 2^k + n`), so Theorem 4.5 (`thm_muxevasive`) and
   Theorem 1.6 (`thm_muxdepth`) hold unconditionally as stated.

3. **Quantum simulation constant in Lemma 1.4 (`lem:monsame`, `main.tex:731`, `arXiv:2507.00148`)**:
   In the forward-only `Cslib.Quantum.runValue` model over `ZMod 3` (`O_x^3 = I`), uncomputing
   `O_x^{-1} = O_x^2` uses 2 forward calls to `O_x`, so one Boolean phase query is simulated
   exactly by 3 value queries (`simPhaseByValue`), giving `Q_u(f) ≤ 192 · Q(f)` in `lem_monsame`
   and `Q_u(MUX_n) ≤ n + 96 · (⌊√(2^n)⌋ + 1)` in `lemm_muxRandQuant` (matching the asymptotic
   `O(Q(f))` and `O(2^{n/2})` bounds).

4. **Decision tree model for Theorem 1.12 (`thm:kbitsize`, `main.tex:284-286,957`, `arXiv:2507.00148`)**:
   In `TreeSizeExt.lean`, `PartialTernaryTree` models decision trees over `{0, u, 1}` whose
   internal nodes may omit `u`-branches (`node2`), unifying Boolean decision trees (`ofBoolTree`,
   with `T^0 = T` having size `s` and depth `d` on `0`-uncertainty inputs) and full ternary trees
   (`ofTernaryTree`, used by `kBitTree` for `k ≥ 1`). Thus `thm_kbitsize` holds unconditionally
   for all `k : ℕ` (with `thm_kbitsize_ternary` additionally recording the full `TernaryTree`
   witness for `k ≥ 1`).
