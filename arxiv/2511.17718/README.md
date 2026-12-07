# Formalization of `arXiv:2511.17718v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of Nazanin Mirhosseini and Jie Luo, *"Unified Error Analysis for Synchronous and Asynchronous Two-User Random Access"*, [`arXiv:2511.17718v2`](https://arxiv.org/abs/2511.17718) (`ISIT2026_Arxiv_Version.tex`, including `Figure1.eps` / `Figure1.eps.png`).

All declarations are proved in `namespace Papers.arxiv_2511_17718` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

**Note on theorem-statement discrepancies**: As detailed in [Formalization Notes](#formalization-notes), the printed bounds in Theorems 1, 2, and 4 contain two discrepancies (`>` instead of `≥` in the RCU tail probability, and `1/|R|` instead of `1` when moving `∑` outside `min{1, ...}`). Both literal formulations are explicitly formalized and refuted across all codebooks and decoders (`SyncJointErrata.lean`, `SyncSingleErrata.lean`, `AsyncErrata.lean`), and all downstream theorems (Theorems 1–4 and combined synchronous receiver achievability) are proved under the sharp repaired bounds (`syncJointBound`, `syncSingleBound`, `asyncBound`) as well as the strictly tighter grouped bounds (`syncJointBoundGrouped`, `syncSingleBoundGrouped`, `asyncBoundGrouped`). Sections I (*Introduction*) and V (*Conclusion*) are prose-only overview and summary sections with no theorem claims or simulation plots.

---

## Module Map

| Module | Contents & Role |
|---|---|
| `Papers/arxiv_2511_17718.lean` | Root public re-export importing all 18 submodules below |
| `Papers/arxiv_2511_17718/EnsembleTools.lean` | Finite PMF expectation API (`pmfExpect`), product restrictions, `finsetArgmax`, threshold-union / Neyman–Pearson lemmas, and `sum_min_inv_card_le_min_one_sum` |
| `Papers/arxiv_2511_17718/Defs.lean` | Canonical discrete memoryless block channel (`dmcExtend` from `PaperLib`), `DecoderDecision`, `RegionPartition`, `IsOpSplit`, `CodeEnsemble`, `SyncCodebook`, `syncGEP`/`syncAvgGEP`, `syncGEP12`/`syncAvgGEP12`, `syncGEP1`/`syncAvgGEP1` |
| `Papers/arxiv_2511_17718/ReceiverSynthesis.lean` | Four-case receiver synthesis `combineSubDecoders`, Theorem 3 (Eq. (20): `syncGEP_le_sup_opSplit`, `syncAvgGEP_le_sup_opSplit`), and Section IV temporary ID collision bound (Eq. (28): `tempIDCollisionProb_le`, `tempIDCollisionProb_two`) |
| `Papers/arxiv_2511_17718/SyncJointRules.lean` | Joint sub-decoder `D_{12}` (`subDecoder12Rule`), marginalized likelihood `syncJointLikelihood`, RCU probabilities `rcuJointProb{One,Two,Empty}`, and pairwise/grouped Theorem 1 bounds |
| `Papers/arxiv_2511_17718/SyncJointEnsemble.lean` | Random codebook ensemble averaging for `D_{12}` |
| `Papers/arxiv_2511_17718/SyncJointCases.lean` | Error-event decomposition and RCU / miss / collision conditional bounds for `D_{12}` |
| `Papers/arxiv_2511_17718/SyncJointCondBound.lean` | Per-option conditional error upper bound for `D_{12}` |
| `Papers/arxiv_2511_17718/SyncJointBound.lean` | Threshold change-of-measure optimization and Theorem 1 (`exists_syncAvgGEP12_le`, `exists_syncGEP12_le`) |
| `Papers/arxiv_2511_17718/SyncSingleBound.lean` | Single-user sub-decoder `D_1` (`subDecoder1Rule`), `syncSingleLikelihood`, and Theorem 2 (`exists_syncAvgGEP1_le`, `exists_syncGEP1_le`) |
| `Papers/arxiv_2511_17718/AsyncModel.lean` | Staggered asynchronous transmission model (`Figure1.eps` / Fig. 1, length `N * L + T₂`, `asyncUser1Seq`, `asyncUser2Seq`, `asyncBlockChannel`, `asyncSubsetOutPMF`, `asyncGEP_D`, `asyncAvgGEP_D`) |
| `Papers/arxiv_2511_17718/AsyncRules.lean` | Subset decoder `D_D` (`subDecoderDRule`), `asyncLikelihood`, `rcuAsyncProb`, and `asyncBoundGrouped` / `asyncBound` |
| `Papers/arxiv_2511_17718/AsyncEnsemble.lean` | Asynchronous multi-codebook ensemble averaging over the `2L` slots |
| `Papers/arxiv_2511_17718/AsyncCases.lean` | Subset-split error-event decomposition and RCU / miss / collision bounds for `D_D` |
| `Papers/arxiv_2511_17718/AsyncBound.lean` | Threshold optimization and Theorem 4 (`exists_asyncAvgGEP_D_le`, `exists_asyncGEP_D_le`) |
| `Papers/arxiv_2511_17718/Sharpness.lean` | Combined synchronous receiver achievability (`exists_syncAvgGEP_combine_le`, `exists_syncGEP_combine_le`) and non-degenerate witnesses (`syncNonDegenerateWitness`, `asyncNonDegenerateWitness`, `tempIDCollisionProb_bool_two`) |
| `Papers/arxiv_2511_17718/SyncSingleErrata.lean` | Universal counterexamples for literal Theorem 2 (`syncSingleLiteralCapBound_counterexample`, `syncSingleLiteralStrictBound_counterexample`, `syncSingleLiteralPaperBound_counterexample`) |
| `Papers/arxiv_2511_17718/SyncJointErrata.lean` | Universal counterexamples for literal Theorem 1 (`syncJointLiteralCapBound_counterexample`, `syncJointLiteralStrictBound_counterexample`, `syncJointLiteralPaperBound_counterexample`) |
| `Papers/arxiv_2511_17718/AsyncErrata.lean` | Universal counterexamples for literal Theorem 4 (`asyncLiteralCapBound_counterexample`, `asyncLiteralStrictBound_counterexample`, `asyncLiteralPaperBound_counterexample`) |

---

## Correspondence with Paper Claims

- **Section I (Introduction, lines 64–71) & Section V (Conclusion, lines 315–316)**: Prose-only overview and summary sections without formal definitions, theorem statements, or simulation plots.
- **Section II (Model & Definitions, Eqs. (1)–(5), (13)–(15))**: `DecoderDecision`, `RegionPartition`, `RegionPartition.IsOpSplit`, `CodeEnsemble`, `SyncCodebook`, `syncGEP`, `syncGEP12`, `syncGEP1`, and averaged counterparts in `Defs.lean`.
- **Theorem 1 (Section II-A, Eqs. (6)–(12) & Appendix A)**: `pmfExpect_syncAvgGEP12_le`, `exists_syncAvgGEP12_le`, `exists_syncGEP12_le` (with grouped versions `*_le_grouped`) in `SyncJointBound.lean`; literal discrepancy counterexamples in `SyncJointErrata.lean`.
- **Theorem 2 (Section II-B, Eqs. (16)–(19) & Appendix B)**: `pmfExpect_syncAvgGEP1_le`, `exists_syncAvgGEP1_le`, `exists_syncGEP1_le` (with grouped versions) in `SyncSingleBound.lean`; literal discrepancy counterexamples in `SyncSingleErrata.lean`.
- **Theorem 3 (Section II-C, Eq. (20))**: `combineSubDecoders`, `syncGEP_combine_le_add`, `syncGEP_le_sup_opSplit`, and `syncAvgGEP_le_sup_opSplit` in `ReceiverSynthesis.lean`, composed with Theorems 1–2 in `exists_syncAvgGEP_combine_le` / `exists_syncGEP_combine_le` (`Sharpness.lean`).
- **Section III & Theorem 4 (Fig. 1, Eqs. (21)–(27) & Appendix C)**: staggered frame model (`AsyncModel.lean`), `subDecoderDRule` (`AsyncRules.lean`), `pmfExpect_asyncAvgGEP_D_le`, `exists_asyncAvgGEP_D_le`, `exists_asyncGEP_D_le` (`AsyncBound.lean`); literal discrepancy counterexamples in `AsyncErrata.lean`.
- **Section IV (Eq. (28), line 309, Temporary User ID Collision)**: `tempIDAssignPMF`, `tempIDCollisionProb`, `tempIDCollisionProb_le`, `tempIDCollisionProb_two` in `ReceiverSynthesis.lean` and `tempIDCollisionProb_bool_two` in `Sharpness.lean`.

---

## Source & Attribution

- **Title**: *Unified Error Analysis for Synchronous and Asynchronous Two-User Random Access*
- **Authors / Creators**: Nazanin Mirhosseini, Jie Luo
- **Copyright**: Copyright © 2025 Nazanin Mirhosseini, Jie Luo (retained under CC BY 4.0).
- **Source**: [`https://arxiv.org/abs/2511.17718`](https://arxiv.org/abs/2511.17718) (`arXiv:2511.17718v2`, submitted 2025-11-26, updated 2025-12-01)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) (legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided "as-is" without warranties of any kind under Section 5 of CC BY 4.0 ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation derived from the `arXiv:2511.17718v2` LaTeX source (`ISIT2026_Arxiv_Version.tex`). Mathematical definitions, theorem statements, and proofs were translated and proved in Lean 4, including the theorem-statement repairs and counterexamples documented in [Formalization Notes](#formalization-notes).
- **Non-Endorsement Notice**: No endorsement of this formalization or adaptation by the original authors is implied.

## Formalization Notes

This note logs statement discrepancies (Sections 1–2) and minor LaTeX notation typos (Section 3) between the literal TeX formulas in `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`) and the mathematically sound statements proved in Lean 4 under `Papers.arxiv_2511_17718`.

Every discrepancy in Sections 1–2 below is refuted by universal, genuine-carrier counterexamples on deterministic `Unit`-output discrete channels (`DiscreteChannel (Unit × Unit) Unit`) holding over **all** codebooks `C` and **all** decoder rules `dec`, and is paired with its sharp repair and full downstream formalization of Theorems 1–4 and combined receiver synthesis.

---

### 1. Strict `>` vs. Non-Strict `≥` in RCU Tail Probabilities (Theorems 1, 2, 4)

- **Locations (`arXiv:2511.17718v2`, `ISIT2026_Arxiv_Version.tex`)**:
  - **Theorem 1**: lines 127, 129, 131 (`P_{\tilde{g}}(...) > P_g(...)` inside the RCU tail probability for cases `{1}`, `{2}`, `∅`).
  - **Theorem 2**: line 180 (`P_{\tilde{g}}(Y^{(N)}) > P_g(Y^{(N)})`).
  - **Theorem 4**: lines 274–275 (`P_{\tilde{g}_U}(Y_D^{(NL+T_2)}) > P_{g_U}(Y_D^{(NL+T_2)})`).
  - **Appendices A, B, and C**: **Appendix A** lines 486 and 492 (Cases `{1}` and `{2}` RCU bounds) also write strict `>`, whereas lines 368, 389, 428, and 430 use non-strict `≥`; **Appendix B** line 615 writes strict `>` (vs. `≥` in the error event definition on line 580); **Appendix C** lines 690, 736, and 739–740 write strict `>`.
- **Why the literal statement fails**: In random-coding union (RCU) bounds for ML/MAP-style threshold or argmax decoders, a tie in generalized likelihood (`\ell_{\tilde{g}} = \ell_g`) can resolve to the wrong message or coding option. If the RCU tail probability only integrates over strict superiority `\ell_{\tilde{g}} > \ell_g`, equal-likelihood candidates contribute `0` to the upper bound even when the channel cannot distinguish two rate-`0` messages/options.
- **Formalized counterexamples (cap `1`, strict `>` RCU)**:
  - `Papers.arxiv_2511_17718.syncJointLiteralStrictBound_counterexample` (`SyncJointErrata.lean`): `syncJointLiteralStrictBound = 0 < 1 / 2 ≤ syncAvgGEP12` for all codebooks `C` and all decoders `dec` (`N = 1`, `G₁ = Fin 2`, `G₂ = Unit`, `Unit`-output channel, uniform prior).
  - `Papers.arxiv_2511_17718.syncSingleLiteralStrictBound_counterexample` (`SyncSingleErrata.lean`): `syncSingleLiteralStrictBound = 0 < 1 / 2 ≤ syncAvgGEP1` for all codebooks `C` and all decoders `dec`.
  - `Papers.arxiv_2511_17718.asyncLiteralStrictBound_counterexample` (`AsyncErrata.lean`): `asyncLiteralStrictBound = 0 < 1 / 2 ≤ asyncAvgGEP_D` for all asynchronous multi-codebooks `C` and all decoders `dec` (`L = 1`, `T₂ = 0`, `N = 1`, `D = {.inl 0}`).
- **Repair**: Use non-strict `≥` (`\ell_g ≤ \ell_{\tilde{g}}`) inside the RCU tail probabilities (`rcuJointProbOne`, `rcuJointProbTwo`, `rcuJointProbEmpty`, `rcuSingleProbEmpty`, `rcuAsyncProb`), matching Appendix A (lines 368, 389, 428, 430).

---

### 2. Union-Bound Truncation Cap `1 / |R|` vs. `1` (Theorems 1, 2, 4)

- **Locations (`arXiv:2511.17718v2`, `ISIT2026_Arxiv_Version.tex`)**:
  - **Theorem 1**: lines 126, 128, 130 (`min{1/|R_{12g_1}|, ...}`, `min{1/|R_{12g_2}|, ...}`, `min{1/|R_{12}|, ...}`).
  - **Theorem 2**: line 179 (`min{1/|R_1|, ...}`).
  - **Theorem 4**: line 273 (`min{1/|R_{D_{g_S}}|, ...}`).
  - **Appendices A, B, C**: lines 429, 485, 491 (App. A), line 614 (App. B), line 738 (App. C).
- **Why the literal statement fails**: In the proof, the expectation over a coding region first satisfies a grouped bound with `min{1, ∑_{g̃ ∈ R} ...}`. Moving `∑_{g̃ ∈ R}` outside `min{1, ...}` gives the valid upper bound `min{1, ∑ a_{g̃}} ≤ ∑ min{1, a_{g̃}}` (`min_one_sum_le_sum_min_one`). The reverse inequality `min{1, ∑ a_{g̃}} ≤ ∑ min{1/|R|, a_{g̃}}` only holds as a lower bound (`sum_min_inv_card_le_min_one_sum`): when `|R| ≥ 2` and one coding option `g₀` dominates the prior weight while having nonzero conditional error (`rate g₀ > 0`), capping each summand by `1 / |R|` forces the entire sum over options `g̃` whose likelihood matches or exceeds `g₀` to underestimate the true error probability of `g₀`.
- **Formalized counterexamples (non-strict `≥` RCU, `1 / |R|` cap)**:
  - `Papers.arxiv_2511_17718.syncJointLiteralCapBound_counterexample` (`SyncJointErrata.lean`): `syncJointLiteralCapBound ≤ 23 / 27 < 29 / 32 ≤ syncAvgGEP12` for all `C` and `dec` (`N = 1`, `G₁ = G₂ = Fin 3`, `msgCount 0 = 16`, `rate 0 = 4`, `w (0,0) = 29/30`).
  - `Papers.arxiv_2511_17718.syncSingleLiteralCapBound_counterexample` (`SyncSingleErrata.lean`): `syncSingleLiteralCapBound = 7 / 15 < 3 / 5 ≤ syncAvgGEP1` for all `C` and `dec` (`N = 1`, `G₁ = Fin 3`, `G₂ = Unit`, `msgCount 0 = 2`, `rate 0 = 1`, `w (0, ()) = 4/5`).
  - `Papers.arxiv_2511_17718.asyncLiteralCapBound_counterexample` (`AsyncErrata.lean`): `asyncLiteralCapBound = 7 / 15 < 3 / 5 ≤ asyncAvgGEP_D` for all `C` and `dec` (`L = 1`, `T₂ = 0`, `N = 1`, `D = {.inl 0}`, `G₁ = Fin 3`, `G₂ = Unit`).
- **Combined literal paper bounds**: Refuted via both mechanisms in `syncJointLiteralPaperBound_counterexample`, `syncSingleLiteralPaperBound_counterexample`, and `asyncLiteralPaperBound_counterexample`.
- **Repair**: Formalize both the sharper grouped bounds `syncJointBoundGrouped`, `syncSingleBoundGrouped`, `asyncBoundGrouped` (retaining `min{1, ∑_{g̃} ...}`) and the valid per-option pairwise bounds `syncJointBound`, `syncSingleBound`, `asyncBound` (using `min 1 ...` when moving the sum outside `min`).

---

### 3. Minor LaTeX Notation Typos

The following syntactic typos in `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`) do not affect mathematical meaning once read in context, and are resolved accordingly in the formalization:

- **Theorem 2 and Appendix B**:
  - In `S_{\{1\}}^{(D_1)}` (`line 570`), the constraint writes `\tilde{g} \in \widehat{R}_1 \cup R_{1c}`, whereas Theorem 2 (`line 174`), `P_{c_{\{1\}}}^{(D_1)}` (`line 594`), `P_{m_{\{1\}}}^{(D_1)}` (`line 597`), and the Case `{1}` collision/miss-detection bound in Appendix B (`line 634`) use `R_{1c}` (`P₁.collision`, matching `SyncSingleBound.lean` and `SyncSingleErrata.lean`).
  - Line `608` swaps `R_1` and `R_{1c}` on `P_{m_{\{1\}}}^{(D_1)}` / `P_{c_{\{1\}}}^{(D_1)}` and writes lowercase `p(g)` (cf. `lines 591–597` and `line 633`); line `604` cites Theorem 2 instead of the `GEP_1` definition equation (Eq. (15), `line 165`); and line `175` reuses the equation label from Theorem 1 (Eq. (6)).
  - Line `179` writes `2^{N r_{\tilde{g}}}` where `2^{N r_{\tilde{g}_1}}` is meant (cf. `line 614`), and line `622` writes `P_{\tilde{g}_1}(Y^{(N)} | g_2)` (with `line 628` `\tilde{g} = [\tilde{g}_1, g_2]^\top`) where the marginalized law `P_{\tilde{g}}(Y^{(N)})` of Theorem 2 (`line 185`) and `\gamma_{\{\}}^*` (`line 626`) is meant.
- **Appendix A**: Line `342` writes `\tilde{g} \in R_c` as shorthand for `\widehat{R}_{12} \cup R_{12c}` (`lines 330–340`); line `401` writes `\tilde{g} \in R` where `\tilde{g} \in R_{12}` is meant (`line 388`); line `408` misplaces the superscript in `P_{i_{\{1\}}}(g)^{(D_{12})}`; lines `438–439` omit `\widehat{R}_{12}` (cf. `lines 436–437` and `455–456`, formalized as `P₁₂.margin ∪ P₁₂.collision`); and line `488` writes `R_{{12}_{g_1}}` instead of `\mathcal{R}_{{12}_{g_1}}` (`lines 146, 485`).
- **Theorem 4 and Appendix C**: Line `268` has an unmatched closing parenthesis `)` (`B_{mcD}(\tilde{g}_U, g_U))`) and line `269` reuses the equation label from Theorem 1 (Eq. (6)); line `275` writes `\mathbf{X}_D` without `^{(N)}` in the conditioning bar; lines `291` and `747` write `\tilde{g}_S \in R_D` where `\tilde{g}_U \in R_D` is meant (`lines 266–267, 735, 738`); line `745` omits `, g_{U \setminus D}` (`lines 277, 282, 287, 660`); line `771` writes `Y^{NL+T_2}` without parentheses around the exponent; and line `785` omits the filter `\tilde{g}_S = g_S` present on `lines 267, 753, 759, 763`.
