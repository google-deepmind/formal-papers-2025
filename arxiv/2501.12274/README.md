# Formalization of `arXiv:2501.12274v2`: Making It to First: The Random Access Problem in DNA Storage

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Boruchovsky, Elishco, Gabrys, Gruica, Tamo, and Yaakobi, *"Making It to First: The Random Access Problem in DNA Storage"* (`arXiv:2501.12274v2`, compiled `main.tex`).

## Scope

- **Scope**: Formalizes all compiled definitions, constructions, claims, lemmas, propositions, theorems, corollaries, and graph recovery-set figures (Figures 2 and 3) from Sections 2–4 and Appendix A of `arXiv:2501.12274v2`, together with concrete counterexamples and adjusted formulations for five minor statement/display discrepancies logged in [Formalization Notes](#formalization-notes) (plus numerical cross-checks of the paper's quantitative bounds and plot targets). Section 5 consists solely of prose summary and open problems.
- **Notation note on Theorem 2 (`main.tex:663`)**: The source writes "$2^t + 1$ integers $j_0 = 0, j_1 = 1, j_2, \dots, j_{2^t+1} \le q - 2$" while indexing sums by $0 \le i_1 \le \dots \le i_{k-1} \le 2^t$; `exists_boseChowla_two_pow` formalizes the stated $2^t + 1$-element $B_{k-1}$ set (`S.card = 2 ^ t + 1`).

## Formalization Notes

Five minor discrepancies in `main.tex` (`arXiv:2501.12274v2`) are
documented below together with explicit counterexamples, non-vacuity witnesses,
and adjusted formulations:
1. Lemma 4 (`main.tex:673`) gives $t = 0$ ($q = 1$) at $k = 2, x = 2$; repaired with $\max\{1, \lceil \log_2(x\binom{k}{2}-1) \rceil\}$.
2. Corollary 2 (`main.tex:784`) omits $\lim_{x \to \infty}$ and fails at $G_3(500, 417)$; repaired asymptotically.
3. The Lemma 3 proof display (`main.tex:375`) omits the denominator $(x-a_i)(x-a_j)(2x-a_i-a_j)$, while Lemma 3 itself holds.
4. Substituting $k = 4, \alpha = 0.95$ into Theorem 3 (`main.tex:1071`) yields $\approx 0.86375429 \cdot 4 > 0.86375 \cdot 4$ (rounded to $0.863755 \cdot 4$ for a strict upper bound).
5. Appendix A (`main.tex:1708`) writes $1 + \alpha^2$ in place of $(1 + \alpha)^2$ in the limiting remainder denominator.

All references below are to `main.tex` (`arXiv:2501.12274v2`).
All counterexamples, disproofs, non-vacuity witnesses, and amended results are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All
amended statements and all downstream results in the paper hold and are formalized in full.

1. **Lemma 4 (`main.tex:673`, `arXiv:2501.12274v2`) — Exponent $t$ for $k = 2, x \le 2$**
   - **Compiled statement**: Lemma 4 takes $q = 2^{tk}$ with
     $t = \lceil \log_2(x\binom{k}{2} - 1) \rceil$.
   - **Note**: For $k = 2$ and $x = 2$, $x\binom{k}{2} - 1 = 1$, so
     $t = \lceil \log_2 1 \rceil = 0$ and $q = 2^{0 \cdot 2} = 1$, which is not a prime power and
     cannot be the cardinality of any finite field (and for $k = 2, x = 1$, $x\binom{k}{2} - 1 = 0$,
     where $\log_2 0$ is undefined as a real logarithm).
   - **Formalization & counterexample**:
     - Disproofs: `Papers.arxiv_2501_12274.disproof_literal_lemma4_ceil_eq_zero`,
       `Papers.arxiv_2501_12274.disproof_literal_lemma4_no_field`, and
       `Papers.arxiv_2501_12274.disproof_literal_lemma4_k2_x1`
       (`Papers/arxiv_2501_12274/ErrataDisproofs.lean`).
     - Non-vacuity witness & adjusted formulation: enforcing $1 \le t$, i.e.
       $t = \max\{1, \lceil \log_2(x\binom{k}{2} - 1) \rceil\}$ (`Nat.clog 2 (x * k.choose 2 - 1)`),
       gives $t = 1$, $q = 4$, and a verified recovery-complete $G_2(2, 1)$ matrix over
       $\mathbb{F}_4$ in `Papers.arxiv_2501_12274.exists_recoveryComplete_g2Rep_2_1`, with the
       general amended Lemma 4 proved in
       `Papers.arxiv_2501_12274.exists_gkRepMatrix_isRecoveryComplete`,
       `Papers.arxiv_2501_12274.exists_gkRepMatrix_isRecoveryComplete_clog`,
       `Papers.arxiv_2501_12274.exists_gkMatrix_isRecoveryComplete_clog`, and
       `Papers.arxiv_2501_12274.exists_gkMatrix_construction1_clog`
       (`Papers/arxiv_2501_12274/GkConstruction.lean`). For all $3 \le x\binom{k}{2}$, the
       unmodified exponent $t = \lceil \log_2(x\binom{k}{2} - 1) \rceil$ already satisfies $1 \le t$
       and is verified directly in
       `Papers.arxiv_2501_12274.exists_gkMatrix_isRecoveryComplete_literal` and
       `Papers.arxiv_2501_12274.exists_gkMatrix_isRecoveryComplete_ceil_logb`.

2. **Corollary 2 (`main.tex:784`, `arXiv:2501.12274v2`) — Missing $\lim_{x \to \infty}$**
   - **Compiled statement**: Corollary 2 writes literally
     "$T_{\max}(G_3({x,0.834x})) \leq 2.645 = 0.881\overline{66}\cdot 3$."
   - **Note**: Unlike Lemma 5 (`main.tex:778`), the corollary omits
     $\lim_{x \to \infty}$. For finite $x = 500$ (so $y = 0.834 x = 417 \in \mathbb{N}$), the exact
     closed-form expectation is
     $T_{\max}(G_3(500, 417)) = 102857715764093 / 38886747073031 \approx 2.64505837 > 2.645$.
     (In addition, $0.881\overline{66}$ represents the repeating decimal $0.881\overline{6} = 529 / 600$.)
   - **Formalization & counterexample**:
     - Disproofs: `Papers.arxiv_2501_12274.disproof_literal_corollary2_toReal` and
       `Papers.arxiv_2501_12274.disproof_literal_corollary2`
       (`Papers/arxiv_2501_12274/ErrataDisproofs.lean`).
     - Non-vacuity witness: `Papers.arxiv_2501_12274.exists_recoveryComplete_g3Rep_500_417`
       constructs an explicit recovery-complete $G_3(500, 417)$ matrix over a binary extension
       field satisfying $417 = 0.834 \cdot 500$ and $\mathrm{ENNReal.ofReal}\ 2.645 < T_{\max}$.
     - Adjusted formulation: `Papers.arxiv_2501_12274.eventually_toReal_TmaxMatrix_g3Rep_0834_lt`,
       `Papers.arxiv_2501_12274.tendsto_g3Rep_0834_lt`,
       `Papers.arxiv_2501_12274.toReal_TmaxMatrix_g3Rep_1000_834_lt`,
       `Papers.arxiv_2501_12274.TAsymp_three_le`, and
       `Papers.arxiv_2501_12274.two_point_six_four_five_eq`
       (`Papers/arxiv_2501_12274/ThreeStrands.lean`).

3. **Lemma 3 proof equality (`main.tex:375`, `arXiv:2501.12274v2`) — Omitted denominator**
   - **Compiled proof step**: In the proof of Lemma 3, the difference
     is written as
     $T_{\max}(G') - T_{\max}(G) = \frac{2a_i + 2a_j}{2x - a_i - a_j} - \frac{a_i}{x - a_i} - \frac{a_j}{x - a_j} = x(-a_i^2 - a_j^2 + 2a_i a_j)$.
   - **Note**: The right-hand side omits the positive denominator
     $(x - a_i)(x - a_j)(2x - a_i - a_j)$. Notice that Lemma 3 itself ($T_{\max}(G') < T_{\max}(G)$)
     remains true because the sign is determined by the numerator $-x(a_i - a_j)^2 < 0$.
   - **Formalization & counterexample**:
     - Algebraic and $\mathbb{F}_3$-matrix counterexamples:
       `Papers.arxiv_2501_12274.disproof_literal_lemma3_proof_algebra`,
       `Papers.arxiv_2501_12274.disproof_literal_lemma3_proof_algebra_nat`, and
       `Papers.arxiv_2501_12274.disproof_literal_lemma3_proof_matrix` (using explicit rank-2
       matrices `lemma3CounterexampleG` and `lemma3CounterexampleG'` over $\mathbb{Z}/3\mathbb{Z}$,
       for which $T_{\max}(G') - T_{\max}(G) = -1/10 \neq -3$), together with the repaired
       identity `Papers.arxiv_2501_12274.lemma3_diff_identity_repaired`
       (`Papers/arxiv_2501_12274/ErrataDisproofs.lean`) and Lemma 3 itself in
       `Papers.arxiv_2501_12274.exists_equal_slopeCount`
       (`Papers/arxiv_2501_12274/TwoStrandsOpt.lean`).

4. **Theorem 3 evaluation at $k = 4, \alpha = 0.95$ (`main.tex:1071`, `arXiv:2501.12274v2`) — Truncated bound**
   - **Compiled text**: "Setting $k=4$ and $\alpha=0.95$ ... in Theorem 3
     gives the upper bound $T(4) \leq 0.86375 \cdot 4$."
   - **Note**: Evaluating `generalStrandBound 4` at $p = 1/(4 \cdot 0.95 + 6)$,
     $P = 0.95/(4 \cdot 0.95 + 6)$ gives the exact rational number
     $3488809425292504 / 1009780636282061 \approx 0.8637542898 \cdot 4$, which strictly exceeds
     $0.86375 \cdot 4$; thus $0.86375$ is a 5-decimal truncation rather than a strict upper bound
     for the formula output at $\alpha = 0.95$.
   - **Formalization & repair**:
     - Discrepancy & proximity proofs:
       `Papers.arxiv_2501_12274.four_mul_086375_lt_generalStrandBound_four_095` and
       `Papers.arxiv_2501_12274.abs_generalStrandBound_four_095_sub_lt`
       (`Papers/arxiv_2501_12274/GeneralStrands.lean`), and
       `Papers.arxiv_2501_12274.disproof_literal_theorem3_k4_alpha095`
       (`Papers/arxiv_2501_12274/ErrataDisproofs.lean`).
     - Sharp valid bound: `Papers.arxiv_2501_12274.generalStrandBound_four_095_lt` and
       `Papers.arxiv_2501_12274.TAsymp_four_le_0863755` establish $T(4) \le 0.863755 \cdot 4$
       (`Papers/arxiv_2501_12274/GeneralStrands.lean`).

5. **Appendix A limiting denominator (`main.tex:1708`, `arXiv:2501.12274v2`) — $(1 + \alpha^2)$ vs. $(1 + \alpha)^2$**
   - **Compiled proof step**: The concluding line of Appendix A writes the limiting remainder term
     as $\frac{2\alpha^2(9 + 7\alpha)}{9(1 + \alpha^2)(3 + 2\alpha)^2}$.
   - **Note**: Because $(3x + 3\alpha x - 1)(3x + 3\alpha x - 2) \sim 9(1 + \alpha)^2 x^2$, the
     denominator factor is $9(1 + \alpha)^2(3 + 2\alpha)^2$, as correctly stated in Lemma 5
     (`main.tex:778`). At $\alpha = 1$, the two expressions differ ($16/225 \neq 8/225$).
   - **Formalization & repair**:
     - Disproofs: `Papers.arxiv_2501_12274.disproof_literal_appendixA_limit_typo` and
       `Papers.arxiv_2501_12274.disproof_literal_appendixA_vs_blllrs`
       (`Papers/arxiv_2501_12274/ErrataDisproofs.lean`).
     - True asymptotic convergence: `Papers.arxiv_2501_12274.tendsto_toReal_TmaxMatrix_g3Rep` and
       `Papers.arxiv_2501_12274.exists_g3Rep_tendsto_lemma5`
       (`Papers/arxiv_2501_12274/ThreeStrands.lean`).

## Source & Attribution

- **Title**: *Making It to First: The Random Access Problem in DNA Storage*
- **Author(s)**: Avital Boruchovsky, Ohad Elishco, Ryan Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi
- **Copyright**: Copyright © 2026 Avital Boruchovsky, Ohad Elishco, Ryan Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12274 (`arXiv:2501.12274v2`); DOI: https://doi.org/10.1109/tit.2026.3699871; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture & Result Map

### Shared Mathematical Infrastructure (`PaperLib`)

- `PaperLib.Combinatorics.Additive.BoseChowlaExtra` (`PaperLib/Combinatorics/Additive/BoseChowlaExtra.lean`): Modular Bose–Chowla theorem (`FiniteField.exists_boseChowla_finset`, `ZMod.exists_boseChowla_finset_of_isPrimePow`, `ZMod.exists_boseChowla_finset_two_pow`) and signed-sum avoidance for $B_h[1]$ sets containing $0$ (`Set.IsAddSidonOfOrder.sum_signed_ne_zero`), built on `PaperLib.Combinatorics.Additive.HigherSidon`.
- `PaperLib.Probability.CoveringHittingTimes.MonotoneFamily` (`PaperLib/Probability/CoveringHittingTimes/MonotoneFamily.lean`): Hitting times of upward-closed set families under i.i.d. uniform sampling on finite state spaces (`MeasureTheory.familyHittingTime`, `MeasureTheory.iidUniformMeasure`, `MeasureTheory.toReal_lintegral_familyHittingTime_eq_one_add_sum_nonRecovery`, `MeasureTheory.toReal_lintegral_familyHittingTime_eq_harmonic_sub_sum_recovery`), built on `PaperLib.Probability.CoveringHittingTimes.MeanHitting`.

### Paper Modules (`Papers/arxiv_2501_12274/`)

| Module | Paper Section / Results | Main Lean Declarations (`Papers.arxiv_2501_12274.*`) |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 2: Problems 1 & 2, Remark 1 | `recoveryFamilyMatrix`, `alphaCount`, `betaCount`, `tauMatrix`, `tauExpMatrix`, `TmaxMatrix`, `Tqn`, `Tq`, `TAsymp`, `recoveryFamilyPG`, `tauDist`, `tauExpDist`, `TmaxDist`, `Tbar`, `TmaxMatrix_colScale`, `TmaxMatrix_ne_top_of_rank_eq` |
| `HittingFormula.lean` | Sec. 2: Lemma 1, $I_k$ baseline, Example 1 | `toReal_tauExpMatrix_eq_harmonic_sub_sum_alpha`, `toReal_tauExpMatrix_eq_one_add_sum_beta`, `TmaxMatrix_one`, `Tqn_self_eq`, `example1Matrix`, `TmaxMatrix_example1Matrix`, `Tqn_five_two_lt_two` |
| `MatrixReductions.lean` | Sec. 2: field invariance, zero removal, column replication | `isPrimePow_atTop_neBot`, `Tqn_eq_TqnField`, `Tbar_eq_TbarField`, `nonzeroSubmatrix`, `TmaxMatrix_nonzeroSubmatrix_le`, `replicateCols`, `TmaxMatrix_replicateCols`, `TqnField_mul_le_TmaxMatrix` |
| `ProblemBridge.lean` | Sec. 2: Problems 1 & 2 equivalence, $T(k)$ bridge | `TbarField_le_TmaxMatrix`, `TbarField_le_Tq`, `Tq_le_TmaxDist`, `Tq_eq_Tbar`, `Tq_eq_TbarField`, `Tq_le_TmaxMatrix_of_rank_eq`, `TAsymp_le_of_forall_exists` |
| `TwoStrands.lean` | Sec. 3: Notation 1, Claim 1 (Eq. (3)) | `projE0`, `projE1`, `projSlope`, `x1Count`, `x2Count`, `slopeCount`, `toReal_tauExpMatrix_zero_eq`, `toReal_tauExpMatrix_one_eq`, `tauExpDist_zero_eq_ennreal`, `tauExpDist_one_eq_ennreal` |
| `TwoStrandsOpt.lean` | Sec. 3: Lemmas 2–3, Eq. (5), Theorem 1, Corollary 1 | `exists_balance_x1_x2`, `exists_equal_slopeCount`, `toReal_TmaxMatrix_symmetric`, `twoStrandOptVal`, `TbarField_two_eq`, `Tq_two_eq`, `tendsto_twoStrandOptVal`, `TAsymp_two_eq`, `abs_twoStrandAsymp_sub_lt` |
| `RecoveryComplete.lean` | Sec. 4 & 4.1: Definition 1, Claim 2 ($G_3(x)$) | `weightTwoColSet`, `IsRecoveryComplete`, `isRecoveryComplete_append_single`, `g3Matrix`, `isRecoveryComplete_g3Matrix` |
| `GkConstruction.lean` | Sec. 4.1: Construction 1, Theorem 2, amended Lemma 4, $G_k(x, y)$ | `PairIdx`, `gkColEquiv`, `gkRepMatrix`, `gkMatrix`, `rank_gkRepMatrix_of_pos`, `isRecoveryComplete_gkRepMatrix`, `exists_boseChowla_two_pow`, `exists_gkRepMatrix_isRecoveryComplete`, `exists_gkRepMatrix_isRecoveryComplete_clog`, `exists_gkMatrix_isRecoveryComplete_clog`, `exists_gkMatrix_isRecoveryComplete_literal`, `exists_gkMatrix_construction1_clog` |
| `RecoveryGraph.lean` | Sec. 4.2: Claim 3, Figures 2 & 3 | `colSubsetGraph`, `hasVertexInSubset`, `hasDoubleEdge`, `HasRecoveryCycle`, `mem_recoveryFamilyMatrix_gkRepMatrix_iff`, `figK3_case1`–`figK3_case6`, `figK4_case1`–`figK4_case6` |
| `ThreeStrands.lean` | Sec. 4.2.1 & Appendix A: Lemma 5, `[BLLLRS25]` limit, amended Corollary 2 | `betaCount_g3Rep`, `toReal_TmaxMatrix_g3Rep`, `toReal_TmaxMatrix_g3Rep_appendixA`, `threeStrandBLLLRS`, `threeStrandLemma5Bound`, `threeStrandBLLLRS_eq_lemma5Bound`, `exists_g3Rep_tendsto_lemma5`, `TAsymp_three_le`, `tendsto_g3Rep_0834_lt` |
| `FourStrands.lean` | Sec. 4.2.2: Lemma 6, exact $G_4(x,y)$, Proposition 1 | `betaCount_g4Rep`, `alphaCount_g4Rep_one`–`alphaCount_g4Rep_of_three_mul_add_one_le`, `sum_Ico_choose_sub_div_choose`, `toReal_tauExpMatrix_g4Rep`, `toReal_TmaxMatrix_g4Rep`, `TmaxMatrix_g4Rep_witness_lt`, `TAsymp_four_le` |
| `GeneralTreeBound.lean` | Sec. 4.2.3 (Part 1): Observation 1, Theorem 3 tree bound at finite $(x, y)$ | `caseIExp`, `caseIIU`, `caseIIExp`, `generalStrandBound`, `tsum_choose_add_pow`, `tsum_caseIExp_eq`, `tsum_caseIIExp_eq`, `toReal_tauExpMatrix_gkRep_le_generalStrandBound_add`, `toReal_TmaxMatrix_gkRep_le_generalStrandBound_add` |
| `GeneralStrands.lean` | Sec. 4.2.3 (Part 2): Theorem 3, $k=4, \alpha=0.95$, Corollary 3 | `one_le_generalStrandBound`, `continuousOn_generalStrandBound`, `TAsymp_le_generalStrandBound`, `TAsymp_le_iInf_generalStrandBound`, `TAsymp_four_le_0863755`, `symGeneralStrandBound`, `generalStrandBound_sym_eq`, `TAsymp_le_symGeneralStrandBound`, `tendsto_symGeneralStrandBound_div`, `liminf_toReal_TAsymp_div_le`, `liminf_TAsymp_div_le` |
| `ErrataDisproofs.lean` | Counterexamples, non-vacuity witnesses, and amended identities ([Formalization Notes](#formalization-notes)) | `disproof_literal_lemma4_ceil_eq_zero`, `disproof_literal_lemma4_no_field`, `disproof_literal_lemma4_k2_x1`, `exists_gkMatrix_isRecoveryComplete_ceil_logb`, `exists_recoveryComplete_g2Rep_2_1`, `disproof_literal_corollary2`, `exists_recoveryComplete_g3Rep_500_417`, `lemma3_diff_identity_repaired`, `disproof_literal_lemma3_proof_matrix`, `disproof_literal_theorem3_k4_alpha095`, `disproof_literal_appendixA_limit_typo` |

## Verification

On the frozen repository commit, run:
```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2501_12274.Defs \
  Papers.arxiv_2501_12274.HittingFormula \
  Papers.arxiv_2501_12274.MatrixReductions \
  Papers.arxiv_2501_12274.ProblemBridge \
  Papers.arxiv_2501_12274.TwoStrands \
  Papers.arxiv_2501_12274.TwoStrandsOpt \
  Papers.arxiv_2501_12274.RecoveryComplete \
  Papers.arxiv_2501_12274.GkConstruction \
  Papers.arxiv_2501_12274.RecoveryGraph \
  Papers.arxiv_2501_12274.ThreeStrands \
  Papers.arxiv_2501_12274.FourStrands \
  Papers.arxiv_2501_12274.GeneralTreeBound \
  Papers.arxiv_2501_12274.GeneralStrands \
  Papers.arxiv_2501_12274.ErrataDisproofs
lake exe module-system \
  Papers.arxiv_2501_12274.Defs \
  Papers.arxiv_2501_12274.HittingFormula \
  Papers.arxiv_2501_12274.MatrixReductions \
  Papers.arxiv_2501_12274.ProblemBridge \
  Papers.arxiv_2501_12274.TwoStrands \
  Papers.arxiv_2501_12274.TwoStrandsOpt \
  Papers.arxiv_2501_12274.RecoveryComplete \
  Papers.arxiv_2501_12274.GkConstruction \
  Papers.arxiv_2501_12274.RecoveryGraph \
  Papers.arxiv_2501_12274.ThreeStrands \
  Papers.arxiv_2501_12274.FourStrands \
  Papers.arxiv_2501_12274.GeneralTreeBound \
  Papers.arxiv_2501_12274.GeneralStrands \
  Papers.arxiv_2501_12274.ErrataDisproofs
lake exe axioms \
  --module Papers.arxiv_2501_12274.Defs \
  --module Papers.arxiv_2501_12274.HittingFormula \
  --module Papers.arxiv_2501_12274.MatrixReductions \
  --module Papers.arxiv_2501_12274.ProblemBridge \
  --module Papers.arxiv_2501_12274.TwoStrands \
  --module Papers.arxiv_2501_12274.TwoStrandsOpt \
  --module Papers.arxiv_2501_12274.RecoveryComplete \
  --module Papers.arxiv_2501_12274.GkConstruction \
  --module Papers.arxiv_2501_12274.RecoveryGraph \
  --module Papers.arxiv_2501_12274.ThreeStrands \
  --module Papers.arxiv_2501_12274.FourStrands \
  --module Papers.arxiv_2501_12274.GeneralTreeBound \
  --module Papers.arxiv_2501_12274.GeneralStrands \
  --module Papers.arxiv_2501_12274.ErrataDisproofs
```
