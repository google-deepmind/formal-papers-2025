# Formalization of *Irregular Stanley sequences plausibly do not have growth $\Theta(n^2/\log n)$* (`arXiv:2512.11983v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, open conjectures, greedy generation algorithm, asymptotic
diagnostic equivalences, ordinary least-squares regression properties, and `3`-AP-free benchmark
constructions from Nat Sothanaphan's `arXiv:2512.11983v1`.

## Formalization Notes

The notes below record compiled-source statement discrepancies encountered while formalizing Nat
Sothanaphan, *"Irregular Stanley sequences plausibly do not have growth $\Theta(n^2/\log n)$"*,
`arXiv:2512.11983v1` (December 2025).

### 1. Section 3.4 (`main.tex`, lines 106–111): Missing $/ \log k$ Normalization in Display Equation

- **Source location (`arXiv:2512.11983v1`)**: Section 3.4 (*Growth rates*, `main.tex`, lines
  105–111), contrasted with Section 3.3 (`main.tex`, line 89, Figure 2 caption line 96) and the
  Appendix regression implementation (`main.tex`, lines 252, 356, and 370).
- **Description of discrepancy**: Line 106 writes the regression model as
  $$\log a_k \approx A + B \frac{\log \log k}{\log k} + C \frac{1}{\log k},$$
  and lines 107 and 111 state that growth $\Theta(n^2 / \log n)$ corresponds to $A = 2, B = -1$.
  For any sequence $a_k = \Theta(k^2 / \log k)$, $\log a_k = 2 \log k - \log \log k + O(1)$
  diverges to $+\infty$ as $k \to \infty$, whereas $A + B \frac{\log \log k}{\log k} + C \frac{1}{\log k}$
  converges to $A$. Dividing $\log a_k$ by $\log k$ gives the normalized log-ratio
  $r_k = \frac{\log a_k}{\log k}$ introduced in Section 3.3 (line 89) and actually regressed by
  `fit_model` in the Appendix (`main.tex`, lines 252, 356, 370:
  `r_k approx. A + B * (log log k / log k) + C * (1 / log k)`), for which $\Theta(k^2 / \log k)$
  does yield $A = 2$ and $B = -1$.
- **Lean counterexample on genuine `ThreeAPFree` carriers**:
  - `Papers.arxiv_2512_11983.threeAPFreeIrregularSeq` (`Papers/arxiv_2512_11983/Witnesses.lean`)
    is a strictly increasing `ThreeAPFree` integer sequence starting at `0`
    (`threeAPFreeIrregularSeq_zero`, `strictMono_threeAPFreeIrregularSeq`,
    `threeAPFree_range_threeAPFreeIrregularSeq`) with growth rate $\Theta(k^2 / \log k)$
    (`isIrregularGrowth_threeAPFreeIrregularSeq`).
  - `Papers.arxiv_2512_11983.not_isBigO_log_threeAPFreeIrregularSeq_sub_ansatz` (specializing
    `Papers.arxiv_2512_11983.not_isBigO_log_sub_ansatz_of_isIrregularGrowth` in
    `Papers/arxiv_2512_11983/Asymptotics.lean`) proves that for every $(A, B) \in \mathbb{R}^2$
    (including $A = 2, B = -1$),
    $$\log a_k - \left(A + B \frac{\log \log k}{\log k}\right) \neq O\!\left(\frac{1}{\log k}\right).$$
- **Amended statement in Lean**:
  - Replacing $\log a_k$ on the left-hand side by `logRatio a k` ($r_k = \frac{\log a_k}{\log k}$),
    `Papers.arxiv_2512_11983.isBigO_logRatio_sub_of_isIrregularGrowth` and
    `Papers.arxiv_2512_11983.eq_two_and_eq_neg_one_of_subseq_logRatio` prove in Lean with
    standard axioms that $a_k = \Theta(k^2 / \log k)$ implies
    $$\frac{\log a_k}{\log k} - \left(2 - \frac{\log \log k}{\log k}\right) = O\!\left(\frac{1}{\log k}\right),$$
    and that $(A, B) = (2, -1)$ are the unique asymptotic coefficients along any strictly
    increasing subsequence on which $a_{\varphi(m)} = \Theta(\varphi(m)^2 / \log \varphi(m))$.

*(Minor typographical note, non-mathematical: on line 109 of `main.tex`, the rounded trough
intercept `1816` in $A \in \{1.826, 1816, 1.893\}$ omits the decimal point of `1.816`, cf. the raw
output `A = 1.8159989832953467` in the Appendix on line 461.)*

## Source & Attribution

- **Title**: *Irregular Stanley sequences plausibly do not have growth $\Theta(n^2/\log n)$*
- **Author(s)**: Nat Sothanaphan
- **Copyright**: Copyright © 2025 Nat Sothanaphan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.11983 (`arXiv:2512.11983v1`); arXiv math.NT (December 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All proved theorems across this formalization hold **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom axioms, and zero imported
megatheorems:

1. **Open conjectures (`Prop` predicates)**: `arXiv:2512.11983v1` formulates a new open conjecture
   (Conjecture 1) on the two-seed Stanley sequence $S(0, 4)$ (OEIS A005487) in the context of the
   open Odlyzko–Stanley dichotomy problem (Erdős Problem #271). Both are formalized as `Prop`
   predicates (`StanleySequence.SothanaphanFourConjecture` and
   `StanleySequence.OdlyzkoStanleyDichotomyConjecture`) without asserting either conjecture as an
   axiom.
2. **Proved foundations, algorithmic exactness, and analytic diagnostics**:
   - General finite-seed and two-seed Stanley sequences (`StanleySequence.seq`,
     `StanleySequence.twoSeed`), unconditional strict monotonicity and `ThreeAPFree` range, Roth
     superlinearity $k / a_k \to 0$, Moy's (2011) quadratic upper bound
     $a_k(0, n_0) \le n_0 + \frac{k(k+1)}{2} - 1$, and Odlyzko–Stanley's (1978) binary-to-ternary
     formula and $\Theta(k^{\log_2 3})$ growth rate for $S(0, 1)$.
   - Exact equivalence between the mathematical greedy step and the Appendix Python
     `stanley_sequence_two_seed` implementation using decreasing $b$-enumeration, early negative
     cutoff $2b - c < 0$, and omitted $b = a_0 = 0$ check, plus first-probe rejection of $m + 2$
     after consecutive $(m, m + 1)$, candidate/probe runtime bounds between $\Omega(a_N)$ and
     $O(N a_N)$ (and $O(N^3)$ unconditionally), 1-based vs 0-based shift invariance, and the
     certified 22-term prefix of $S(0, 4)$ (`0` through `99`).
   - Exact power-law calibration and dyadic jump divergence (`w ≥ 1`, including `w = 20` on
     $S(0, 1)$) for the windowed local exponent $\alpha_k^{(w)}$; boxcar smoothing bounds (`L ≥ 1`,
     including `L = 25`); normalized log-ratio $r_k = \log a_k / \log k$ asymptotic expansion and
     subsequence coefficient uniqueness $(A, B) = (2, -1)$; ordinary least-squares minimizer
     existence and $R^2_{\text{fixed } A_0} \le R^2_{\text{free } A} \le 1$; and two-sided
     characterizations of $O(k^2 / \log k)$, $\Omega(k^2 / \log k)$, $\Theta(k^2 / \log k)$, and
     linear trough drift slope $-\eta$ (`\delta_* = \eta`) via the direct-deviation coordinate
     $f(k) = \log a_k - 2\log k + \log\log k$.
   - Explicit strictly increasing `ThreeAPFree` benchmark sequences inhabiting both the irregular
     benchmark regime $\Theta(k^2 / \log k)$ (`threeAPFreeIrregularSeq`) and the two-scale
     oscillating peak/trough regime with peaks of order $\Theta(k^2 / \log k)$, troughs of order
     $\Theta(k^{1.9} / \log k)$, and exact critical lower exponent gap $\delta_* = 1/10$
     (`oscillatingThreeAPFreeSeq`).
3. **Numerical scope boundary**: The 20,000-term floating-point Colab computations, `scipy`
   prominence peak-picking heuristics, and decimal regression tables in Sections 3–4 and the
   Appendix are captured through the exact algorithmic equivalence, certified 22-term prefix of
   $S(0, 4)$, exact OLS normal-projection theorems, and asymptotic subsequence/envelope criteria
   above, rather than re-running 20,000-term floating-point regressions inside the Lean kernel.

## Section-to-Module Mapping

| Source Section (`arXiv:2512.11983v1`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Reusable Stanley sequences, Moy (2011), $S(0, 1)$, Erdős #271, Conjecture 1 | `PaperLib/Combinatorics/ThreeAP/StanleySequence.lean` | `StanleySequence.seq`, `StanleySequence.twoSeed`, `StanleySequence.twoSeed_le_add_choose`, `StanleySequence.twoSeed_one_eq_binaryToTernary`, `StanleySequence.isTheta_twoSeed_one`, `StanleySequence.OdlyzkoStanleyDichotomyConjecture`, `StanleySequence.SothanaphanFourConjecture` |
| §1–§2, §3.1, §4.3 & Appendix (`stanley_sequence_two_seed`, 1-based indexing, OEIS A005487) | `Papers/arxiv_2512_11983/Algorithm.lean` | `stanleyOneBased`, `seqFour`, `seqFourOneBased`, `sothanaphanFourConjecture_iff_seqFourOneBased`, `isValidDecreasing_eq_isValidLookup`, `getElem_stanleyTwoSeedList`, `decreasingProbeCount_add_two_of_consecutive_last`, `totalDecreasingProbes_bounds`, `seqFour_eq_seqFourPrefix22` |
| §3.2–§3.4, §4.1 & Appendix (`windowedExponent`, `logRatio`, `fit_model` OLS, `directDeviation`) | `Papers/arxiv_2512_11983/Asymptotics.lean` | `windowedExponentReal_mul_rpow`, `tendsto_windowedExponent_twoSeed_one_two_pow_atTop`, `isBigO_logRatio_sub_of_isIrregularGrowth`, `eq_two_and_eq_neg_one_of_subseq_logRatio`, `not_isIrregularGrowth_of_subseq_logRatio`, `rSquared_fixedA_le_opt_freeA`, `isIrregularGrowth_iff_eventually_abs_directDeviation_le`, `criticalLowerGap_eq_of_two_sided_directDeviation` |
| Intended-domain `ThreeAPFree` benchmarks & §3.4 discrepancy counterexample | `Papers/arxiv_2512_11983/Witnesses.lean` | `tendsto_logRatio_stanleyOneBased_one`, `tendsto_directDeviation_stanleyOneBased_one_atBot`, `threeAPFreeIrregularSeq`, `not_isBigO_log_threeAPFreeIrregularSeq_sub_ansatz`, `oscillatingThreeAPFreeSeq`, `two_sided_directDeviation_oscillatingThreeAPFreeSeq`, `growth_regime_oscillatingThreeAPFreeSeq` |
| Paper umbrella | `Papers/arxiv_2512_11983.lean` | Re-exports all modules above |

Statement discrepancies noted during formalization are documented in `## Formalization Notes`.

## Verification Commands

```bash
lake build PaperLib.Combinatorics.ThreeAP
lake exe runLinter --no-build PaperLib.Combinatorics.ThreeAP
lake exe module-system 'Papers.arxiv_2512_11983' PaperLib.Combinatorics.ThreeAP
lake exe axioms --module 'Papers.arxiv_2512_11983'
```
