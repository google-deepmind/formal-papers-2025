# $\alpha$-leakage Interpretation of Rényi Capacity (`arXiv:2510.06622v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ni Ding, Farhad Farokhi, Tao Guo, Yinfei Xu, and Xiang Zhang,
*"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`), proved entirely
under standard Lean axioms. All sound results in Sections I–IV are proved in full, while
Proposition 1 (`prop:PML`, `itw_arxiv.tex:319-324`) is formally refuted for every finite order
$\alpha \in [0, \infty)$ under all standing hypotheses (with exact characterization across
$\alpha \in [0, \infty]$) and literal discrepancies in Equation (9) and Remark 2 are
counterexampled and amended; see `## Formalization Notes`.

## Scope

This formalization covers Sections I–IV of `itw_arxiv.tex`
(`arXiv:2510.06622v1`) on canonical `PMF` and `InformationTheory.DiscreteChannel` carriers,
bridging to `InformationTheory.renyiDiv`, `InformationTheory.sibsonMutualInfo`, and
`InformationTheory.pmfRenyiEntropy`. All declarations are proved under standard Lean axioms.

- **Proved results**: Section II-A ($\tilde{f}$-mean conditional divergence and variational
  maximization at $P_{\hat{X}|Y}^*$, eqs. (1)–(4)), Section II-B (Sibson mutual information as
  $\tilde{f}$-mean of $Y$- and $XY$-elementary leakage, eqs. (5)–(8)), Section II-C ($Y$-elementary
  $\alpha$-leakage eqs. (10)–(12), Verdú's escort identity, order-$\infty$ pointwise maximal
  leakage eqs. (16)–(17), and Remark 1), Section III (moment generating function identities,
  exponential Chebyshev tail bounds, and $\delta$-approximation of $\epsilon$-bounded
  $\alpha$-leakage), Section IV-A–B (unconditional $\tilde{f}$-mean divergence duality and
  Proposition 2 `prop:XentropyDecompose`), and Section IV-C (Theorem 1 `theo:BA`, Rényi capacity
  max–max and max–min characterizations, simplex attainment, and monotone convergence with
  $O(1/t)$ KL-Lyapunov rate of the generalized Blahut–Arimoto alternating maximization algorithm).
- **Discrepancies and repaired formulations**: Proposition 1 (`prop:PML`,
  `itw_arxiv.tex:319-324`) is formally disproved for every finite order $\alpha \in [0, \infty)$
  under all standing hypotheses (while the $\alpha = \infty$ case holds and the finite-order
  supremum is characterized). Literal discrepancies in Equation (9) (`eq:FmeanAlphaLeak`) and
  Remark 2 are formally counterexampled and amended. See `## Formalization Notes` below.

## Module Map

| File | Paper section(s) | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2510_06622.lean` | Umbrella | Re-exports all modules below |
| `Papers/arxiv_2510_06622/Defs.lean` | §I-A, §II-A | `suppFinset`, `pmfExpect`, `posteriorPMF`, `escortPMF`, `elemInfoGain`, `pmfRenyiEntropyReal`, `pmfMinEntropyReal`, `optDecisionPMF` |
| `Papers/arxiv_2510_06622/Divergence.lean` | §II-A, §IV-A | `pmfRenyiDiv`, `pmfMaxDiv`, `renyiDiv_toMeasure_eq`, `pmfRenyiDiv_bind_le`, `condFMeanDiv`, `uncondFMeanDiv`, `uncondFMeanDiv_eq_neg_pmfRenyiDiv`, `pmfSibsonMutualInfo`, `jointFMeanDiv` |
| `Papers/arxiv_2510_06622/Decompositions.lean` | §IV-B (Prop. 2), §II-A–B | `pmfRenyiCrossEntropy_eq_sub_uncondFMeanDiv`, `condFMeanDiv_eq_pmfRenyiDiv_add_uncondFMeanDiv`, `condFMeanDiv_optDecisionPMF`, `sibsonMutualInfo_toMeasure_eq`, `pmfSibsonMutualInfo_eq_fMean_pmfRenyiDiv`, `jointFMeanDiv_optDecisionPMF`, `jointFMeanDiv_le_pmfSibsonMutualInfo` |
| `Papers/arxiv_2510_06622/ElementaryLeakage.lean` | §II-C (eqs. (9)–(12)) | `attrPriorPMF`, `attrPosteriorPMF`, `attrChannel`, `pmfArimotoMutualInfo`, `elemLeakage`, `elemLeakageTop`, `pmfArimotoMutualInfo_eq_fMean_elemLeakage`, `pmfArimotoMutualInfo_eq_pmfSibsonMutualInfo_escortPMF`, `not_forall_FmeanAlphaLeak_literal_sign` |
| `Papers/arxiv_2510_06622/PointwiseMaxLeakage.lean` | §II-C (Prop. 1, PML, Remarks 1–2) | `prop_PML_standing_hypotheses_nonempty`, `not_prop_PML_finite`, `not_prop_PML_sSup_eq`, `elemLeakageTop_attr_le_pmfMaxDiv`, `exists_elemLeakageTop_attr_eq_pmfMaxDiv`, `elemLeakage_attr_le_scaled_pmfMaxDiv`, `exists_elemLeakage_attr_gt_of_lt_scaled_pmfMaxDiv`, `exists_elemLeakage_attr_gt_of_le_one`, `exists_elemLeakage_neg`, `not_forall_arimoto_le_sibson`, `pmfArimotoMutualInfo_attr_le_renyiCapacity` |
| `Papers/arxiv_2510_06622/TailBounds.lean` | §III | `optElemInfoGain`, `exp_sibsonMutualInfo_eq_expect_Y`, `exp_sibsonMutualInfo_eq_expect_XY`, `tailBound_Y_elemLeakage`, `tailBound_XY_elemLeakage`, `delta_approx_alphaLeakage_of_exp_le`, `delta_approx_alphaLeakage_of_sibson_le` |
| `Papers/arxiv_2510_06622/CapacityBA.lean` | §IV-C (Thm. 1, Rényi capacity) | `baInputStep`, `jointFMeanDiv_eq_uncondFMeanDiv_add_baInputStep`, `jointFMeanDiv_baInputStep`, `jointFMeanDiv_le_baInputStep`, `renyiCapacity`, `renyiCapacity_eq_sSup_jointFMeanDiv`, `exists_pmfSibsonMutualInfo_eq_renyiCapacity`, `ofReal_renyiCapacity_eq_iSup_sInf_renyiDiv` |
| `Papers/arxiv_2510_06622/BlahutArimoto.lean` | §IV-C (Generalized Blahut–Arimoto) | `genBAInputIter`, `genBADecisionIter`, `genBAObj`, `monotone_genBAObj`, `renyiCapacity_sub_genBAObj_le_of_pos`, `tendsto_genBAObj_renyiCapacity` |

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`itw_arxiv.tex` of Ni Ding, Farhad Farokhi, Tao Guo, Yinfei Xu,
and Xiang Zhang, *"$\alpha$-leakage Interpretation of Rényi Capacity"* (`arXiv:2510.06622v1`),
together with Lean 4 counterexamples and adjusted formulations proved under standard Lean axioms.

### 1. Proposition 1 (`prop:PML`, `itw_arxiv.tex:319-324`, `arXiv:2510.06622v1`) — Counterexampled for Finite $\alpha \in [0, \infty)$

**Compiled statement.** Proposition 1 (`itw_arxiv.tex:319-324`) states that for a given input
distribution $P_X$, channel $P_{Y|X}$, output realization $y$, and Markov chain
$U - X - Y - \hat{U}$,
$$\sup_{P_{U|X}} \mathcal{L}_\alpha(U \to y) = D_\alpha(P_{X|Y=y} \| P_X), \qquad \forall \alpha \in [0, \infty).$$

**Discrepancy.** The equality fails for every finite order $\alpha \in [0, \infty)$ under all
standing hypotheses (finite alphabets, full-support prior $P_X$, positive-probability output
$y \in \mathrm{supp}(P_Y)$). In the footnote of the proof (`itw_arxiv.tex:326`), the argument
writes $P_X(x) = \sum_u P_{X|U}(x|u) P_{U_\alpha}(u)$ after replacing $P_U$ by the $\alpha$-tilted
escort distribution $P_{U_\alpha}(u) = P_U^\alpha(u) / \sum_{u'} P_U^\alpha(u')$; however, the
input marginal identity holds with $P_U$ rather than $P_{U_\alpha}$, so tilting $P_U$ alters the
induced marginals on $X$ and $Y$.

**Counterexample and formal refutation.** Take $\mathcal{X} = \mathcal{Y} = \mathcal{U} =
\mathrm{Fin}\ 2$, full-support prior $P_X = (3/4, 1/4)$, identity channel $P_{Y|X} = \mathrm{id}$,
identity attribute kernel $P_{U|X} = \mathrm{id}$, and positive-probability output $y = 0$. Then
$P_{X|Y=0} = \delta_0$, so $D_\alpha(P_{X|Y=0} \| P_X) = \log(4/3)$ for every $\alpha \ge 0$,
whereas $\mathcal{L}_\alpha(U \to 0) = H_\alpha(P_X) - H_\alpha(\delta_0) = H_\alpha((3/4, 1/4))
> \log(4/3)$ for every finite $\alpha \in [0, \infty)$.

Formalized under standard Lean axioms in `Papers/arxiv_2510_06622/PointwiseMaxLeakage.lean`:
- Standing-hypothesis non-vacuity: `Papers.arxiv_2510_06622.prop_PML_standing_hypotheses_nonempty`
- Explicit counterexample witness: `Papers.arxiv_2510_06622.exists_elemLeakage_gt_pmfRenyiDiv`
- Universal refutation of the upper bound: `Papers.arxiv_2510_06622.not_prop_PML_finite`
- Universal refutation of the supremum equality: `Papers.arxiv_2510_06622.not_prop_PML_sSup_eq`

**Exact supremum across $\alpha \in [0, \infty]$.** The formalization also establishes the exact
behavior of $\sup_{P_{U|X}} \mathcal{L}_\alpha(U \to y)$ over all finite attribute alphabets:
- At $\alpha = \infty$, the equality $\sup_{P_{U|X}} \mathcal{L}_\infty(U \to y) =
  D_\infty(P_{X|Y=y} \| P_X)$ holds and is attained by a finite split attribute
  (`Papers.arxiv_2510_06622.elemLeakageTop_attr_le_pmfMaxDiv`,
  `Papers.arxiv_2510_06622.exists_elemLeakageTop_attr_eq_pmfMaxDiv`), recovering pointwise
  maximal leakage (`itw_arxiv.tex:338-348`).
- For $\alpha \in (1, \infty)$, the supremum over finite attribute alphabets equals
  $\frac{\alpha}{\alpha - 1} D_\infty(P_{X|Y=y} \| P_X)$
  (`Papers.arxiv_2510_06622.elemLeakage_attr_le_scaled_pmfMaxDiv`,
  `Papers.arxiv_2510_06622.exists_elemLeakage_attr_gt_of_lt_scaled_pmfMaxDiv`).
- For every $\alpha \in [0, 1]$, $\mathcal{L}_\alpha(U \to y)$ can be unbounded above over finite
  attribute alphabets (`Papers.arxiv_2510_06622.exists_elemLeakage_attr_gt_of_le_one`).

**Downstream results.** No downstream theorems or propositions are omitted (all theorems and
propositions in Sections III and IV are independent of Proposition 1 and are formalized in full;
the literal inequality in Remark 2 is independently refuted by
`Papers.arxiv_2510_06622.not_forall_arimoto_le_sibson` and amended via
`Papers.arxiv_2510_06622.pmfArimotoMutualInfo_one_le_pmfSibsonMutualInfo` and
`Papers.arxiv_2510_06622.pmfArimotoMutualInfo_attr_le_renyiCapacity`).

### 2. Equation (9) (`eq:FmeanAlphaLeak`, `itw_arxiv.tex:282-285`, `arXiv:2510.06622v1`) — Sign Inversion in $\tilde{f}$-Mean Exponent

**Compiled statement.** Equation (9) (`itw_arxiv.tex:282-285`) expresses Arimoto mutual
information $I_\alpha^{\mathrm{A}}(P_U; P_{Y|U})$ as
$$\frac{\alpha}{1 - \alpha} \log \mathbb{E}_{P_Y}\!\left[\exp\!\left(\frac{1 - \alpha}{\alpha}
  \mathcal{L}_\alpha(U \to y)\right)\right].$$

**Discrepancy.** The exponent and prefactor signs are inverted: the $\tilde{f}$-mean generator
$\tilde{f}(t) = \exp(\frac{\alpha - 1}{\alpha} t)$ requires $(\alpha - 1)/\alpha$ inside the
exponential and $\alpha / (\alpha - 1)$ outside the logarithm. On a binary erasure channel with
erasure probability $1/2$ and uniform input $P_U = (1/2, 1/2)$ at $\alpha = 2$, the literal
printed expression evaluates to $2 \log(\frac{2\sqrt{2}}{\sqrt{2} + 1})$, strictly less than
$I_2^{\mathrm{A}}(P_U; P_{Y|U}) = 2 \log(\frac{\sqrt{2} + 1}{2})$.

**Formal refutation and adjusted formulation** (in `Papers/arxiv_2510_06622/ElementaryLeakage.lean`):
- Counterexample and universal refutation of the literal sign:
  `Papers.arxiv_2510_06622.not_eq_FmeanAlphaLeak_literal_sign`,
  `Papers.arxiv_2510_06622.not_forall_FmeanAlphaLeak_literal_sign`
- Adjusted formulation for all $\alpha > 0$ with $\alpha \ne 1$, plus boundary orders $\alpha \in \{0, 1, \infty\}$:
  `Papers.arxiv_2510_06622.pmfArimotoMutualInfo_eq_fMean_elemLeakage`,
  `Papers.arxiv_2510_06622.pmfArimotoMutualInfo_zero_eq_inf_elemLeakage`,
  `Papers.arxiv_2510_06622.pmfArimotoMutualInfo_one_eq_expect_elemLeakage`,
  `Papers.arxiv_2510_06622.pmfArimotoMutualInfoTop_eq_log_expect_exp`

### 3. Remark 2 (`itw_arxiv.tex:354-356`, `arXiv:2510.06622v1`) — Comparison Between Arimoto and Sibson Mutual Information

**Compiled statement.** Remark 2 (`itw_arxiv.tex:354-356`) states
$$I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) = I_\alpha^{\mathrm{S}}(P_{U_\alpha}; P_{Y|U}) \le I_\alpha^{\mathrm{S}}(P_X; P_{Y|X}).$$

**Discrepancy.** While Verdú's escort identity $I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) =
I_\alpha^{\mathrm{S}}(P_{U_\alpha}; P_{Y|U})$ holds for all $\alpha > 0$ with $\alpha \ne 1$
(`Papers.arxiv_2510_06622.pmfArimotoMutualInfo_eq_pmfSibsonMutualInfo_escortPMF`), the
inequality $I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) \le I_\alpha^{\mathrm{S}}(P_X; P_{Y|X})$ does
not hold for fixed $P_X$ when $\alpha \ne 1$:
- For every $\alpha \in (0, 1)$, on $\mathcal{X} = \mathcal{Y} = \mathcal{U} = \mathrm{Fin}\ 2$
  with $P_X = (3/4, 1/4)$ and $P_{Y|X} = P_{U|X} = \mathrm{id}$,
  $I_\alpha^{\mathrm{S}}(P_X; P_{Y|X}) = H_{1/\alpha}(P_X) < H_\alpha(P_X) =
  I_\alpha^{\mathrm{A}}(P_U; P_{Y|U})$.
- At $\alpha = 2$, on $\mathcal{X} = \mathcal{U} = \mathrm{Fin}\ 3$, $\mathcal{Y} = \mathrm{Fin}\ 2$,
  $P_X = (3/10, 3/10, 2/5)$, $P_{U|X} = \mathrm{id}$, and deterministic merging channel
  $0, 1 \mapsto 0$, $2 \mapsto 1$,
  $I_2^{\mathrm{S}}(P_X; P_{Y|X}) = 2\log(\sqrt{3/5} + \sqrt{2/5}) <
  2\log(\sqrt{9/17} + \sqrt{8/17}) = I_2^{\mathrm{A}}(P_U; P_{Y|U})$.

**Formal refutation and adjusted formulations** (in `Papers/arxiv_2510_06622/PointwiseMaxLeakage.lean`):
- Counterexamples and universal refutation:
  `Papers.arxiv_2510_06622.exists_arimoto_gt_sibson_of_lt_one`,
  `Papers.arxiv_2510_06622.exists_arimoto_gt_sibson_two`,
  `Papers.arxiv_2510_06622.not_forall_arimoto_le_sibson`
- Valid inequality at order $\alpha = 1$:
  `Papers.arxiv_2510_06622.pmfArimotoMutualInfo_one_le_pmfSibsonMutualInfo`
- Input-side data processing for Sibson mutual information and universal Rényi capacity bound
  $I_\alpha^{\mathrm{A}}(P_U; P_{Y|U}) \le C_\alpha(P_{Y|X})$ for all $\alpha > 0$:
  `Papers.arxiv_2510_06622.pmfSibsonMutualInfo_comp_le`,
  `Papers.arxiv_2510_06622.pmfArimotoMutualInfo_attr_le_renyiCapacity`

## Source & Attribution

- **Title**: *$\alpha$-leakage Interpretation of Rényi Capacity*
- **Author(s)**: Ni Ding, Farhad Farokhi, Tao Guo, Yinfei Xu, Xiang Zhang
- **Copyright**: Copyright © 2025 Ni Ding, Farhad Farokhi, Tao Guo, Yinfei Xu, Xiang Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.06622 (`arXiv:2510.06622v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
