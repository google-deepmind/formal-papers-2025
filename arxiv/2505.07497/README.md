# Generalized Upper and Lower Legendre Conjugates for Weight Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source
`GeneralizedLegendreenvelope.tex` (`arXiv:2505.07497v2`).

### 1. Boundary Value at `t = 0` in the Generalized Lower Legendre Envelope Identity

- **Source location**: Section 3.1 ("Preliminaries"), Eq. (3.4) and the displayed
  equation immediately preceding it (`GeneralizedLegendreenvelope.tex`, lines 517–522,
  `arXiv:2505.07497v2`).
- **Note**: For a weight function $\sigma$ and parameter $\alpha > 0$, the paper states for
  all $t \ge 0$ that
  $$\sigma \check{\star} \mathrm{id}^{1/\alpha}(t) = (((\sigma^\iota)^\alpha)_\star)^{1/\alpha}(t).$$
  By Definition 2.2 and Remark 3.1, weight functions are not
  assumed continuous at $0$, and $(\sigma \check{\star} \mathrm{id}^{1/\alpha})(0) = \sigma(0) +
  0^{1/\alpha} = \sigma(0)$. On the other hand,
  $$(((\sigma^\iota)^\alpha)_\star)^{1/\alpha}(0)
    = \inf_{u > 0} \sigma((1/u)^\alpha)
    = \inf_{s > 0} \sigma(s)
    = \lim_{s \to 0^+} \sigma(s).$$
  Whenever $\sigma(0) < \lim_{s \to 0^+} \sigma(s)$, equality fails at $t = 0$.
- **Lean counterexample**: `lowerLegendregeneral_counterexample_at_zero` in
  [`LowerConjugate.lean`](Papers/arxiv_2505_07497/LowerConjugate.lean) defines $\sigma(0) := 0$ and $\sigma(t) := t + 1$
  for $t > 0$, proves `IsWeightFun σ`, and verifies
  `lowerConj σ (idRpow 1) 0 = 0`, `lowerEnvelope (weightInv σ) 0 = 1`, and
  `lowerConj σ (idRpow 1) 0 ≠ weightRpow (lowerEnvelope (weightPow (weightInv σ) 1)) 1 0`.
- **Amended statements** (in [`LowerConjugate.lean`](Papers/arxiv_2505_07497/LowerConjugate.lean)):
  - `lowerConj_idRpow_pos`: unconditional equality on $(0, \infty)$ for every $\alpha > 0$ and
    every $\sigma : [0, \infty) \to [0, \infty)$.
  - `lowerConj_idRpow_eq_of_continuousWithinAt` (and `lowerConj_idRpow_eq_of_iInf_eq`): full-domain
    equality on $[0, \infty)$ whenever $\sigma$ is right-continuous at $0$ (or satisfies
    $\inf_{s > 0} \sigma(s) = \sigma(0)$).
  - `weightEquiv_lowerConj_idRpow`: the two functions agree on $(0, \infty)$ and are therefore
    asymptotically equivalent ($\sim$) without any continuity assumption, preserving Corollary 3.6
    unconditionally (`lowertransformindexcor_i_lower`,
    `lowertransformindexcor_i_upper`, `lowertransformindexcor_ii`).

### 2. Proof Step in Case I of Theorem A.5(ii)

- **Source location**: Appendix A.3 ("Inverse operations for non-standard cases"),
  Case I of the proof of Theorem A.5(ii)
  (`GeneralizedLegendreenvelope.tex`, line 1821, `arXiv:2505.07497v2`).
- **Note**: Under the standing assumptions of Theorem A.5(ii) and
  Case I ($\mathbf{M}_{\iota} = +\infty$, $\mathbf{N}_{\iota} = +\infty$, $\mathbf{M}/\mathbf{N}$
  log-convex, and $\mathbf{N} \preceq \mathbf{M}$), the proof asserts that log-convexity of
  $\mathbf{M}/\mathbf{N}$ together with $\mathbf{N} \preceq \mathbf{M}$ implies
  $((\mathbf{M}/\mathbf{N})_{\iota})^{-1} > 0$. However, $\mathbf{N} \preceq \mathbf{M}$ allows
  the strict growth relation $\mathbf{N} \vartriangleleft \mathbf{M}$, in which case
  $(\mathbf{M}/\mathbf{N})_{\iota} = +\infty$ and hence
  $((\mathbf{M}/\mathbf{N})_{\iota})^{-1} = 0$.
- **Lean counterexample**: `propBomanLemma4combvar_ii_proof_counterexample` in
  [`NonstandardExtensions.lean`](Papers/arxiv_2505_07497/NonstandardExtensions.lean) exhibits the Gevrey sequences
  $\mathbf{M} = \mathbf{G}^2$ (`gevreySeq 2`) and $\mathbf{N} = \mathbf{G}^1$ (`gevreySeq 1`),
  verifies that $\mathbf{M}, \mathbf{N}$ are positive and log-convex with
  `seqIota M = ⊤`, `seqIota N = ⊤`, `IsLogConvexSeq (M / N)`, and `SeqPreceq N M`, and proves
  `seqIota (M / N) = ⊤` and `¬ (0 < (seqIota (M / N))⁻¹)`.
- **Theorem status and repaired proof** (in [`NonstandardExtensions.lean`](Papers/arxiv_2505_07497/NonstandardExtensions.lean)):
  The statement of Theorem A.5(ii) itself remains unconditionally true and
  is formalized verbatim in `propBomanLemma4combvar_ii` by proving
  $\omega_{\mathbf{M}} \widehat{\star} \omega_{\mathbf{N}} = \omega_{\mathbf{M}/\mathbf{N}}$
  globally on $[0, \infty)$ (both below and above $(\mathbf{M}/\mathbf{N})_\iota$) and applying
  `lowerConjENN_assocFun_eq_of_lt_seqIota_mul` directly with
  $\mathbf{N}_\iota \cdot (\mathbf{M}/\mathbf{N})_\iota = \infty$.

## Source & Attribution

- **Title**: *Generalized upper and lower Legendre conjugates for weight functions*
- **Author(s)**: Gerhard Schindl
- **Copyright**: Copyright © 2026 Gerhard Schindl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.07497 (`arXiv:2505.07497v2`); DOI: https://doi.org/10.36045/j.bbms.250615; Bull. Belg. Math. Soc. - Simon Stevin 33, no. 3, 299-350, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization covers all formalizable mathematical definitions, lemmas, propositions, theorems, corollaries, and examples from `arXiv:2505.07497v2` (`GeneralizedLegendreenvelope.tex`, Sections 2–6 and Appendix A.1–A.3), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s using Lean 4 (`v4.36.0`, `module` system). All paper-specific declarations are scoped under `namespace Papers.arxiv_2505_07497` and re-exported by [`Papers/arxiv_2505_07497.lean`](Papers/arxiv_2505_07497/).

Two discrepancies between the stated/proved claims in `arXiv:2505.07497v2` and their exact mathematical scope are documented in `## Formalization Notes`, accompanied by explicit Lean counterexamples and amended theorems:

1. **Section 3.1, Eq. (3.4)**: $\sigma \check{\star} \mathrm{id}^{1/\alpha}(0) = \sigma(0)$ while $(((\sigma^\iota)^\alpha)_\star)^{1/\alpha}(0) = \inf_{s > 0} \sigma(s)$, so equality at $t = 0$ requires right-continuity (or infimum equality) at $0$ (`lowerLegendregeneral_counterexample_at_zero`), while equality on $(0, \infty)$ and equivalence hold unconditionally.
2. **Appendix A.3, Case I of Theorem A.5(ii)**: the proof claims $((\mathbf{M}/\mathbf{N})_\iota)^{-1} > 0$, which fails when $\mathbf{N} \vartriangleleft \mathbf{M}$ (e.g. $\mathbf{M} = \mathbf{G}^2, \mathbf{N} = \mathbf{G}^1$, formalized in `propBomanLemma4combvar_ii_proof_counterexample`). The theorem itself remains unconditionally true (`propBomanLemma4combvar_ii`).

## Section-to-Module Map

| Source section | Module | Key formalized declarations |
|:--- |:--- |:--- |
| Sec. 2.2 (On weight sequences, part 1) & Sec. 5.3 predicates | [`WeightSequences.lean`](Papers/arxiv_2505_07497/WeightSequences.lean) | `IsPosSeq`, `seqQuot`, `IsNormalizedSeq`, `IsLogConvexSeq`, `IsLogConcaveSeq`, `InLC`, `HasModerateGrowthSeq`, `HasRootRatioLiminfGtOne`, `HasRootRatioTendstoTop`, `SeqPreceq`, `SeqEquiv`, `SeqTriangle`, `gevreySeq`, `gevreyPowSeq`, `exists_inLC_seqEquiv` |
| Sec. 2.2 (On weight sequences, part 2) | [`SequenceConstants.lean`](Papers/arxiv_2505_07497/SequenceConstants.lean) | `seqIota`, `seqInf`, `seqConstInf`, `seqConstLiminf`, `seqConstLimsup`, `seqConstSup`, `seqIota_mul_eq`, `seqPreceq_iff_forall_gt_seqConstLimsup`, `seqIota_div_of_lt_top`, `exists_inLC_noncomparable` |
| Sec. 2.3–2.4 (Weight functions & growth indices) | [`WeightFunctions.lean`](Papers/arxiv_2505_07497/WeightFunctions.lean) | `IsWeightFun`, `WeightPreceq`, `WeightEquiv`, `WeightTriangle`, `weightInv`, `weightRpow`, `weightPow`, `idRpow`, `logPlus`, `IsSlowlyVaryingWeight`, `HasPropP`, `HasPropPBar`, `HasOmega1`, `HasOmega6`, `gammaIndex`, `gammaBarIndex`, `hasPropP_eventually_K`, `hasPropPBar_eventually_A` |
| Sec. 2.5 (Associated function) & Example 2.9 | [`AssociatedFunctions.lean`](Papers/arxiv_2505_07497/AssociatedFunctions.lean) | `assocFun`, `assocWeightFun`, `assofunctsectlemma_i`–`iii`, `continuousOn_assocWeightFun_below_seqIota`, `tendsto_assocFun_nhdsLT_seqIota`, `logConvexMinorant`, `logConvexMinorant_eq_self`, `assocFun_logConvexMinorant`, `weightEquiv_assocWeightFun_gevreySeq`, `assocfctrel_case_i`–`iii` |
| Sec. 3 (Generalized lower Legendre conjugate) | [`LowerConjugate.lean`](Papers/arxiv_2505_07497/LowerConjugate.lean) | `lowerConjENN`, `lowerConj`, `IsWeightFun.lowerConj`, `lowerConj_comm`, `lowerConj_logPlus_self`, `lowerEnvelope`, `lowerConj_idRpow_pos`, `lowerConj_idRpow_eq_of_continuousWithinAt`, `lowerLegendregeneral_counterexample_at_zero`, `WeightPreceq.lowerConj`, `WeightEquiv.lowerConj`, `WeightTriangle.lowerConj`, `lowertransformindexthm_i`–`ii`, `lowertransformindexcor_i_lower`, `lowertransformindexcor_ii`, `gevrey_add_indices` |
| Sec. 4 (Generalized upper Legendre conjugate) | [`UpperConjugate.lean`](Papers/arxiv_2505_07497/UpperConjugate.lean) | `erealDiff`, `upperConjEReal`, `upperConj`, `IsUpperConjWellDefOn`, `IsUpperConjWellDef`, `IsSubordinate`, `isWeightFun_upperConj`, `uppertransformfinite_*`, `isSlowlyVaryingWeight_of_isUpperConjWellDef_self`, `upperConj_logPlus_self`, `upperLegendre`, `upperConjEReal_idRpow`, `uppertransformfinitecor_tfae`, `om1om6lemma_*`, `uppertransformindexthm_i`–`ii`, `uppertransformindexcor_*`, `upperconjequivcor_i`–`ii`, `upperconjequivcor1_i`–`ii` |
| Sec. 5.1–5.2 (Lower and upper conjugates for associated functions) | [`GeneralizedConjugates.lean`](Papers/arxiv_2505_07497/GeneralizedConjugates.lean) | `seqConjInterval`, `lowerConjENN_assocFun_eq_of_lt_seqIota_mul`, `lowerConj_assocWeightFun_eq`, `seqTriangle_iff_assocFun_bound`, `seqPreceq_iff_assocFun_bound`, `not_isWeightFun_upperConj_assocWeightFun_self`, `upperConjEReal_assocFun_le`, `upperConjEReal_assocFun_eq_of_isLogConvexSeq`, `upperConj_assocWeightFun_eq_of_isLogConvexSeq`, `uppertrafoGevreyex` |
| Sec. 5.3 (Supplementary results) | [`SupplementaryResults.lean`](Papers/arxiv_2505_07497/SupplementaryResults.lean) | `hasOmega1_assocWeightFun_iff`, `hasOmega6_assocWeightFun_iff`, `om1om6preservelemma_i`–`iii`, `mainthmsindexcor_i`–`iii`, `multlemma65`, `divlemma65` |
| Sec. 6 (Inverse operations) | [`InverseOperations.lean`](Papers/arxiv_2505_07497/InverseOperations.lean) | `propBomanLemma4comb_i`, `propBomanLemma4comb_ii`, `inversethm`, `bddBelow_sub_iff_exists_pos_bound`, `le_lowerConj_upperConj_self`, `inversethmcor`, `inversethm1`, `inversethm1cor` |
| Sec. 3.2 (Eq. (3.6)), Sec. 5.2(c)/threshold, App. A.1 | [`NonstandardCases.lean`](Papers/arxiv_2505_07497/NonstandardCases.lean) | `gevreySeq_lowerConj_add_indices`, `inv_seqConstLimsup_eq_seqIota_div`, `sequencenotslowly_II_threshold`, `propBomanLemma4inv_c`, `upperConjEReal_assocFun_self`, `seqIota_logConvexMinorant_eq`, `sequencelowerlemma1`, `sequencelowercommlemma`, `propBomanLemma4_nonstandard`, `propBomanLemma4_nonstandard_seqIota_zero` |
| App. A.2–A.3 (Non-standard extensions & inverse operations) | [`NonstandardExtensions.lean`](Papers/arxiv_2505_07497/NonstandardExtensions.lean) | `nonstandard_upperConj_eq_top_left`, `nonstandard_upperConj_eq_top_right`, `nonstandard_upperConj_finite_both`, `nonstandard_upperConj_seqIota_zero`, `propBomanLemma4combvar_i`, `propBomanLemma4combvar_ii`, `propBomanLemma4combvar_ii_proof_counterexample` |

## Verification

To build and verify the axiom usage of the entire formalization:

```bash
lake build
lake exe axioms --module Papers.arxiv_2505_07497
```
