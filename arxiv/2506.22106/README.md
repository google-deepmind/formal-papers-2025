# Pinsker's Inequality for Adapted Total Variation (`arXiv:2506.22106`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mathias Beiglböck and Markus Zona, *"Pinsker's inequality for adapted total variation"*, `arXiv:2506.22106`.

## Source & Attribution

- **Title**: *Pinsker's inequality for adapted total variation*
- **Author(s)**: Mathias Beiglböck, Markus Zona
- **Copyright**: Copyright © 2025 Mathias Beiglböck, Markus Zona (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22106 (`arXiv:2506.22106v1`, publication date `2025-06-27`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, lemmas, corollaries, optimal-coupling attainment statements, tightness asymptotics, and concrete examples in `Main.tex` (`arXiv:2506.22106`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms:

- **Main Theorem (`thm:MainTheorem`, `eq:AP`)**: The adapted Pinsker inequality
  $\mathrm{ATV}(\mu, \nu) \le \sqrt{n}\sqrt{2 H(\mu \mid \nu)}$
  is formalized on arbitrary finite products of standard Borel spaces (and specialized directly to Polish spaces via `aTV_le_of_polishSpace` and `toReal_aTV_le_of_polishSpace`), in both unconditional extended-nonnegative (`ℝ≥0∞`) form (`sq_aTV_le_two_mul_nat_mul_klDiv`, `aTV_le_rpow_half_two_mul_nat_mul_klDiv`) and real-valued (`ℝ`) form guarded by finite relative entropy `klDiv μ ν ≠ ⊤` (`toReal_aTV_le_sqrt_mul_sqrt_klDiv`).
- **Disintegration and Iterated `ATV` (`eq:TVviaOT`, `eq:CausalDef`, `eq:iteratechar`, `le:ATVsimple`)**: Full constructive proofs—without extra measurable-selection axioms—of the discrete-metric optimal-transport representation of total variation (`etvDist_eq_two_mul_iInf_lintegral_discMetric`), iterative disintegration of bicausal couplings (`isBicausalCoupling_iff_head_tail`, `isBicausalCoupling_iff_iterated`, `isBicausalCoupling_iff_forall_prefix`), the iterated meet-measure expansion of adapted total variation (`aTV_eq_sum_lintegral_etvDist`), and attainment by iterated maximal couplings (`exists_optimal_bicausalCoupling`, `isOptimal_of_forall_prefix_isMaximalCoupling`).
- **Tightness (`tightpinsker`, `cor:PinskerTight`)**: Exact binary Bernoulli total-variation and KL computations (`tvDist_tightBernoulli`, `klDiv_tightBernoulli`, `tendsto_tvDist_sq_div_klDiv_tightBernoulli`), closed-form $n$-period product formulas (`aTV_tightProductMeasure`), asymptotic sharpness $\mathrm{ATV} / (\sqrt{n}\sqrt{2 H(\mu \mid \nu)}) \to 1$ as $\varepsilon \to 0^+$ for all $n \ge 1$ both on $\{0, 1\}^n$ (`tendsto_aTV_div_sqrt_tightProduct`) and on general standard Borel product spaces admitting half-measure events (`tendsto_aTV_div_sqrt_tightHalfEvent`), plus concrete separation witnesses (`exists_finTwo_strict_etvDist_lt_aTV`, `exists_finTwo_dependent_separation`).

Contextual literature remarks in Section 1 mentioning previously published results (such as the Eckstein–Pammer equivalence bound $\mathrm{ATV} \le (2^n - 1)\mathrm{TV}$, regularity bounds for adapted Wasserstein distances, and Talagrand $T_2$ tensorization for $AW_2$) are background context in the preprint rather than claims proved in this note; meanwhile, the disintegration and measurable-selection ingredients from Backhoff–Beiglböck–Lin–Zalashko (`[BaBeLiZa17]`) used in Section 2 are proved in full here.

## Section-to-Module Mapping

| Source section / label | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1 (`eq:TVviaOT`), Sec. 2 (diagonal step) | `Papers/arxiv_2506_22106/TotalVariationOT.lean` | `discMetric`, `etvDist_eq_two_mul_iInf_isCoupling`, `meetKernel`, `optTVCouplingKernel`, `two_mul_iInf_lintegral_sup_discMetric_eq` |
| Sec. 1 (`eq:CausalDef`, `ATV`) | `Papers/arxiv_2506_22106/CausalCouplings.lean` | `coordFiltration`, `IsCausalCoupling`, `IsBicausalCoupling`, `isCausalCoupling_iff_condKernel`, `aTV`, `etvDist_le_aTV`, `aTV_n1` |
| Sec. 2 (`eq:iteratechar`, 1-step) | `Papers/arxiv_2506_22106/BicausalDisintegration.lean` | `isBicausalCoupling_iff_head_tail`, `isBicausalCoupling_of_kernel` |
| Sec. 2 (Bellman step & prefixes) | `Papers/arxiv_2506_22106/ATVDecomposition.lean` | `headMeasure`, `tailCondKernel`, `optBicausalKernel`, `aTV_eq_etvDist_add_lintegral`, `prefixLaw`, `condMarginal`, `condCouplingKernel` |
| Sec. 1 (`ATV`), Sec. 2 (`eq:iteratechar`, multi-step) | `Papers/arxiv_2506_22106/IteratedBicausal.lean` | `aTV_eq_two_mul_iInf_lintegral_discMetric`, `isBicausalCoupling_iff_iterated`, `isBicausalCoupling_iff_forall_prefix` |
| Sec. 2 (`tightpinsker`, `cor:PinskerTight` lemmas) | `Papers/arxiv_2506_22106/Tightness.lean` | `tightBernoulliRef`, `tightBernoulli`, `tendsto_tvDist_sq_div_klDiv_tightBernoulli`, `tightProductMeasure`, `tightHalfEventMeasure`, `tendsto_tightHalfEvent_ratio` |
| Sec. 2 (`le:ATVsimple` & attainment) | `Papers/arxiv_2506_22106/IteratedATV.lean` | `iteratedMeetMeasure`, `aTV_eq_sum_lintegral_etvDist`, `toReal_aTV_eq_sum_integral_tvDist`, `exists_optimal_bicausalCoupling`, `isOptimal_of_forall_prefix_isMaximalCoupling` |
| Sec. 1 (`thm:MainTheorem`, `eq:AP`), Sec. 2 (`cor:PinskerTight`) | `Papers/arxiv_2506_22106/AdaptedPinsker.lean` | `klDiv_eq_sum_lintegral_condMarginal`, `sq_aTV_le_two_mul_nat_mul_klDiv`, `aTV_le_of_polishSpace`, `toReal_aTV_le_of_polishSpace`, `tendsto_aTV_div_sqrt_tightProduct`, `tendsto_aTV_div_sqrt_tightHalfEvent`, `exists_finTwo_strict_etvDist_lt_aTV`, `exists_finTwo_dependent_separation` |
| Umbrella re-export | `Papers/arxiv_2506_22106.lean` | Re-exports all modules of `Papers.arxiv_2506_22106` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2506_22106'
lake exe axioms --module 'Papers.arxiv_2506_22106'
```
