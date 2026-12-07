# Formalization of *On the Orthorecursive Expansion of Unity* (`arXiv:2505.09645`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Orthorecursive Expansion of Unity*
- **Author(s)**: Benoit Cloitre
- **Copyright**: Copyright © 2026 Benoit Cloitre (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.09645 (`arXiv:2505.09645v2`, preprint dated `2026-03-01`; `orthorecursive_volterra_01_03_2026_20h47.tex`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization establishes every compiled definition, lemma, proposition, theorem, corollary, and conjecture statement of Benoit Cloitre's *On the Orthorecursive Expansion of Unity* (`arXiv:2505.09645`, `orthorecursive_volterra_01_03_2026_20h47.tex`) strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms. All declarations live in `namespace Papers.arxiv_2505_09645`, built on canonical carriers from Mathlib (`Submodule.starProjection`, `Lp ℝ 2 (volume.restrict (Set.Icc 0 1))`, `mellin`, `digamma`, `MeromorphicNFOn`), `PaperLib` (`Polygamma`, `MellinTransform.Convolution`, `MellinTransform.Inversion`), and `TauCeti` (`GaussSeries`, `Rouche`, `Polygon`, `IsolatedZeros`, `Contour.*`).

Notably, rather than taking the external Kalmynin–Kosenko bound $c_n = O(n^{-3/2})$ as an unproved hypothesis, the formalization proves the main theorems (`\label{thm:main}` and `\label{thm:pointwise}`) **unconditionally** under standard Lean axioms by deriving the elementary `L²([0, 1])` bound $|c_N| \le 3 N^{-1/2}$ (`c_n = O(n^{-1/2})`) and running a two-step Volterra–Mellin and summation-by-parts bootstrap:
$$c_n = O(n^{-1/2}) \implies A_g(x) = O(x^{-1/2}) \implies A(x) = O(x^{-49/100}) \implies c_n = O(n^{-149/100}) \implies A_g(x) = O(x^{-149/100}) \implies A(x),\, C_N = O_\varepsilon(N^{-\alpha_1+\varepsilon}) \implies c_n = O(n^{-2}),$$
using the quantitative Rouché localization $1 < \alpha_1 < 1.43 < 1.49$. The Kalmynin–Kosenko smoothing lemma is also proved directly from any $a_n = O(n^{-3/2})$ hypothesis, and the Kalmynin–Kosenko bounds $c_n = O(n^{-3/2})$ and $C_N = O(N^{-1/2})$ are recovered as unconditional corollaries. Section 3's Proposition `\label{prop:alpha2}` (whose proof details were omitted in the source text) is also formalized in full via indented-rectangle argument-principle bounds on $\{3/2 < \operatorname{Re}(z) < 5/2\}$ and $\{5/2 < \operatorname{Re}(z) < 7/2\}$.

Conjecture `\label{conj:main}` (the principal-pair form of Conjecture 2 of Kalmynin–Kosenko) is formalized as a `Prop` predicate `KalmyninKosenkoPrincipalPairConjecture`, with an equivalence to its real trigonometric form and a conditional partial-sum asymptotic under standard Lean axioms.

## Module Architecture and Source Map

| Module | Source section / labels | Key formalized objects & results |
|:--- |:--- |:--- |
| `Papers.arxiv_2505_09645.HilbertRecurrence` | §1 | `orthorecursiveRemainder`, `orthorecursiveCoeff`, `orthorecursivePartialSum`, `unitIntervalPowL2`, `unitIntervalOneL2`, `unitIntervalMonomialL2`, `orthorecursiveRemainder_unitIntervalOneL2`, `sum_orthorecursiveCoeff_div_eq_zero`, `abs_orthorecursiveCoeff_le_three_div_sqrt`, `orthorecursiveCoeff_isBigO_rpow_neg_half` |
| `Papers.arxiv_2505_09645.MellinDefs` | §2.1, §4 | `orthorecursiveSeq`, `partialSumStep` ($A$), `weightedSumStep` ($A_g$), `orthorecursiveKernel` ($g$), `multConv` ($\star$), `volterraKernel` ($k$), `modifiedMellin` ($g^*$), `halfLineMellin` ($\widetilde{F}$), `orthorecursiveMellin`, `orthorecursiveMellin_zero_eq_orthorecursiveKernel_zero`, `tendsto_orthorecursiveKernel_nhdsGT_zero`, `meromorphicNFOn_orthorecursiveMellin`, `analyticAt_orthorecursiveMellin_iff` |
| `Papers.arxiv_2505_09645.AltDigammaDefs` | §3.1–3.2 | `altDigammaSeries` ($D_\infty$), `tendsto_sum_altDigammaSeries`, `tendsto_sum_re_altDigammaSeries`, `tendsto_sum_im_altDigammaSeries`, `orthorecursiveMellin_eq_two_mul_altDigammaSeries`, `altDigammaSeries_conj`, `altDigammaSeries_sub_one`, `orthorecursiveZeroSet`, `orthorecursiveAlpha1` |
| `Papers.arxiv_2505_09645.VolterraIdentity` | §2.2–2.3 | `weightedSumStep_eq_partialSumStep_add_integral`, `weightedSumStep_eq_partialSumStep_add_multConv`, `modifiedMellin_orthorecursiveKernel_eq_orthorecursiveMellin`, `orthorecursiveMellin_neg_sub_asymp_isBigO` |
| `Papers.arxiv_2505_09645.VolterraResolvent` | §2.3 | `iteratedVolterraKernel`, `volterraResolvent` ($R$), `norm_volterraResolvent_le_two_mul`, `volterraResolvent_add_multConv_right`, `volterraResolvent_add_multConv_left`, `partialSumStep_eq_weightedSumStep_sub_multConv`, `volterraResolvent_ae_eq`, `volterraResolvent_unique`, `halfLineMellin_volterraKernel_eq`, `halfLineMellin_volterraResolvent_eq`, `meromorphicOn_one_sub_inv_orthorecursiveMellin_neg` |
| `Papers.arxiv_2505_09645.ResolventDecay` | §2.4–2.5 | `one_sub_inv_orthorecursiveMellin_neg_zero`, `analyticAt_one_sub_inv_orthorecursiveMellin_neg_zero`, `analyticOnNhd_inv_orthorecursiveMellin_of_zeroFree`, `volterraResolvent_isBigO_rpow`, `halfLineMellin_volterraResolvent_eq_of_zeroFree`, `partialSumStep_transfer_of_lt`, `partialSumStep_transfer_of_ge`, `partialSumStep_transfer` |
| `Papers.arxiv_2505_09645.SpectralBounds` | §3.1, §3.3–3.4 | `altDigammaSeries_asymp_isBigO`, `altDigammaSeries_real_neg_of_lt_zero`, `altDigammaSeries_real_sign_Ioo`, `altDigammaSeries_ne_zero_of_im_eq_zero`, `altDigammaSeries_im_lt_zero_of_re_le_zero`, `altDigammaSeries_im_gt_zero_of_re_le_zero`, `altDigammaSeries_im_ne_zero_of_re_le_zero`, `altDigammaSeries_ne_zero_of_re_le_zero`, vertical wall estimates along $\operatorname{Re}(z) \in \{1, 3/2, 2, 5/2\}$ |
| `Papers.arxiv_2505_09645.ContourLogDeriv` | §3.5–3.7 | `exists_pole_one_factor`, `pole_one_removable_extension`, `exists_ceiling_bound`, `orthorecursiveSegPath`, `integral_polygon_logDeriv`, `windingNumber_pentagon_eq_one_of_slit`, `argumentPrinciple_pentagon_boxes` |
| `Papers.arxiv_2505_09645.RoucheDisc` | §3.6 | `norm_altDigammaSeries_roucheCenter_lt`, `norm_altDigammaSeries_diff_sub_linear_lt`, `norm_roucheLinear_sub_altDigammaSeries_lt`, `exists_zero_altDigammaSeries_roucheBall` ($1.28 < \operatorname{Re}(\rho) < 1.43$, $0.98 < \operatorname{Im}(\rho) < 1.12$) |
| `Papers.arxiv_2505_09645.ZeroFreeStrip` | §3.5 | `altDigammaSeries_ne_zero_of_re_pos_le_one`, `orthorecursiveMellin_ne_zero_of_re_le_one`, `notMem_orthorecursiveZeroSet_of_re_le_one` |
| `Papers.arxiv_2505_09645.PrincipalZero` | §3.6 | `existsUnique_zero_altDigammaSeries_strip`, `existsUnique_simple_zero_altDigammaSeries_strip`, `existsUnique_zero_altDigammaSeries_lower_strip`, `existsUnique_simple_zero_altDigammaSeries_lower_strip`, `one_lt_orthorecursiveAlpha1`, `orthorecursiveAlpha1_lt_143_div_100`, `orthorecursiveAlpha1_lt_three_halves`, `notMem_orthorecursiveZeroSet_of_re_lt_alpha1`, `exists_mem_orthorecursiveZeroSet_re_eq_alpha1`, `orthorecursiveRho1` ($\rho_1$), `orthorecursiveRho1_meromorphicOrderAt`, `altDigammaSeries_orthorecursiveRho1_meromorphicOrderAt`, `conj_orthorecursiveRho1_meromorphicOrderAt`, `altDigammaSeries_conj_orthorecursiveRho1_meromorphicOrderAt` API |
| `Papers.arxiv_2505_09645.SpectralGap` | §3.7 | `altDigammaSeries_ne_zero_strip_three_halves_five_halves`, `existsUnique_zero_altDigammaSeries_strip_five_halves_seven_halves`, `orthorecursiveRho2` ($\rho_2$) API, `orthorecursiveAlpha1_add_one_lt_re_of_ne`, `exists_second_zero_gt_alpha1_add_one` ($\operatorname{Re}(\rho_2) > \alpha_1 + 1$) |
| `Papers.arxiv_2505_09645.RecurrenceBootstrap` | §2.5, §4–5 | `weightedSumStep_orthorecursiveSeq_nat`, `weightedSumStep_orthorecursiveSeq_isBigO_three_halves`, `weightedSumStep_orthorecursiveSeq_isBigO_neg_half`, `orthorecursiveBootstrapWeight`, `weightedSumStep_orthorecursiveSeq_nat_eq_sum_diff`, subcritical & supercritical recurrence bootstrap lemmas |
| `Papers.arxiv_2505_09645.OrthorecursiveMain` | §1, §2.5, §4–6 | `orthorecursive_transfer_piecewise`, `orthorecursive_transfer`, `orthorecursivePartialSum_isBigO_alpha1`, `orthorecursiveCoeff_isBigO_rpow_neg_two`, `orthorecursiveCoeff_isBigO_rpow_neg_three_halves`, `orthorecursivePartialSum_isBigO_rpow_neg_half`, `weightedSumStep_orthorecursiveSeq_nat_isBigO_rpow_neg_two`, `KalmyninKosenkoPrincipalPairConjecture`, `kalmyninKosenkoPrincipalPairConjecture_iff_sin`, `orthorecursivePartialSum_asymp_of_principalPair_witness`, `orthorecursivePartialSum_asymp_of_principalPairConjecture` |

## Verification

- Build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Module system: `lake exe module-system 'Papers.arxiv_2505_09645'`
- Axioms: `lake exe axioms --module 'Papers.arxiv_2505_09645'`
