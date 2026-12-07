# From Simplex Slicing to Sharp Reverse Hölder Inequalities (`arXiv:2505.00944`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `simplex-slicing.tex` (`arXiv:2505.00944`).

### 1. Sign typo in Webb's equality characterization (`simplex-slicing.tex`, Section 1.1, line 160)

* **Source statement**: In Section 1.1, following equation (2) (`f_{\sum a_j \cE_j}(0) \le \frac{1}{\sqrt{2}}` for unit vectors `a \in \mathbb{R}^{n+1}` with `\sum_{j=1}^{n+1} a_j = 0`), line 160 states:
  > *"for all unit vectors $a$ with $\sum a_j = 0$, with equality attained if and only if $a = \frac{e_j \pm e_k}{\sqrt{2}}$, for some $j \neq k$."*
* **Note**: For distinct indices $j \neq k$, the vector with the $+$ sign,
  $$a = \frac{e_j + e_k}{\sqrt{2}},$$
  has Euclidean norm $\|a\| = 1$, yet violates the centering constraint $\sum_{i=1}^{n+1} a_i = 0$ because $\sum_{i=1}^{n+1} a_i = \sqrt{2} \neq 0$ (geometrically, $a^\perp$ does not pass through the barycentre $\frac{1}{n+1}(1,\dots,1)$ of $\Delta_n$; probabilistically, $\E[\sum a_i \cE_i] = \sqrt{2} \neq 0$ and $\sum a_i \cE_i = (\cE_j + \cE_k)/\sqrt{2} > 0$ almost surely, so its density at $0$ vanishes). The intended sign pair is $\pm \frac{e_j - e_k}{\sqrt{2}}$ for $j \neq k$ (equivalently $\frac{e_j - e_k}{\sqrt{2}}$ as $(j,k)$ ranges over all ordered pairs with $j \neq k$).
* **Counterexample**: Formalized in `Papers.arxiv_2505_00944.webb_plus_sign_counterexample` (`Papers/arxiv-2505.00944/WebbSimplexSlicing.lean`), which proves for every $n \ge 1$ and $j \neq k$ that $a = (\sqrt{2})^{-1} (e_j + e_k)$ satisfies $\|a\| = 1$, $\sum_i a_i = \sqrt{2} \neq 0$, $\int x \, d(\mathrm{law}(\sum a_i \cE_i)) = \sqrt{2}$, `expLinearCombMeasure a = volume.withDensity (fun x ↦ ENNReal.ofReal (expLinearCombPDF a x))`, `expLinearCombMeasure a (Iic 0) = 0`, and `expLinearCombPDF a 0 = 0 < 1 / Real.sqrt 2`.
* **Formalized statement**: Equality in (2) holds at $a = \pm (e_j - e_k) / \sqrt{2}$ ($j \neq k$), proved in `Papers.arxiv_2505_00944.expLinearCombPDF_single_sub_single_zero`, `Papers.arxiv_2505_00944.webb_negative_moment_limit_extremizer`, and `Papers.arxiv_2505_00944.max_simplex_central_slice_volume_eq`.

## Source & Attribution

- **Title**: *From simplex slicing to sharp reverse Hölder inequalities*
- **Author(s)**: James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz
- **Copyright**: Copyright © 2026 James Melbourne, Michael Roysdon, Colin Tang, Tomasz Tkocz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.00944v2 (`arXiv:2505.00944v2`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

* **Compiled source**: `simplex-slicing.tex`
* **Barrel module**: `Papers/arxiv-2505.00944.lean` (namespace `Papers.arxiv_2505_00944`)

## Scope

All declarations in `Papers.arxiv_2505_00944` and all supporting `PaperLib` modules verify cleanly with zero `sorry`s under **standard Lean axioms only** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers all analytical definitions, lemmas, propositions, theorems, and corollaries in Sections 1–2 and the Appendix (`thm:Lp-L2`, `thm:Lp-L1`, `cor:Lp-Lq`, `lm:simple-crossings`, `lm:reduction`, `cor:Fra`, `lm:3crossings`, `lm:Lp-explicit`, `lm:low-moments`, `lm:power-functions`, `lm:large-t`, `lm:small-t`, eqs. (1), (2), (3), and `lm:Cp`), along with sharpness witnesses for every inequality (`laplaceMeasure 0 1`, `normTwoSidedExpMeasure 0`, and `(e_j - e_k) / √2` for `j ≠ k`) and a counterexample for the `+`-sign typo in `simplex-slicing.tex`, line 160 (`## Formalization Notes`).

Two points in the source text sit outside direct proof scope:
1. In Section 1.1 (eq. (2), `simplex-slicing.tex`, line 160), the uniqueness (*only-if*) part of Webb's equality characterization is cited from Webb (1996, `[W]`) rather than proved in the paper; this formalization proves the upper bound (`webb_expLinearCombPDF_zero_le`, `max_simplex_central_slice_volume`), exact attainment at `(e_j - e_k) / √2` (`j ≠ k`) via characteristic functions (`expLinearCombMeasure_single_sub_single`, `expLinearCombPDF_single_sub_single_zero`, `max_simplex_central_slice_volume_eq`), and the counterexample for `(e_j + e_k) / √2` (`webb_plus_sign_counterexample`).
2. Section 4 (*Final remarks*) contains open problems and numerical conjectures without theorems; none of those open conjectures are asserted.

## Paper Structure and Module Mapping

| Source Location | Paper Result | Lean Declaration(s) | Module |
|---|---|---|---|
| Sec. 1.1, eq. (1) & App. | Central section volume $\vol_{n-1}(\Delta_n \cap a^\perp)$ | `regularSimplex`, `scaledSimplex`, `centralHyperplane`, `expLinearCombPDF`, `simplex_central_slice_volume` | `SimplexDensity`, `SimplexVolume` |
| Sec. 1.1, lines 162–166 | $f(0) = \lim_{p \searrow -1} \frac{1+p}{2}\int \lvert x\rvert^p f(x)\,dx$ | `tendsto_negative_moment_at_zero_of_continuous_density` | `SimplexDensity` |
| Sec. 1.1, eqs. (2), (3) | Webb's bound, limit form, max slice & `(e_j - e_k)/√2` | `webb_expLinearCombPDF_zero_le`, `webb_negative_moment_limit_le`, `max_simplex_central_slice_volume`, `max_simplex_central_slice_volume_eq` | `WebbSimplexSlicing` |
| Sec. 1.2, lines 200–205 | Exponential tail decay & integrability on `(-1, ∞)` | `openSupportDensity`, `exists_exp_decay_openSupportDensity`, `integrable_abs_rpow_of_isLogConcave`, `integrable_log_abs_of_isLogConcave` | `LogConcaveMoments` |
| Sec. 1.2, `thm:Lp-L2` | Sharp $L_p$–$L_2$ reverse Hölder (`-1 < p ≤ 1`) | `reverseHolder_Lp_L2`, `reverseHolder_Lp_L2_sharp` | `ReverseHolderMain` |
| Sec. 1.2, lines 206–214 | Negative-moment bound & $f(0) \le 1/\sqrt{2}$ | `negative_moment_le_of_centered_logConcave_unit_var`, `origin_density_le_inv_sqrt_two`, `expLinearCombMeasure_negative_moment_le` | `ReverseHolderMain`, `WebbSimplexSlicing` |
| Sec. 1.2, `thm:Lp-L1` | Sharp $L_p$–$L_1$ reverse Hölder (`-1 < p ≤ 1` & `p ≥ 1`) | `reverseHolder_Lp_L1_le_one`, `reverseHolder_Lp_L1_ge_one`, `reverseHolder_Lp_L1_le_one_sharp`, `reverseHolder_Lp_L1_ge_one_sharp_le`, `reverseHolder_Lp_L1_ge_one_sharp_ge` | `ReverseHolderMain` |
| Sec. 1.2, `cor:Lp-Lq` | Sharp $L_p$–$L_q$ bound (`-1 < p ≤ 1 ≤ q ≤ p₀`) | `reverseHolder_Lp_Lq`, `reverseHolder_Lp_Lq_sharp` | `ReverseHolderMain` |
| Sec. 2.2, `lm:simple-crossings` & Remark | Reflected single crossing & smooth oscillating function | `not_hasWeakSignChangesOnIoi_neg_le_one_of_integral_eq_zero`, `exists_smooth_no_finite_signChanges_on_Icc` | `LogConcaveMoments` |
| Sec. 2.3, `lm:reduction` (eqs. (11), (12)) | Parameter matching & half-line convex dominance | `existsUnique_twoSidedExp_params`, `twoSidedExp_signPattern_of_ge`, `integral_convex_Ioi_le_twoSidedExp`, `integral_convex_Iio_le_twoSidedExp` | `TwoSidedExpParams`, `TwoSidedExpSign` |
| Sec. 2.3, `cor:Fra` & lines 511–519 | Fradelizi's convex bound & direct $f(0) \le 1/\sqrt{2}$ | `origin_le_twoSidedExp_zero`, `integral_convex_le_symmetricExp_openSupport`, `integral_convex_le_symmetricExp_origin`, `origin_density_le_inv_sqrt_two_of_fradelizi` | `FradeliziConvexBound`, `ReverseHolderMain` |
| App., `lm:Cp` | Tight localization $2.9414 < p_0 < 2.9415$ | `twoSidedExpPhaseTransition_mem_tight_Ioo` | `ReverseHolderMain` |
| Sec. 1.1, line 160 | Counterexample to `(e_j + e_k) / √2` equality case | `webb_plus_sign_counterexample` | `WebbSimplexSlicing` |

## Upstream Libraries Reused

* `PaperLib.Analysis.SignRegularity.CrossingInequalities`: finite sign-change / weak-sign-change predicates, single-crossing vanishing lemma, power-function Vandermonde crossing lemma (`lm:power-functions`).
* `PaperLib.Probability.Distributions.TwoSidedExponential.{Basic,HalfLine,LowMoments,Crossings,SubUnitBounds,PhaseTransition}`: two-sided exponential family `twoSidedExpMeasure`, normalized `normTwoSidedExpMeasure`, `expLpConst`, 3-crossing pattern (`lm:3crossings`), explicit moment formula (`lm:Lp-explicit`), monotonicity of low moments (`lm:low-moments`), sub-unit and super-unit reductions (`lm:large-t`, `lm:small-t`), and phase transition `twoSidedExpPhaseTransition`.
* `PaperLib.Geometry.IsotropicConvex.{LogConcaveDensity,LogConcaveIsotropic}` & `PaperLib.InformationTheory.Renyi.LogConcave`: canonical `IsLogConcaveDensity`, `IsCenteredDensity`, `IsLogConcaveMeasure`, Grünbaum's bound, exponential tail decay, and convolution log-concavity.
* `PaperLib.Geometry.Convex.PseudoCone.BoundaryMeasure`, `PaperLib.Analysis.SpecialFunctions.StirlingBinet`, `PaperLib.Analysis.Calculus.RadialPotential`: Hausdorff boundary/slice measures, Stirling–Binet `log Γ` bounds, convexity of negative powers.
* `TauCeti.Probability.Distributions.{Exponential.Basic,Laplace.Basic}` & `TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices`: standard exponential and Laplace laws, orthogonal hyperplane disintegration.
