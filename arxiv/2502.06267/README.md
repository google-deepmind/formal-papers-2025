# Periodic Optimal Regulation (`arXiv:2502.06267v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nir Gavish and Guy Katriel, *"Optimal regulation in a periodic environment: insights from a simple model"* (`arXiv:2502.06267v2`), compiled with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms.

## Formalization Notes

All formalizations in `Papers.arxiv_2502_06267` compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) relative to the source preprint Nir Gavish and Guy Katriel, *"Optimal regulation in a periodic environment: insights from a simple model"* (`arXiv:2502.06267v2`, `PeriodicControl_preprint.tex`). The items below record statement refinements, missing boundary conditions, and minor typographical slips encountered when formalizing the preprint literally, together with formal counterexamples and amended theorems.

### 1. Pointwise-limit normalization in `lemma:pc` (`PeriodicControl_preprint.tex`, lines 428–447)

- **Source statement**: Lemma `\label{lemma:pc}` states that if a sequence $\{\alpha_n\}_{n=1}^\infty \subset \mathcal{M}(T, \bar\eta)$ converges pointwise to a function $\alpha$, then $\alpha \in \mathcal{M}(T, \bar\eta)$ and $\lim_{n\to\infty} \Phi[\alpha_n] = \Phi[\alpha]$.
- **Note**: The pointwise limit $\beta$ of right-continuous monotone quasi-periodic functions need not be right-continuous; when an atom approaches $0^+$ from the right, $\beta(0) = 0$ can coexist with $\beta(0+) > 0$, so even $\beta(t) - \beta(0+)$ may shift by a constant relative to $\beta$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2502_06267.counterexample_lemma_pc_not_mem_M` (`BenchmarkExamples.lean`): under smooth regular data (`cosineInflow` with unit weight), `atomRightApproachSeq (1 / 2)` converges pointwise everywhere to `atomRightApproachLimit (1 / 2)`, which is not right-continuous at $\tfrac{1}{2}$ and hence not in `PeriodicStieltjes 1`.
  - `Papers.arxiv_2502_06267.counterexample_lemma_pc_rightLim_zero` (`BenchmarkExamples.lean`): `atomRightApproachSeq 0` converges pointwise to $\beta_0$ with $\beta_0(0) = 0$ and $\beta_0(0+) = 1$.
  - `Papers.arxiv_2502_06267.PeriodicStieltjes.rightNormalize` and `Papers.arxiv_2502_06267.tendsto_costFunctional_of_tendsto_pointwise` (`Existence.lean`): normalizing $\beta$ via $\tilde\beta(t) = \beta(t+) - \beta(0+)$ yields $\tilde\beta \in \mathcal{M}(T, \bar\eta)$ agreeing with $\beta$ a.e. and satisfying $\lim_{n\to\infty} \Phi[\alpha_n] = \Phi[\tilde\beta] = \Phi[\beta]$, preserving the proof of `\label{th:existence}`.

### 2. Threshold finiteness and active-support complement in `eq:etam` and `th:pos` (`PeriodicControl_preprint.tex`, lines 622–658)

- **Source statement**: Theorem `\label{th:pos}` defines
  $$\bar\eta_m \doteq \frac{1}{T}\int_0^T \sqrt{w(t)c(t)}\,dt \cdot \sup_{t \in [0, T)}\left[\frac{1}{\sqrt{w(t)c(t)}}\left(\delta + \frac{1}{2}\left[\ln \frac{c(t)}{w(t)}\right]'\right)\right] - \delta$$
  under Assumption `\label{a:reg}`, and states in part (ii) (line 645): *"If $\bar\eta < \bar\eta_m$ then $\Omega(\alpha_{opt})$ is a set of positive measure"* (while prose at lines 651–653 explains that holidays appear below threshold).
- **Note**:
  1. Under `\label{a:reg}` (lines 523–533), $c$ and $w$ are absolutely continuous and differentiable outside a countable exceptional set, so $[\ln(c/w)]'$ is guaranteed to exist only on `logRatioDiffSet T c w` $\subseteq [0, T)$ and the supremum need not be finite without an additional $C^1$ / bounded-derivative assumption.
  2. Literally stated, $0 < \operatorname{vol}(\Omega(\alpha_{\mathrm{opt}}))$ holds unconditionally for every $\bar\eta > 0$ (`activeSupport_measure_pos`), whereas the converse characterization for $\bar\eta < \bar\eta_m$ is that holidays have strictly positive measure ($\Omega(\alpha_{\mathrm{opt}}) \neq \mathbb{R}$).
- **Resolution**:
  - `Papers.arxiv_2502_06267.etaBarThreshold` (`PositiveThreshold.lean`) defines $\bar\eta_m$ in `EReal` over `logRatioDiffSet T c w`, with real coercion `etaBarThresholdReal` under `BddAbove` (verified automatically under `ContDiff ℝ 1` in `bddAbove_thresholdQuotient_of_contDiff`).
  - `Papers.arxiv_2502_06267.activeSupport_measure_pos`, `Papers.arxiv_2502_06267.activeSupport_ne_univ_of_lt_etaBarThreshold`, and `Papers.arxiv_2502_06267.optControl_of_lt_etaBarThreshold` (`PositiveOptimizer.lean`) establish both positive measure of $\Omega(\alpha_{\mathrm{opt}})$ and positive measure of the holiday complement $\mathbb{R} \setminus \Omega(\alpha_{\mathrm{opt}})$ (and $[0, T) \setminus \Omega(\alpha_{\mathrm{opt}})$) when $\bar\eta < \bar\eta_m$.

### 3. §3.2 Cosine period notation and Cauchy–Schwarz equality remark (`PeriodicControl_preprint.tex`, lines 586, 660–682)

- **Period notation in §3.2 Example (lines 660–665 vs `\label{ex:1}` at line 586)**: Example 3.2 writes $c(t) = 1 - 0.9\cos(t)$ (period $2\pi$, missing the $2\pi$ factor present in `\label{ex:1}` where $T = 1$); both inflows are formalized as `cosineInflow` ($T = 1$) and `cosineInflowUnitFreq` ($T = 2\pi$) in `BenchmarkExamples.lean`, with the positive-regime threshold bound `cosineInflow_etaBarThresholdReal_lt` ($< 300$) and witness `cosineInflow_posOptimizer_at_300` in `PositiveComparison.lean`.
- **Cauchy–Schwarz equality remark (line 677)**: After establishing the Cauchy–Schwarz inequality for $\Phi_{\min}$ (`posOptimizer_cost_le_cauchySchwarz`) with equality iff $c/w$ is constant (`posOptimizer_cost_eq_cauchySchwarz_iff`), line 677 states *"in which case $\eta_{opt} = \bar\eta$ is constant"*. That additional conclusion does not follow from $c/w = \mathrm{const}$ alone when $w$ varies periodically, because $\hat\eta$ in `\label{eq:hateta}` still depends on $\sqrt{w(t)c(t)}$:
  - `Papers.arxiv_2502_06267.counterexample_const_costRatio_nonconst_optControl` (`PositiveComparison.lean`): taking $c = w = \mathrm{cosineInflow}$ ($T = 1$, $\delta = 1$) gives $c(t)/w(t) \equiv 1$ everywhere under `IsRegularData`, yet $\Omega(\alpha_{\mathrm{opt}}) \neq \mathbb{R}$ for $\bar\eta = 1$ and $\alpha_{\mathrm{opt}}(\tfrac{1}{4}) \neq 20 \cdot \tfrac{1}{4}$ for $\bar\eta = 20$.
  - `Papers.arxiv_2502_06267.optControl_eq_linear_of_const_data` (`PositiveComparison.lean`): proves the sharp amended statement under the additional hypothesis that $w$ (and hence $c$) is constant, giving $\bar\eta_m = 0$, $\hat\eta \equiv \bar\eta$, and $\alpha_{\mathrm{opt}}(t) = \bar\eta t$ for all $\bar\eta > 0$.

### 4. Boundary condition and uniform threshold in `prop:sd` (`PeriodicControl_preprint.tex`, lines 972–982, 1973–2012)

- **Source statement**: Proposition `\label{prop:sd}` assumes $w \equiv 1$ and a point $t^* \in (0, T]$ such that $c$ is strictly increasing on $(0, t^*)$ and on $(t^*, T)$ with a downward jump $c(t^*+) < c(t^*-)$, and concludes that for sufficiently small $\bar\eta > 0$, $\alpha_{\mathrm{opt}}$ is a periodic Dirac atom at $t^* + \mathbb{Z}T$.
- **Note**:
  1. When $t^* < T$, the proof (line 1974) invokes translation invariance to shift $t^*$ to $T$, mapping the periodic boundary point $T \equiv 0 \pmod{T}$ to the interior point $s_0 = T - t^* \in (0, T)$. Strict monotonicity on $(0, T)$ of the shifted profile $\tilde c(s) = c(s + t^*)$ requires the period-boundary compatibility condition $c(T^-) \le c(0^+)$ (automatic when $t^*$ is the unique discontinuity of $c$ in $(0, T]$, since then $c(T^-) = c(T^+) = c(0^+)$). Without $c(T^-) \le c(0^+)$, an upward jump across the period seam at $0 \equiv T \pmod T$ can dominate the downward jump at $t^*$.
  2. The proof at lines 1993–2011 checks pointwise positivity of the right-hand side of `\label{eq:cx}` for each $t \in (0, T)$ rather than establishing a positive uniform lower bound $\eta_0 > 0$ independent of $t \in (0, T)$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2502_06267.counterexample_prop_sd_missing_boundary_cond` and `Papers.arxiv_2502_06267.counterexample_prop_sd_for_all_etaBar` (`SingleJumpAtom.lean`): `propSdCounterInflow` satisfies `IsPiecewiseRegularData 1 ...`, is strictly increasing on $(0, \tfrac{1}{2})$ and $(\tfrac{1}{2}, 1)$ with a downward jump $\tfrac{5}{4} < \tfrac{3}{2}$ at $t^* = \tfrac{1}{2}$, yet has $c(0^+) = 1 < \tfrac{45}{4} = c(1^-)$, and the pure atom at $\tfrac{1}{2}$ fails optimality for every $\bar\eta > 0$.
  - `Papers.arxiv_2502_06267.exists_uniform_pos_singleAtomThresholdLog` (`SingleJumpAtom.lean`): supplies the missing uniform positive lower bound $\eta_0 > 0$ via boundary asymptotics as $t \to 0^+$ and $t \to T^-$ combined with interior compactness.
  - `Papers.arxiv_2502_06267.optControl_eq_atomAt_of_small_etaBar` and `Papers.arxiv_2502_06267.optControl_eq_atomAt_of_unique_jump` (`SingleJumpAtom.lean`): establish the sharp amended result under $t^* = T \vee c(T^-) \le c(0^+)$ and verify that uniqueness of the jump in $(0, T]$ implies this condition automatically (`sawtoothDownInflow_pure_atom_for_small_etaBar`).

### 5. Strict vs. non-strict inequality in `conj:1` (`PeriodicControl_preprint.tex`, lines 2095–2100)

- **Source statement**: Conjecture `\label{conj:1}` states $\mu_{\alpha_{\mathrm{opt},\bar\eta_1}}([t, s)) \le \mu_{\alpha_{\mathrm{opt},\bar\eta_2}}([t, s))$ for all $t < s$ and $0 < \bar\eta_1 < \bar\eta_2$, and immediately continues: *"or, equivalently $\alpha_{opt,\bar\eta_1}(s) - \alpha_{opt,\bar\eta_1}(t) < \alpha_{opt,\bar\eta_2}(s) - \alpha_{opt,\bar\eta_2}(t)$."*
- **Note**: Measure domination $\mu_{\alpha_1} \le \mu_{\alpha_2}$ is equivalent to non-strict increment domination $\alpha_1(s) - \alpha_1(t) \le \alpha_2(s) - \alpha_2(t)$ (`PeriodicStieltjes.measure_le_iff_sub_le`), whereas global strict measure inequality holds on $[0, T]$ ($\mu_{\alpha_{\mathrm{opt},\bar\eta_1}} < \mu_{\alpha_{\mathrm{opt},\bar\eta_2}}$, proved in `measure_lt_of_conjecture`). Whenever $\Omega(\alpha_{\mathrm{opt},\bar\eta_2}) \neq \mathbb{R}$, both increments vanish on any interval $(t, s)$ inside a holiday of $\alpha_{\mathrm{opt},\bar\eta_2}$.
- **Counterexamples**:
  - `Papers.arxiv_2502_06267.counterexample_conjecture_strict_lt` (`Conjecture.lean`): unconditional piecewise-regular counterexample on `sawtoothDownInflow` where non-strict domination holds for $0 < \bar\eta_1 < \bar\eta_2 < \eta_0$ while both increments vanish on $[\tfrac{1}{8}, \tfrac{1}{4}]$.
  - `Papers.arxiv_2502_06267.counterexample_conjecture_strict_lt_regular` (`Conjecture.lean`): conditional smooth `IsRegularData` counterexample on `(1, cosineInflow, cosineInflow)` with $\delta = 1$, $\bar\eta_1 = \tfrac{1}{2}$, $\bar\eta_2 = 1$.

### 6. Minor typographical slips (no proof impact)

- Line 68: integrand in `\bar{S}` prints $w(t)\tilde{S}(\tau)$ rather than $w(\tau)\tilde{S}(\tau)$.
- Lines 190–191: kernel factor prints $e^{-[\bar\eta+\delta T]}$ for $e^{-(\bar\eta+\delta)T}$.
- Line 542: dummy integration variable duplicates $t$ in `\int_0^t \eta_{opt}(t)dt`.
- Line 1545: inner integral writes $dt$ in place of $dr$.

## Source & Attribution

- **Title**: *Optimal regulation in a periodic environment: insights from a simple model*
- **Author(s)**: Nir Gavish, Guy Katriel
- **Copyright**: Copyright © 2025 Nir Gavish, Guy Katriel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06267 (`arXiv:2502.06267v2`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Open Conjecture Handling

- **Analytical scope**: Every formalizable mathematical definition, assumption, lemma, proposition, theorem, corollary, and analytical benchmark example in Sections 1–5 and Appendix A of `PeriodicControl_preprint.tex` (`arXiv:2502.06267v2`) is formalized in `Papers.arxiv_2502_06267` under standard Lean axioms.
- **Open effort-monotonicity conjecture**: Following Section 5 of the paper, the open conjecture is represented cleanly as named `Prop` predicates (`MonotoneEffortConjecture` and `UniversalMonotoneEffortConjecture` in `Conjecture.lean`) rather than axiomatized. Observations (1)–(3) are proved conditionally under `MonotoneEffortConjecture`, the autonomous constant-data case is proved unconditionally (`monotoneEffortConjecture_const`), and counterexamples refuting the printed strict-$<$ reformulation on holiday intervals are proved unconditionally (`counterexample_conjecture_strict_lt`, `counterexample_conjecture_strict_lt_regular`).
- **Source statement refinements**: Five minor statement/hypothesis refinements relative to the literal preprint text (Helly pointwise-limit normalization in `lemma:pc`, extended-real threshold & active-support complement in `eq:etam`/`th:pos`, constant-$w$ condition in the §3.2 Cauchy–Schwarz remark, period-boundary condition $c(T^-) \le c(0^+)$ and uniform lower bound in `prop:sd`, and non-strict inequality in `conj:1`) are documented in `## Formalization Notes`, each accompanied by formal counterexamples and amended theorems under standard Lean axioms.
- **Computational scripts and figures**: Numerical figures (Figures 1–6) and the finite-difference MATLAB/SQP discretization section (`\section{Numerical methods}`, `PeriodicControl_preprint.tex`, lines 2131–2166) are numerical implementation notes outside the scope of this formalization; the analytical inflow profiles plotted in those figures (`cosineInflow`, `sawtoothDownInflow`, `sawtoothUpInflow`, `stepInflow`, `tentJumpInflow`) are fully formalized and verified.

## Carriers & Upstream Reuse

- **Effort profiles & measures**: `PeriodicStieltjes T` wraps Mathlib's `StieltjesFunction ℝ` with $\alpha(0) = 0$ and $\alpha(t + T) = \alpha(t) + \alpha(T)$, using `StieltjesFunction.measure` and `Measure.support` for $\mu_\alpha$ and $\Omega(\alpha)$.
- **Upstream foundations**: Reuses `PaperLib.Analysis.BoundedVariation.Helly.Selection` (Helly selection for monotone sequences) and `TauCeti` modules `TauCeti.Analysis.Calculus.PeriodicDeriv`, `TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp`, `TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing`, and `TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun`.

## Module Overview

- `Papers/arxiv_2502_06267.lean`: Root export module importing all 16 submodules.
- `Papers/arxiv_2502_06267/Defs.lean`: `PeriodicStieltjes`, `IsExistenceData` (`a:eu`), `IsRegularData` (`a:reg`), `IsPiecewiseRegularData` (`a:pc`), `costRatio`, `jumpDiscontinuitySet`/`upwardJumps`/`downwardJumps` (`eq:D`), `stateOp` (`eq:spex0`), `periodicKernel` (`eq:spex1`), `costFunctional` (`eq:dPhi`), and `IsOptimal` (`prob:main`).
- `Papers/arxiv_2502_06267/ODEFoundation.lean`: Forward/adjoint positivity, `ode_periodic_unique`, `ode_asymptotic_stability`, `ode_cesaro_average`, `resource_extraction_identity` (Appendix A), `PeriodicStieltjes.shift`, `PeriodicStieltjes.atomAt`, and regularity/countability helpers.
- `Papers/arxiv_2502_06267/Existence.lean`: Convex variations (`effortPath`, `costFunctional_convexComb_lt`, `lemma:convexity`), `PeriodicStieltjes.rightNormalize`, `tendsto_costFunctional_of_tendsto_pointwise` (repaired `lemma:pc`), and `existsUnique_optimal` / `optControl` (`th:existence`).
- `Papers/arxiv_2502_06267/FirstOrder.lean`: `firstOrderH`, `firstOrderPsi` (`eq:psie`), `firstOrderPsi_periodic` (`lemma:hprop`), `isOptimal_iff_integral_firstOrderH_le` (`lemma:pre1`), Stieltjes integration by parts, and `isOptimal_iff_activeSupport_subset_argmax` (`lemma:bh1`).
- `Papers/arxiv_2502_06267/Identities.lean`: `quadraticIdentityConst`, `quadratic_identity` (`lemma:kid`, `eq:bi`), `integral_identity` / `integral_identity_of_primitive` (`lemma:identity`), and low-effort concentration `activeSupport_subset_lowEffortNearMaxSet` (`prop:eta0`, `eq:deff`).
- `Papers/arxiv_2502_06267/RegularityContinuity.lean`: One-sided switching limits, `optControl_firstOrderH_right_nonneg` / `optControl_firstOrderH_left_nonpos` (`lemma:htp`), `regAuxRho` (`eq:reg`), active-support continuity (`lemma:ht0`), and perfectness on open sets (`lemma:perfect`).
- `Papers/arxiv_2502_06267/RegularityDifferentiability.lean`: `regAuxRhoDeriv`, `optControl_hasDerivAt_of_two_sided_limit` (`lemma:diff`), `ac_of_continuousOn_hasDerivAt_off_countable` (`lemma:j`), `nonRightLimitPoints`/`nonLeftLimitPoints` (`lemma:top`), and `optControl_ac_on_subinterval` / `optControl_ac_of_isRegularData` (`lemma:diff2`).
- `Papers/arxiv_2502_06267/StateRepresentation.lean`: `optStateMultiplier`, `optControl_stateOp_ae_eq_on_activeSupport` (`lemma:srep`), `notMem_activeSupport_of_mem_upwardJumps`, and jump identities at $D_-$ (`th:discont` parts (ii)–(iii)).
- `Papers/arxiv_2502_06267/BenchmarkExamples.lean`: Concrete inflow profiles (`cosineInflow` `ex:1`, `cosineInflowUnitFreq`, `sawtoothDownInflow` `eq:ceeo`, `sawtoothUpInflow` `eq:ceeo1`, `stepInflow` `eq:cee`, `tentJumpInflow` `eq:ce2`), jump-set proofs, and pointwise-limit counterexamples (`atomRightApproachSeq`, `counterexample_lemma_pc_not_mem_M`, `counterexample_lemma_pc_rightLim_zero`).
- `Papers/arxiv_2502_06267/ExplicitFormula.lean`: `etaStar` (`eq:etaopt1`/`eq:ef1`), `optControl_piecewise_explicit_deriv` (`lemma:am`), `optControl_discontinuous_characterization` (`th:discont`), `mainLambda`/`etaOpt`/`optControl_continuous_characterization` (`th:main`), and benchmark instantiations.
- `Papers/arxiv_2502_06267/PositiveThreshold.lean`: `hatEta` (`eq:hateta`), `thresholdQuotient`, `logRatioDiffSet`, `etaBarThreshold`, `etaBarThresholdReal` (`eq:etam`), and `bddAbove_thresholdQuotient_of_contDiff`.
- `Papers/arxiv_2502_06267/PositiveOptimizer.lean`: `optControl_deriv_ae_eq_hatEta_of_ae_pos` (`cor:pos0`), `hatAlpha` & `optControl_deriv_ae_eq_hatEta_of_hatEta_ae_pos` (`lemma:pos1`), `optControl_of_gt_etaBarThreshold` / `optControl_of_gt_etaBarThresholdReal` (`th:pos` (i)), `activeSupport_measure_pos` (`th:pos` (ii)), and `activeSupport_ne_univ_of_lt_etaBarThreshold` / `optControl_of_lt_etaBarThreshold`.
- `Papers/arxiv_2502_06267/PositiveComparison.lean`: `posOptimizer_cost_le_cauchySchwarz` / `posOptimizer_cost_eq_cauchySchwarz_iff` (`eq:optval`), `optControl_eq_linear_of_const_data`, `counterexample_const_costRatio_nonconst_optControl`, and `cosineInflow` positive-regime proofs (`cosineInflow_posOptimizer_at_300`).
- `Papers/arxiv_2502_06267/HighEffortAsymptotics.lean`: Explicit $O(1/\bar\eta)$ bound and uniform limit as $\bar\eta \to \infty$ (`tendstoUniformly_optControl_div_high_effort_bound`, `tendstoUniformly_optControl_div_high_effort`, §3.3 Proposition).
- `Papers/arxiv_2502_06267/SingleJumpAtom.lean`: `singleAtomThresholdRatio`, `singleAtomThresholdLog` (`eq:cx`), uniform positivity (`exists_uniform_pos_singleAtomThresholdLog`), repaired `optControl_eq_atomAt_of_small_etaBar` (`prop:sd`), `optControl_eq_atomAt_of_unique_jump`, `sawtoothDownInflow_pure_atom_for_small_etaBar`, and counterexample `counterexample_prop_sd_missing_boundary_cond`.
- `Papers/arxiv_2502_06267/Conjecture.lean`: Stieltjes measure-domination equivalences, `MonotoneEffortConjecture`, `UniversalMonotoneEffortConjecture` (`conj:1`), conditional Observations (1)–(3), `monotoneEffortConjecture_const`, and strict-$<$ counterexamples (`counterexample_conjecture_strict_lt`, `counterexample_conjecture_strict_lt_regular`).

## Verification

Build, lint, module-system compliance, and axiom audits (executed on the target root module):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2502_06267'
lake exe axioms --module 'Papers.arxiv_2502_06267'
```
