# Point Process Approach to the Winner Problem (`arXiv:2503.02473`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Youri Davydov and Vladimir Rotar, *"Point Process Approach to the Winner Problem"* (`arXiv:2503.02473`), built on `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Point Process Approach to the Winner Problem*
- **Author(s)**: Youri Davydov, Vladimir Rotar
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.02473 (`arXiv:2503.02473v1`); arXiv math.PR (2025), 2025-03-04
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and counterexamples are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero custom or external `megatheorem` axioms.

The formalization covers all mathematical content of `main.tex` under the following documented conventions and repaired statement hypotheses:

1. **Ladder process representation (`SkorokhodD01`)**: In Section 3 (`main.tex:298`), $L(\kappa)(t) = \max\{x \mid (s, x) \in \kappa,\, s \ge t\}$ is non-increasing and left-continuous with right limits (càglàd). `ladderFunctional` maps $\kappa$ to the time-reversed càdlàg path $u \mapsto L(\kappa)(1 - u)$ in `ProbabilityTheory.SkorokhodD01`; time reversal $u \mapsto 1 - u$ is a homeomorphism between càglàd paths and $\mathcal{D}[0, 1]$ preserving Skorokhod $J_1$ convergence.
2. **Test-function normalization in `uniformVagueError`**: In (2.6), `uniformVagueError` takes the supremum over $f \in C_c(\mathbb{R}_+, \mathbb{R})$ supported in $[t, \infty]$ satisfying $\lvert f(x) \rvert \le 1$, making $\Delta_n(t)$ finite-valued and strictly implying uniform vague convergence along slices (`sliceVague_of_conditionH2`; see Formalization Note 4).
3. **Repaired hypotheses and source discrepancy notes**: Four unguarded statements in the preprint fail as written (Remark 1 non-atomicity under $\mathbf{H_1}$; Proposition 4 and Corollary 3 when $\gamma(\mathbb{R}_+) < \infty$, plus non-atomicity of $\mu$ for the ladder process $L$; the sign $t^\alpha$ vs. $t^{-\alpha}$ at `main.tex:492`; and unrestricted uniform vague convergence (2.6) under $\mathbf{H_1} \wedge \mathbf{H_3}$). Each is accompanied by a compiling counterexample and a repaired unconditional proof of the paper's target theorems; see [Formalization Notes](#formalization-notes).
4. **Generalizations beyond the preprint**: Theorem 2 (`tendsto_empiricalPointProcess_of_conditionH1_conditionH2`), Corollary 3(b)–(c) (`tendsto_maxFin_of_conditionH1_conditionH2`, `tendsto_ladder_of_conditionH1_conditionH2`), and Theorem 5 (`tendsto_argmaxReal_of_conditionH1_conditionH3_general`) do not require non-atomicity of $\mathcal{P}_{n,j}$ (except for tie-breaking in discrete `argmaxFin` under $\mathbf{H_2}$) or strict monotonicity of $F_j$, and the Section 5 Laplace bound (5.7) is proved for arbitrary locally finite limit measures $\gamma$ without Pareto specialization.

## Module Inventory

| Module | Source section | Key declarations |
| :--- | :--- | :--- |
| [Papers/arxiv-2503.02473.lean](Papers/arxiv_2503_02473/) | Umbrella | Exports all 13 modules below |
| [Basic.lean](Papers/arxiv_2503_02473/Basic.lean) | Sec. 2 ((2.1), (2.2), Remark 1, (2.4), (2.5)–(2.6), $\zeta_n$) | `RPlus`, `ConditionH1`, `partialWeightRatio`, `tendsto_sum_le_iff_of_nullSingleton`, `exists_conditionH1_atomic`, `uniformVagueError`, `ConditionH2`, `empiricalPointProcess` |
| [VagueEquivalence.lean](Papers/arxiv_2503_02473/VagueEquivalence.lean) | Sec. 2 ((2.4)) | `tendsto_vague_of_tendsto_tailSet`, `tendsto_vague_iff_tendsto_tailSet_of_nullSingleton`, `tendsto_vague_iff_tendsto_Ico_top_of_nullSingleton` |
| [PointProcessLimit.lean](Papers/arxiv_2503_02473/PointProcessLimit.lean) | Sec. 2 Theorem 2 & Sec. 5 Lemma 6 | `approxIntensityMeasure`, `limitIntensityMeasure`, `tendsto_approxIntensityMeasure_of_conditionH1_conditionH2`, `poissonPointProcessLaw`, `laplace_poissonPointProcessLaw`, `tendsto_laplace_empiricalPointProcess`, `tendsto_empiricalPointProcess_of_conditionH1_conditionH2` |
| [WinnerProcess.lean](Papers/arxiv_2503_02473/WinnerProcess.lean) | Sec. 3 ($M, A, L$) | `maxFin`, `argmaxFin`, `maxFunctional`, `argmaxFunctional`, `ladderStep`, `ladderFunctional`, `measurable_maxFunctional`, `measurable_argmaxFunctional`, `measurable_ladderFunctional`, `bumpTimeChange` |
| [Continuity.lean](Papers/arxiv_2503_02473/Continuity.lean) | Sec. 3 (`main.tex:301-303`) | `IsSimpleDistinctConfig`, `continuousAt_maxFunctional`, `continuousAt_argmaxFunctional`, `ae_isSimpleDistinctConfig_poissonPointProcessLaw` |
| [LadderContinuity.lean](Papers/arxiv_2503_02473/LadderContinuity.lean) | Sec. 3 (`main.tex:301-303`) | `continuousWithinAt_ladderFunctional` |
| [DistinctValueContinuity.lean](Papers/arxiv_2503_02473/DistinctValueContinuity.lean) | Sec. 3 (`main.tex:301-303`) | `IsSimpleDistinctValueConfig`, `ae_continuousAt_maxFunctional_poissonPointProcessLaw`, `ae_continuousAt_argmaxFunctional_poissonPointProcessLaw`, `ae_continuousWithinAt_ladderFunctional_poissonPointProcessLaw` |
| [WinnerLaw.lean](Papers/arxiv_2503_02473/WinnerLaw.lean) | Sec. 3 Corollary 3, Tail Law (`main.tex:322`), Proposition 4 | `tendsto_map_of_tendsto_of_ae_continuousWithinAt`, `tendsto_argmaxFin_of_conditionH1_conditionH2`, `tendsto_maxFin_of_conditionH1_conditionH2`, `tendsto_ladder_of_conditionH1_conditionH2`, `prob_maxFunctional_le`, `law_argmaxFunctional_of_finite`, `exists_finite_law_argmaxFunctional_ne`, `law_argmaxFunctional_eq` |
| [HazardCondition.lean](Papers/arxiv_2503_02473/HazardCondition.lean) | Sec. 4 ((4.1)–(4.2), $\mathbf{H_3}$, monotone invariance, Pareto $\gamma$) | `cdfSeq`, `negLogCdf`, `ConditionH3`, `conditionH3_comp_strictMono`, `argmaxSet_comp_strictMono`, `paretoIntensityMeasure`, `paretoIntensityMeasure_tailSet` |
| [WinnerTheorem.lean](Papers/arxiv_2503_02473/WinnerTheorem.lean) | Sec. 4 ((4.6)–(4.7), Theorem 5 reduction) | `rescaledRPlusSeq`, `rescaledSeq`, `tendsto_uniformTailError_of_conditionH3`, `tendsto_uniformLipschitzVagueError_of_conditionH3`, `tendsto_sliceVague_of_conditionH3`, `conditionH2_of_conditionH3`, `tendsto_empiricalPointProcess_of_conditionH1_conditionH3`, `tendsto_argmax_of_conditionH1_conditionH3_of_law` |
| [MainTheorem.lean](Papers/arxiv_2503_02473/MainTheorem.lean) | Sec. 4 Theorem 5 & general $r$ reduction | `argmaxFinReal`, `tendsto_argmax_rescaled_of_conditionH1_conditionH3`, `tendsto_argmax_of_conditionH1_conditionH3`, `tendsto_argmaxReal_of_conditionH1_conditionH3`, `tendsto_argmaxReal_of_conditionH1_conditionH3_general`, `tendsto_argmax_of_conditionH1_conditionH3_general`, `tendsto_maxFin_of_conditionH1_conditionH3`, `tendsto_ladder_of_conditionH1_conditionH3` |
| [ErrataCounterexamples.lean](Papers/arxiv_2503_02473/ErrataCounterexamples.lean) | Sec. 3 & Sec. 4 errata | `lebesgueUnit`, `conditionH1_ones`, `not_exists_measure_tailSet_eq_rpow_pos`, `not_exists_measure_Ico_top_eq_rpow_pos`, `exists_conditionH1_conditionH2_finite_not_tendsto_maxFin` |
| [UniformVagueErratum.lean](Papers/arxiv_2503_02473/UniformVagueErratum.lean) | Sec. 2 & Sec. 4 erratum | `exists_conditionH1_conditionH3_not_tendsto_uniformVagueError` |

## Verification

Verified on frozen `HEAD` via:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_02473'
lake exe axioms --module 'Papers.arxiv_2503_02473'
```

## Formalization Notes

Formalization notes for Youri Davydov and Vladimir Rotar, *"Point Process Approach to the Winner Problem"* (`arXiv:2503.02473`, 2025-03-04, `main.tex`). All counterexamples and repaired theorems compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Remark 1: $\mathbf{H_1}$ Does Not Force $\mu$ to Be Non-Atomic (`main.tex:211-217`)

- **Compiled statement (`main.tex:211-217`)**: Remark 1 asserts that condition (2.1) ($d_n = \sum_{j=1}^n c_{n,j} \to \infty$ and $\max_{j \le n} c_{n,j} / d_n \to 0$) implies that the weak limit $\mu$ of $\mu_n = \sum_{j=1}^n \frac{c_{n,j}}{d_n} \delta_{\{j/n\}}$ in (2.2) is non-atomic, and concludes that (2.2) is equivalent to $\frac{1}{d_n}\sum_{j \le nt} c_{n,j} \to \mu([0, t])$ for every $t \in [0, 1]$.
- **Discrepancy and counterexample**: Because $j/n$ scales by $n^{-1}$ while $d_n$ can grow sublinearly in $n$, weights concentrated on $o(n)$ indices can satisfy (2.1) yet converge weakly to an atomic measure. In [Basic.lean](Papers/arxiv_2503_02473/Basic.lean), `Papers.arxiv_2503_02473.exists_conditionH1_atomic` sets $c_{n,j} = 1$ for $1 \le j \le \lfloor \sqrt{n} \rfloor + 1$ and $c_{n,j} = n^{-2}$ for $j > \lfloor \sqrt{n} \rfloor + 1$: this array satisfies `ConditionH1` with limit $\mu = \delta_{\{0\}}$ (`¬ NullSingletonClass (δ₀ : Measure I)`), and `partialWeightRatio c n 0 = 0` fails to converge to $\delta_{\{0\}}([0, 0]) = 1$.
- **Repaired theorem**: Assuming $\mu$ is non-atomic (`NullSingletonClass (μ : Measure I)`), `Papers.arxiv_2503_02473.tendsto_sum_le_iff_of_nullSingleton` (`Basic.lean`) proves the equivalence between weak convergence `μ_n ⟹ μ` and pointwise convergence `partialWeightRatio c n t → μ([0, t])` for all $t \in [0, 1]$.

### 2. Corollary 3 and Proposition 4 When $\gamma(\mathbb{R}_+) < \infty$ (`main.tex:304-315, 324-354`)

- **Compiled statements (`main.tex:304-315, 324-354`)**:
  - Proposition 4 (`main.tex:324-354`) states without assuming $\gamma(\mathbb{R}_+) = \infty$ that $\mathcal{L}(A(\zeta)) = \mu$, and its proof (`main.tex:329-342, 347`) asserts for finite $m = \gamma(\mathbb{R}_+) < \infty$ that the compound Poisson process $\pi = \sum_{j=1}^\tau \delta_{(Y_j, Z_j)}$ has $\mathcal{L}(A(\pi)) = \mu$.
  - Corollary 3 (`main.tex:304-315`) states under all hypotheses of Theorem 2 (which allow $\gamma(\mathbb{R}_+) < \infty$ and do not assume $\mu$ is non-atomic) that $\mathrm{argmax}_{j \le n}\{X_{n,j}\} \Longrightarrow A(\zeta)$, $\max_{j \le n}\{X_{n,j}\} \Longrightarrow M(\zeta)$, and $L(\zeta_n) \Longrightarrow L(\zeta)$.
- **Discrepancy and counterexamples**:
  - When $m = \gamma(\mathbb{R}_+) < \infty$, the Poisson process $\zeta$ is empty with probability $e^{-m} > 0$ (`τ = 0`), on which the functionals $M(\zeta)$ and $A(\zeta)$ fail to be continuous in $\mathbb{K}$ (for instance, $\delta_{(t, 1/n)} \to 0$ vaguely in $\mathbb{K}$ while $1/n \to 0 \notin \mathbb{R}_+$ and $A(\delta_{(t, 1/n)}) = t$). In [WinnerLaw.lean](Papers/arxiv_2503_02473/WinnerLaw.lean), `Papers.arxiv_2503_02473.law_argmaxFunctional_of_finite` computes the exact finite-intensity law $e^{-m}\delta_{\{0\}} + (1 - e^{-m})\mu$, and `Papers.arxiv_2503_02473.exists_finite_law_argmaxFunctional_ne` constructs an explicit counterexample with $\mu = \mathrm{Leb}[0, 1]$ and $\gamma = \mathrm{Unif}[1, 2]$ ($m = 1$) where $\mathcal{L}(A(\zeta)) \ne \mu$.
  - For Corollary 3, [ErrataCounterexamples.lean](Papers/arxiv_2503_02473/ErrataCounterexamples.lean) (`Papers.arxiv_2503_02473.exists_conditionH1_conditionH2_finite_not_tendsto_maxFin`) constructs unit weights ($c_{n,j} = 1$, $\mu = \mathrm{Leb}[0, 1]$) and independent non-atomic variables $X_{n,j}$ with distribution $Q_{n,j} = n^{-1}\mathrm{Unif}[1, 2] + (1 - n^{-1})\mathrm{Unif}[1/(2n), 1/n]$ satisfying `ConditionH1`, `ConditionH2`, and $\gamma(\{+\infty\}) = 0$ with finite atomless intensity $\gamma = \mathrm{Unif}[1, 2]$ ($\gamma(\mathbb{R}_+) = 1 < \infty$), for which $\mathbb{P}(\max_{j \le n} X_{n,j} \le 1/n) \ge e^{-2}$ and $\max_{j \le n} X_{n,j}$ has no weak limit in `ProbabilityMeasure RPlus`.
- **Repaired theorems**: Adding the infinite-intensity hypothesis `(γ : Measure RPlus) Set.univ = ∞` yields Proposition 4 (`law_argmaxFunctional_eq`), Corollary 3(a) (`tendsto_argmaxFin_of_conditionH1_conditionH2`), and Corollary 3(b) (`tendsto_maxFin_of_conditionH1_conditionH2`); Corollary 3(c) (`tendsto_ladder_of_conditionH1_conditionH2`) additionally uses non-atomicity of $\mu$ (`NullSingletonClass (μ : Measure I)`) to exclude boundary and simultaneous jumps in the Skorokhod $J_1$ topology ([WinnerLaw.lean](Papers/arxiv_2503_02473/WinnerLaw.lean)). Note that in Theorem 5, the Pareto intensity measure satisfies $\gamma(\mathbb{R}_+) = \infty$.

### 3. Pareto Intensity Tail Exponent Sign (`main.tex:492`)

- **Compiled statement (`main.tex:492`)**: In the proof of Theorem 5, the limiting Pareto intensity measure $\gamma$ on $\mathbb{R}_+$ is written as $\gamma([t, \infty)) = t^\alpha$ for $t > 0$ (where $\alpha > 0$ is fixed at `main.tex:433`).
- **Discrepancy and counterexamples**: Any measure $\gamma$ on $\mathbb{R}_+$ is monotone, so $t \mapsto \gamma([t, \infty))$ and $t \mapsto \gamma([t, \infty])$ are non-increasing in $t > 0$, whereas $t \mapsto t^\alpha$ is strictly increasing for $\alpha > 0$. In [ErrataCounterexamples.lean](Papers/arxiv_2503_02473/ErrataCounterexamples.lean), `Papers.arxiv_2503_02473.not_exists_measure_tailSet_eq_rpow_pos` and `Papers.arxiv_2503_02473.not_exists_measure_Ico_top_eq_rpow_pos` prove that no measure on $\mathbb{R}_+$ satisfies $\gamma([t, \infty]) = t^\alpha$ or $\gamma([t, \infty)) = t^\alpha$ for all $t > 0$.
- **Repaired formulation**: The tail measure is $\gamma([t, \infty]) = t^{-\alpha}$ (`paretoIntensityMeasure_tailSet` in [HazardCondition.lean](Papers/arxiv_2503_02473/HazardCondition.lean)), matching (4.6) (`main.tex:442`).

### 4. $\mathbf{H_1} \wedge \mathbf{H_3}$ Does Not Imply Unrestricted Uniform Vague Convergence (2.6) (`main.tex:246-251, 484-496`)

- **Compiled statement (`main.tex:484-496`)**: The proof of Theorem 5 asserts that the uniform tail bound (4.6)–(4.7) implies uniform vague convergence (2.6) (`uniformVagueError` $\Delta_n(t) \to 0$), where the supremum ranges over all compactly supported continuous functions $f \in \mathbb{C}_{K,t}^+$ with support in $[t, \infty]$ (even when restricted to $\lvert f \rvert \le 1$) and no equicontinuity restriction.
- **Discrepancy and counterexample**: Because the supremum in (2.6) allows arbitrarily rapidly oscillating test functions as $n \to \infty$, uniform tail control does not prevent density oscillations on scale $1/n$ from accumulating against $\int f_n \, d\gamma$. In [UniformVagueErratum.lean](Papers/arxiv_2503_02473/UniformVagueErratum.lean), `Papers.arxiv_2503_02473.exists_conditionH1_conditionH3_not_tendsto_uniformVagueError` constructs an i.i.d. sequence $(X_j)$ with strictly increasing continuous distribution function $F_0$ (built from tail density $p_0(x) = x^{-2}(1 + \frac{1}{4}\cos x)$ on $[2, \infty)$) and unit weights ($c_j = 1$, $\mu = \mathrm{Leb}[0, 1]$) satisfying all hypotheses of `ConditionH1`, `ConditionH3` (with $r(x) = x^{-1}$, $\alpha = 1$), and strict monotonicity/continuity of $F_0$, yet oscillatory test functions $f_n \in C_c(\mathbb{R}_+, \mathbb{R})$ supported in $[1, 2]$ with $\lvert f_n \rvert \le 1$ give $\Delta_n(1) \ge \frac{1}{512}$ for all $n \ge 512$, so both (2.6) and `ConditionH2` fail.
- **Repaired proof of Theorem 5**: Theorem 5 itself remains unconditionally true under $\mathbf{H_1}$ and $\mathbf{H_3}$ without needing (2.6): in [WinnerTheorem.lean](Papers/arxiv_2503_02473/WinnerTheorem.lean), uniform tail convergence (`tendsto_uniformTailError_of_conditionH3`) yields uniform vague convergence over every bounded $L$-Lipschitz test class (`tendsto_uniformLipschitzVagueError_of_conditionH3`) as well as unconditional uniform slice-vague convergence for each fixed $h \in C_c([0, 1] \times \mathbb{R}_+, \mathbb{R})$ (`tendsto_sliceVague_of_conditionH3`). Feeding this into the slice-vague Laplace-functional convergence theorem (`tendsto_empiricalPointProcess_of_sliceVague` in [PointProcessLimit.lean](Papers/arxiv_2503_02473/PointProcessLimit.lean)) establishes $\zeta_n \Longrightarrow \zeta$ (`tendsto_empiricalPointProcess_of_conditionH1_conditionH3`) and all forms of Theorem 5 in [MainTheorem.lean](Papers/arxiv_2503_02473/MainTheorem.lean).
