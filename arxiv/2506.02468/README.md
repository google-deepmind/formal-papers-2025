# On Hermite-Type Sampling Kantorovich Operators in Mixed-Norm Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Puja Sonawane and A. Sathish Kumar, *On Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces* (`arXiv:2506.02468v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Puja Sonawane and A. Sathish Kumar, *On Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces* (`arXiv:2506.02468v1`, compiled source `main.tex`, lines 62–969).

### 1. Theorem 1 (`main.tex`, line 224) — Missing `n ≥ 1` Hypothesis (or Uniform Continuity at `n = 0`)

#### Source statement
Theorem 1 (`main.tex`, lines 223–225) asserts that if $\phi$ and $\psi_i$ ($i = 1, \dots, d$) are kernels of order $n$ and $f \in C_b^n(\mathbb{R} \times \mathbb{R}^d)$ (continuous and bounded with continuous bounded partial derivatives up to order $n$, without assuming uniform continuity), then
$$\lim_{w \to \infty} \|K_{n,w}^{\phi,\psi} f - f\|_\infty = 0.$$

#### Note
The proof (`main.tex`, line 253) bounds $\|K_{n,w}^{\phi,\psi} f - f\|_\infty \le C / w^n$ and concludes convergence to $0$ as $w \to \infty$. That step requires $n \ge 1$. When $n = 0$, $w^{-0} = 1$ does not vanish as $w \to \infty$, and uniform convergence fails in general on $C_b^0(\mathbb{R} \times \mathbb{R}^d) = C_b(\mathbb{R} \times \mathbb{R}^d)$ without uniform continuity.

#### Counterexample (under standard Lean axioms)
In `Papers/arxiv_2506_02468/DirectTheorems.lean`, `Papers.arxiv_2506_02468.thm1_counterexample_at_zero` proves that for every spatial dimension $d \in \mathbb{N}$, taking $\phi = \psi_i = B_2$ (the quadratic cardinal $B$-spline, which is a compactly supported kernel of order $0$) and the continuous bounded function
$$f(x, \mathbf{y}) = \sum_{m=0}^{\infty} \max\!\left(0,\; 1 - 2^{m+1} |x - (m + 1)|\right) \in C_b^0(\mathbb{R} \times \mathbb{R}^d),$$
all hypotheses of Theorem 1 hold at $n = 0$, yet $\|K_{0,w}^{\phi,\psi} f - f\|_\infty \ge \frac{3}{4}$ for arbitrarily large $w > 0$, so $\|K_{0,w}^{\phi,\psi} f - f\|_\infty \not\to 0$.

#### Repair and downstream impact
- **Formalization**: `Papers.arxiv_2506_02468.thm1` establishes Theorem 1 under the added hypothesis `0 < n` ($n \ge 1$).
- **Uniform-continuity case at $n = 0$**: When $f \in C^0(\mathbb{R} \times \mathbb{R}^d)$ (uniformly continuous and bounded), uniform convergence holds for all $n \ge 0$ (including $n = 0$) and is proved in `Papers.arxiv_2506_02468.thm2_i`.
- **Downstream results**: All remaining results in the paper (Proposition 1, Lemma 1, and Theorems 2–6) hold without modification; Theorem 4 applies the $n = 0$ case only to top-order derivatives of $f \in C^n(\mathbb{R} \times \mathbb{R}^d)$, which are uniformly continuous and bounded.

### 2. Kernel Moment-Series Convention (`HasMomentSeries`, `main.tex`, lines 136–153)

In Section 1.1 (condition (ii) of a kernel of order $n$, `main.tex`, lines 140–142), the paper states that $\sum_{k \in \mathbb{Z}} |u - k|^n |\chi(u - k)|$ is "uniformly convergent in $\mathbb{R}$." Note that for any kernel $\chi$ satisfying the partition-of-unity condition $\sum_{k \in \mathbb{Z}} \chi(u - k) = 1$, the symmetric partial sums $\sum_{k=-N}^{N} |u - k|^n |\chi(u - k)|$ cannot converge uniformly on all of $\mathbb{R}$ (for any $N$, taking $u_N = x_0 + N + 1$ with $x_0 \neq 0$ and $\chi(x_0) \neq 0$ leaves the $(N+1)$-th term $|x_0|^n |\chi(x_0)| > 0$ in the tail). Following standard sampling-theory usage and Remark 1 (`main.tex`, lines 150–153), `Papers.arxiv_2506_02468.HasMomentSeries` (`Papers/arxiv_2506_02468/KernelsAndModulus.lean`) formalizes this condition as uniform convergence on compact sets (which is equivalent, given pointwise summability, to Remark 1's uniform tail decay $\lim_{w \to \infty} \sum_{|u-k| \ge w} |u - k|^n |\chi(u - k)| = 0$ on $\mathbb{R}$, proved in `HasMomentSeries.tendsto_tail_uniform` and `HasMomentSeries.of_tendsto_tail_uniform`) together with global boundedness `BddAbove (Set.range fun x ↦ |g x|)`. Global boundedness is equivalent to Remark 1's finiteness of the zeroth absolute moment $M_0(\chi) < \infty$ (without which an order-$n$ kernel with $n \ge 1$ could blow up at $0$ and violate Remark 1) and is automatic for continuous kernels in $C_b^p$.

### 3. Theorem 3 (`main.tex`, line 388) — Redundant `"and not null"` Moment Condition

Theorem 3 (`main.tex`, lines 387–394) includes the phrase `"and not null"` on the discrete algebraic moments $m_r(\phi, u)$ and $m_r(\psi_i, u)$ ($r = 0, \dots, n+1$). This condition is unused in the proof (`main.tex`, lines 396–444), is omitted in the corresponding simultaneous Voronovskaja statement Theorem 6 (`main.tex`, line 656), and would exclude symmetric kernels such as the quadratic $B$-spline $B_2$ whose first moment $m_1(B_2, u) = 0$ vanishes identically (even though Example 1 invokes Theorem 3 for $B_2$ at `main.tex`, line 762). `Papers.arxiv_2506_02468.thm3` omits this unused hypothesis, strictly generalizing the stated theorem.

### 4. Theorem 5 (`main.tex`, lines 583–597) — Extended-Real vs. Real-Valued Moment Bounds

Theorem 5 (`main.tex`, lines 583–597) assumes $\phi, \psi_i \in C_b^n(\mathbb{R})$ are kernels of order $n$ with uniformly convergent order-$n$ moment series for $\phi^{(l)}, \psi_i^{(l)}$ ($1 \le l \le n$) and $M_{n+1}(\phi), M_{n+1}(\psi_i) < \infty$, and states an inequality whose right-hand side involves $M_{l+1}(\phi^{(a)})$ and $M_{j_i+1}(\psi_i^{(b_i)})$ up to order $n + 1$. When $a \ge 1$ or $b_i \ge 1$, finiteness of $M_{n+1}(\phi^{(a)})$ and $M_{n+1}(\psi_i^{(b_i)})$ is not implied by $M_n(\phi^{(a)}) < \infty$ and $M_{n+1}(\phi) < \infty$. To avoid `ENNReal.toReal` totalization at `∞`, `Papers.arxiv_2506_02468.thm5` (`Papers/arxiv_2506_02468/SimultaneousApproximation.lean`) states the exact quantitative bound in `ℝ≥0∞` via `eAbsMoment` under the exact hypotheses of Theorem 5, while `Papers.arxiv_2506_02468.thm5_real` provides the `ℝ`-valued inequality via `absMoment` under the explicit finiteness hypotheses `eAbsMoment (iteratedDeriv a φ) (n + 1) < ∞` (`1 ≤ a ≤ p`) and `eAbsMoment (iteratedDeriv b (ψ i)) (n + 1) < ∞` (`1 ≤ b ≤ q i`).

### 5. Section 4 Example 1 (`main.tex`, lines 735–785) — Domain Cutoff and `n ≤ 1` Scope

In Example 1 (`main.tex`, line 736), the test function $f(x, y) = \frac{(1+x)y}{1+x^2}$ (`example1Raw`) is restricted to $(x, y) \in [-2, 2]^2$; on all of $\mathbb{R}^2$ it is unbounded (`example1Raw_not_isMixedCb`) and hence outside $C_b^n(\mathbb{R}^2)$. In `Papers/arxiv_2506_02468/Examples.lean`:
- `example1Func` extends $\frac{(1+x)y}{1+x^2}$ smoothly with compact support outside $[-2, 2]^2$, agreeing identically with `example1Raw` on $[-2, 2]^2$ (`example1Func_eq_on_prod`, `example1Func_eq_on`).
- `example1_thm2_iii` proves the Theorem 2(iii) $O(w^{-(n+1)})$ rate for `example1Func` with $B_2$ for every $n \in \mathbb{N}$ (including $n = 0, 1, 2$).
- `example1Func_op_eq_raw_eventually`, `example1_raw_thm2_iii`, and `example1_raw_thm3` show that on the interior square $(-2, 2)^2$, for sufficiently large $w$, the compactly supported $B_2$ operator, Theorem 2(iii) bound, and Voronovskaja limit on `example1Func` coincide directly with `example1Raw`.
- `example1_thm3` (and `example1_raw_thm3`) applies Theorem 3 to $B_2$ for $n \le 1$, which is sharp: `cardinalBSpline_two_moment_three_not_const` proves $m_3(B_2, 0) = 0 \neq \frac{3}{64} = m_3(B_2, \frac{1}{4})$, so $B_2$ does not have constant third discrete moment and Theorem 3 does not apply at $n = 2$ (whereas Theorem 2(iii) gives the $O(w^{-3})$ rate at $n = 2$).

## Source & Attribution

- **Title**: *On Hermite type sampling Kantorovich operators in the settings of mixed norm Spaces*
- **Author(s)**: Puja Sonawane, A. Sathish Kumar
- **Copyright**: Copyright © 2025 Puja Sonawane, A. Sathish Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02468v1 (`arXiv:2506.02468v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX scope**: All mathematical definitions, remarks, propositions, lemmas, theorems, and examples in the active compiled source `main.tex` (lines 62–969, excluding the commented-out `\begin{comment}...\end{comment}` block at lines 445–474 and the empirical MATLAB surface plots and numerical error values in Figures 1–9 and Table 1).
- **Canonical carriers**: Built on `ℝ × EuclideanSpace ℝ (Fin d)`, `PaperLib.MeasureTheory.Function.MixedLp` (`eMixedLpNorm`, `MemMixedLp`), `TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList` (`TauCeti.iteratedFDerivAlong`), and Mathlib's `MeasureTheory.convolution` and `TaylorIntegral`.
- **Discrepancy & convention summary**: See [Formalization Notes](#formalization-notes) items 1–5 for Theorem 1 at `n = 0` (`thm1_counterexample_at_zero`, `thm1`, `thm2_i`), `HasMomentSeries`, Theorem 3, Theorem 5 (`thm5`, `thm5_real`), and Section 4 Example 1 (`example1Raw`, `example1Func`, `example1_raw_thm2_iii`, `example1_raw_thm3`, `cardinalBSpline_two_moment_three_not_const`).

## Module Map

| Module | Main Declarations | Source Correspondence (`main.tex`) |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_02468/SpacesAndDerivatives.lean` | `multiAbs`, `multiFact`, `multiChoose`, `multiPow`, `eMixedLpSpaceNorm`, `eMixedSeqNorm`, `mixedPartial`, `IsContinuousBounded`, `IsUniformlyContinuousBounded`, `supNorm`, `IsMixedCb`, `IsMixedCu` | Section 1.1 (lines 117–135) |
| `Papers/arxiv_2506_02468/KernelsAndModulus.lean` | `HasMomentSeries`, `IsKernelOfOrder`, `algMoment`, `eAbsMoment`, `absMoment`, `HasMomentSeries.tendsto_tail_uniform`, `HasMomentSeries.of_tendsto_tail_uniform`, `tsum_iteratedDeriv_eq_zero`, `algMoment_iteratedDeriv_const`, `modulusOfContinuity`, `tendsto_modulusOfContinuity`, `abs_sub_le_modulusOfContinuity` | Section 1.1 (lines 136–153), Section 2.1 (lines 259–272), Section 3 |
| `Papers/arxiv_2506_02468/CardinalBSpline.lean` | `cardinalBSpline0`, `cardinalBSpline`, `hasCompactSupport_cardinalBSpline`, `cardinalBSpline_contDiff`, `sum_cardinalBSpline_eq_one`, `cardinalBSpline_moment_eq_const`, `cardinalBSpline_one_eq`, `cardinalBSpline_two_moment_two` | Section 4 (lines 725–745, 788) |
| `Papers/arxiv_2506_02468/TaylorFormula.lean` | `taylorHomogTerm`, `taylorPoly`, `iteratedFDeriv_apply_const_eq_sum`, `taylor_integral_eq`, `taylorPoly_sub_self_eq`, `taylor_integral_top_eq`, `abs_taylorPoly_sub_self_le`, `mixedPartial_taylorPoly` | Multivariate Taylor machinery for Sections 2–3 |
| `Papers/arxiv_2506_02468/KantorovichOperator.lean` | `boxInterval`, `boxCube`, `kantorovichTerm`, `kantorovichHermiteOp`, `abs_kantorovichHermiteOp_le`, `kantorovichHermiteOp_sub_self_eq`, linearity lemmas | Section 1.1 Definition (lines 155–169) |
| `Papers/arxiv_2506_02468/OperatorRegularity.lean` | `continuous_kantorovichHermiteOp`, `hasFDerivAt_kantorovichHermiteOp`, `prop1`, `contDiff_kantorovichHermiteOp_of_isMixedCu`, `lemma1` | Proposition 1 (lines 176–219), Lemma 1 (lines 479–512) |
| `Papers/arxiv_2506_02468/DirectApproximation.lean` | `centeredError`, `centeredError_eq_kantorovichHermiteOp_sub`, `centeredError_eq_kantorovichHermiteOp`, `abs_centeredError_le_of_bdd`, `tendsto_wn_mul_tsum_of_kernel_bounds`, `tendsto_supNorm_centeredError`, `ennreal_supNorm_centeredError_le`, `supNorm_centeredError_le_modulusOfContinuity` | Centered remainder and rate estimates for Sections 2–3 |
| `Papers/arxiv_2506_02468/DirectTheorems.lean` | `thm1`, `thm1_counterexample_at_zero`, `thm2_i`, `thm2_ii`, `thm2_iii`, `voronovskajaLimit`, `tendsto_wn_succ_mul_centeredError`, `thm3` | Theorem 1 (lines 223–257), Theorem 2 (lines 274–383), Theorem 3 (lines 387–444) |
| `Papers/arxiv_2506_02468/SimultaneousApproximation.lean` | `thm4`, `thm5`, `thm5_real`, `thm6` | Theorem 4 (lines 513–581), Theorem 5 (lines 583–653), Theorem 6 (lines 655–719) |
| `Papers/arxiv_2506_02468/Examples.lean` | `cardinalBSpline_isKernelOfOrder`, `isMixedCb_of_hasCompactSupport`, `example1Raw`, `example1Raw_not_isMixedCb`, `example1Func`, `example1Func_op_eq_raw_eventually`, `example1_thm2_iii`, `example1_raw_thm2_iii`, `example1_thm3`, `example1_raw_thm3`, `cardinalBSpline_two_moment_three_not_const`, `example2Func`, `example2Func_mixedPartial_one_one`, `example2_thm4`, `nonvacuity_thm1_to_thm6`, `nonvacuity_thm6_example2` | Section 4 Examples 1–2 (lines 735–829) and joint non-vacuity witnesses |
