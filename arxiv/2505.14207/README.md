# `arXiv:2505.14207`: Gabor Frames for Functions Supported on a Semi-Axis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Yurii Belov and
Aleksei Kulikov, *Gabor frames for functions supported on a semi-axis*
(`GF_on_semiaxis.tex`).

## Formalization Notes

The notes below record two statement discrepancies in `GF_on_semiaxis.tex`
(Yurii Belov and Aleksei Kulikov, *Gabor frames for functions supported on a semi-axis*,
`arXiv:2505.14207v2`) together with compiling Lean 4 counterexamples (satisfying all remaining
hypotheses of the source statements) and adjusted formal theorems, followed by minor formalization
and proof-exposition notes that leave all statements unaffected.

---

### Statement Discrepancy 1: $\beta$-scaling in the semi-irregular Ron--Shen criterion (Theorem 3.1)

1. **Source location**: `GF_on_semiaxis.tex`, Section 3.1,
   Theorem 3.1, lines 343–345:
   > "The system $\mathcal{G}(g;\Gamma)$ is a frame for $L^2(\mathbb{R})$ if and only if there
   > exist $A, B > 0$ such that for almost all $x \in \mathbb{R}$ and all $v \in \ell^2(\mathbb{Z})$
   > we have
   > $$\frac{A}{\beta}\|v\|_{\ell^2(\mathbb{Z})}^2\le \|G_x v\|_{\ell^2(\Lambda)}^2\le \frac{B}{\beta}\|v\|_{\ell^2(\mathbb{Z})}^2.$$
   > Moreover, the best possible $A$ and $B$ are respectively the best lower and upper frame bounds
   > for the system $\mathcal{G}(g;\Gamma)$."
2. **Explanation**: In the source proof (line 358), the fiberwise Gramian on $L^2([0, \beta^{-1}))$
   satisfies $M_x = \frac{1}{\beta} G_x^* G_x$, so $A\,\mathrm{Id} \le M_x \le B\,\mathrm{Id}$ is
   equivalent to $\beta A\,\mathrm{Id} \le G_x^* G_x \le \beta B\,\mathrm{Id}$, rather than
   $\frac{A}{\beta}\,\mathrm{Id} \le G_x^* G_x \le \frac{B}{\beta}\,\mathrm{Id}$.
   Specifically, take $g = \mathbf{1}_{[0, 1/2)}$, $\beta = 2$, $\Lambda = \frac{1}{2}\mathbb{Z}$,
   and $c_\lambda = 0$. Each interval $[k/2, (k+1)/2)$ has length $1/2$, while the frequencies
   $2\mathbb{Z}$ form an orthonormal basis of $L^2([0, 1/2))$ after rescaling by $\sqrt{2}$, so the
   exact tight frame bounds of $\mathcal{G}(g; \frac{1}{2}\mathbb{Z} \times 2\mathbb{Z})$ are
   $A_{\mathrm{opt}} = B_{\mathrm{opt}} = 1/2$. Meanwhile, the Ron--Shen pre-Gramian satisfies
   $\|G_x v\|_{\ell^2(\Lambda)}^2 = \|v\|_{\ell^2(\mathbb{Z})}^2$ identically. Thus $A = B = 2$
   are the sharpest constants satisfying the stated $(A/\beta, B/\beta) = (1, 1)$ pre-Gramian
   bounds for all $x$ and $v$, yet $\mathcal{G}(g; \Gamma)$ is a tight $(1/2, 1/2)$-frame and
   **not** a $(2, 2)$-frame.
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2505_14207.not_newron_inv_beta_best_bound` in
   `Papers/arxiv_2505_14207/ErrataWitnesses.lean` exhibits `g = 1_{[0, 1/2)}`, `β = 2`,
   `Λ = (1/2)ℤ`, `c = 0`, `A = B = 2`, proves `MemLp g 2 volume`, `0 < β`, `Λ.Countable`,
   `0 < A ≤ B`, the `(A / β, B / β)` pre-Gramian bounds for all `x` and `v ∈ ℓ²(ℤ)`, sharpness of
   `A = B = 2` for `(A' / β, B' / β)`, and `IsGaborSetFrameWithBounds g (semiIrregularSet β Λ c) (1 / 2) (1 / 2)`,
   together with `¬ IsGaborSetFrameWithBounds g (semiIrregularSet β Λ c) A B`.
4. **Formalized theorem**:
   `Gabor.isGaborSetFrameWithBounds_semiIrregular_iff` (`PaperLib/Analysis/Gabor/IrregularRonShen.lean`)
   and `Papers.arxiv_2505_14207.semiIrregular_ronShen_criterion`
   (`Papers/arxiv_2505_14207/SemiIrregularFrames.lean`), using the exact scaling `(β * A, β * B)`
   (confirmed tightly on the same example in `Gabor.isGaborSetFrameWithBounds_indicator_Ico_half_two`
   with `A = B = 1 / 2`).

---

### Statement Discrepancy 2: Non-vanishing hypothesis $\mu \neq 0$ in Corollary 1.2

1. **Source location**: `GF_on_semiaxis.tex`, Section 1, Corollary 1.2, lines 256–260:
   > "Let $\mu$ be a positive finite measure on $[a, \infty)$, $a > 0$. Put
   > $$g(x) = \int_a^\infty \frac{d\mu(t)}{x - it}.$$
   > Then the Gabor system $\mathcal{G}(g; \alpha, \beta)$ is a frame for all $\alpha\beta \le 1$."
2. **Explanation**: The zero measure $\mu = 0$ is formally a nonnegative finite measure supported
   on $[a, \infty)$, for which the Cauchy transform vanishes identically ($g \equiv 0$) and never
   generates a Gabor frame for any $(\alpha, \beta)$ (including $\alpha = \beta = 1$). (In
   addition, lattice parameters satisfy $\alpha, \beta > 0$ per line 223.)
3. **Compiling Lean counterexample**:
   `Papers.arxiv_2505_14207.not_fcor_zero_measure` in
   `Papers/arxiv_2505_14207/ErrataWitnesses.lean` exhibits `a = 1`, `μ = 0`, `α = β = 1`, proves
   `IsFiniteMeasure μ`, `μ (Set.Ici 1)ᶜ = 0`, `0 < α, 0 < β, α * β ≤ 1`, and proves `g = 0` and
   `∀ α' β', ¬ IsGaborFrame g α' β'`.
4. **Formalized theorem**:
   `Papers.arxiv_2505_14207.gaborFrame_cauchyTransformMeasure` (with `hμ_ne : μ ≠ 0`) and
   `Papers.arxiv_2505_14207.gaborFrame_cauchyTransform_setIntegral` (with `hμ_ne : μ (Set.Ici a) ≠ 0`)
   in `Papers/arxiv_2505_14207/CauchyTransform.lean`.

---

### Formalization Notes (Statements Unaffected)

- **Theorem 3.1 (line 339, countability of $\Lambda$)**: The source theorem introduces
  `Λ ⊂ ℝ` and `c_λ ∈ ℝ, λ ∈ Λ` as a "sequence of numbers" (line 339), tacitly assuming `Λ` is
  countable (and Section 1, line 268 speaks of locally finite `Λ`). Our formalization makes
  `hΛ : Λ.Countable` an explicit hypothesis in `semiIrregular_ronShen_criterion` and
  `Gabor.isGaborSetFrameWithBounds_semiIrregular_iff`.
- **Section 1 (line 224, regular Gabor system subscript convention)**: Line 224 prints
  `\{\pi_{\alpha m, \beta n} g\}_{m,n\in\mathbb{Z}} = \{e^{2\pi i \beta m x} g(x - \alpha n)\}_{m,n\in\mathbb{Z}}`,
  swapping the subscripts `(m, n)` relative to line 222 (`\pi_{t,\omega} g(x) = e^{2\pi i \omega x} g(x - t)`),
  line 215, and line 278 (`g(x - \alpha n + m / \beta)`). Following line 222 and line 215,
  `Gabor.gaborSystemLp` uses `(k, m) ↦ M_{\beta m} T_{\alpha k} g`.
- **Corollary 1.2 proof (line 334, `(2π i)⁻¹` scaling and `L¹` integrability)**: Writes
  `\hat{g}(\xi) = \int_{\mathbb{R}} g(t) e^{-2\pi i \xi t}\,dt = \int_a^\infty e^{-2\pi \xi t}\,d\mu(t)`
  for $\xi \ge 0$ and $0$ for $\xi < 0$. Note that $g(x) = \int_a^\infty (x - it)^{-1}\,d\mu(t)$
  decays as $O(1/|x|)$ and need not lie in $L^1(\mathbb{R})$, and the Fourier transform of the
  one-sided Laplace--Stieltjes dual $h_\mu(\xi) = \mathbf{1}_{[0, \infty)}(\xi) \int_a^\infty
  e^{-2\pi t \xi}\,d\mu(t) \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ equals $(2\pi i)^{-1} g(x)$
  rather than $g(x)$ directly. Our formal proof
  (`Papers.arxiv_2505_14207.fourier_laplaceStieltjesReal_eq` +
  `Papers.arxiv_2505_14207.gaborFrame_cauchyTransformMeasure`) computes $\mathcal{F} h_\mu =
  (2\pi i)^{-1} g$ rigorously by Fubini's theorem and removes the nonzero prefactor via
  `Gabor.isGaborFrame_const_mul_iff`.
- **Theorem 1.3 proof (line 366, column index shift)**: Prints $d_{\lambda, n} =
  g(x - \lambda + \frac{n+1}{\beta}) - q(\frac{1}{\beta}) g(x - \lambda + \frac{n}{\beta})$ with
  column index shifted by $1$ relative to $G_x (I - q S)$ on line 365; the formal proof uses the
  unshifted difference $g(x + \frac{n}{\beta} - \lambda) - q(\frac{1}{\beta}) g(x + \frac{n-1}{\beta} - \lambda)$,
  matching line 369.

## Source & Attribution

- **Title**: *Gabor frames for functions supported on a semi-axis*
- **Author(s)**: Yurii Belov, Aleksei Kulikov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.14207 (`arXiv:2505.14207v2`, submitted 2025-08-19, updated 2025-08-20); DOI: https://doi.org/10.1016/j.acha.2026.101892; *Applied and Computational Harmonic Analysis*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Supporting Gabor-Analysis Modules (`PaperLib/Analysis/Gabor/`, `namespace Gabor`)

| Module | Scope | Key Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Gabor/Basic.lean) | $W(L^\infty, \ell^1)$, $T_a, M_b$, `IsGaborFrame`, `gaborFrameSet`, metaplectic & Fourier invariances | `MemWienerShiftSpace`, `timeFreqShiftLp`, `IsGaborFrame`, `isGaborFrame_fourier_iff`, `isGaborFrame_const_mul_iff` |
| [`Density.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Gabor/Density.lean) | Phase-space density barrier $\alpha\beta \le 1$ for general $L^2(\mathbb{R})$ windows | `IsGaborFrameLp.mul_le_one`, `IsGaborFrame.mul_le_one`, `mem_gaborFrameSet_le_one` |
| [`MatrixLowerBound.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Gabor/MatrixLowerBound.lean) | Invertibility of $I - qS$ on $\ell^2(\mathbb{Z})$, Schur $\ell^2$-boundedness, uniform coercivity under exponential decay & diagonal dominance (with 4-ary tree sharpness counterexample) | `bilateralShiftOp`, `isUnit_bilateralShiftOp`, `exists_shift_sub_eq_of_summable_sq`, `schurMatrixCLM`, `exists_lower_bound_of_expDecay_diagDominant`, `exists_lower_bound_of_rowSelection_expDecay_diagDominant`, `not_uniform_lower_bound_without_expDecay` |
| [`SetFrame.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Gabor/SetFrame.lean) | General Gabor systems over $\Gamma \subseteq \mathbb{R}^2$, $(0,\beta)$-invariant sets, periodization & Parseval/Tonelli/rational-density machinery | `gaborSetLp`, `IsGaborSetFrameWithBounds`, `IsGaborSetFrame`, `semiIrregularSet`, `semiIrregularPreGramian` |
| [`IrregularRonShen.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Gabor/IrregularRonShen.lean) | Semi-irregular Ron--Shen characterization (`(\beta A, \beta B)` scaling), regular Ron--Shen criterion, and tight/non-frame indicator benchmarks | `isGaborSetFrameWithBounds_semiIrregular_iff`, `isGaborSetFrame_semiIrregular_iff`, `isGaborSetFrame_range_prod_iff`, `isGaborFrame_iff_ronShen_matrix` |

### Paper Formalization (`Papers/arxiv_2505_14207/`, `namespace Papers.arxiv_2505_14207`)

| Module | Source Correspondence | Key Declarations |
|:--- |:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2505_14207/Basic.lean) | Definition 1 (Eq. (1.2)), support supremum $x_0$, decay, $L^2$/left-limit lemmas, compact-support equivalence, Section 1 examples | `IsStablyDecreasing`, `posSupportSup`, `IsStablyDecreasing.memWienerShiftSpace`, `IsStablyDecreasing.exists_tendsto_left`, `isStablyDecreasing_iff_strictAntiOn_Icc` |
| [`RegularFrames.lean`](Papers/arxiv_2505_14207/RegularFrames.lean) | Theorem 2.1 (Eq. (2.1)), Theorem 2.2, Theorem 1.1 (all 3 cases) & frame-set benchmarks | `ronShen_criterion`, `diagonal_dominance_lower_bound`, `gaborFrame_stablyDecreasing_iff_unbounded`, `gaborFrame_stablyDecreasing_iff_pos_limit`, `gaborFrame_stablyDecreasing_iff_zero_limit` |
| [`CauchyTransform.lean`](Papers/arxiv_2505_14207/CauchyTransform.lean) | Corollary 1.2 (with `μ ≠ 0`), Section 2.1 proof via Fubini & Laplace--Stieltjes duals, `[BKL]` Dirac/continuous witnesses | `cauchyTransformMeasure`, `laplaceStieltjesReal`, `fourier_laplaceStieltjesReal_eq`, `gaborFrame_cauchyTransformMeasure`, `gaborFrame_cauchyTransform_setIntegral`, `gaborFrame_cauchyTransform_tsum_dirac` |
| [`SemiIrregularFrames.lean`](Papers/arxiv_2505_14207/SemiIrregularFrames.lean) | Theorem 3.1 (`(\beta A, \beta B)` scaling), Theorem 1.3, non-lattice witness & gap sharpness | `semiIrregular_ronShen_criterion`, `gaborSetFrame_semiIrregular_stablyDecreasing`, `isGaborSetFrame_exp_neg_nonLattice` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2505_14207/ErrataWitnesses.lean) | Formal Lean counterexamples for the two statement discrepancies | `not_newron_inv_beta_best_bound`, `not_fcor_zero_measure` |
| [`../arxiv_2505_14207.lean`](Papers/arxiv_2505_14207/) | Top-level export module (`Papers.arxiv_2505_14207`) | Exports all five submodules |

## Verification Commands

```bash
lake build \
  PaperLib.Analysis.Gabor.Density \
  PaperLib.Analysis.Gabor.MatrixLowerBound \
  PaperLib.Analysis.Gabor.SetFrame \
  PaperLib.Analysis.Gabor.IrregularRonShen
lake exe runLinter --no-build \
  PaperLib.Analysis.Gabor.Density \
  PaperLib.Analysis.Gabor.MatrixLowerBound \
  PaperLib.Analysis.Gabor.SetFrame \
  PaperLib.Analysis.Gabor.IrregularRonShen
lake exe module-system Papers.arxiv_2505_14207 \
  PaperLib.Analysis.Gabor.Density \
  PaperLib.Analysis.Gabor.MatrixLowerBound \
  PaperLib.Analysis.Gabor.SetFrame \
  PaperLib.Analysis.Gabor.IrregularRonShen
lake exe axioms --module Papers.arxiv_2505_14207
lake exe axioms --module PaperLib.Analysis.Gabor.Density
lake exe axioms --module PaperLib.Analysis.Gabor.MatrixLowerBound
lake exe axioms --module PaperLib.Analysis.Gabor.SetFrame
lake exe axioms --module PaperLib.Analysis.Gabor.IrregularRonShen
```
