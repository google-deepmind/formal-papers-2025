# Lower Semicontinuity of Nonlocal $L^\infty$ Energies on $SBV_0(I)$

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Lower semicontinuity of nonlocal $L^\infty$ energies on $SBV_0(I)$* by
José Matias, Pedro Miguel Santos, and Elvira Zappale (`arXiv:2501.02218v2`).

## Formalization Notes

Source inspected: José Matias, Pedro Miguel Santos, and Elvira Zappale, *Lower semicontinuity of
nonlocal $L^\infty$ energies on $SBV_0(I)$*, `arXiv:2501.02218v2` (`2025-03-17` revision).

All main definitions, Proposition 3.2, Remark 3.4, and the main characterization in Theorem 1.1 hold
as stated. Only two minor points in the closing illustrative Remark 3.5 require clarification when
formalized:

1. **Remark 3.5, first bullet (Section 3, `arXiv:2501.02218v2`)**:
   - *Source text*: Introduces $g : \mathbb{R} \setminus \{0\} \to \mathbb{R}$,
     $g(x) := \frac{\lvert\sin x\rvert}{x}$, as a submaximal function and evaluates
     $h(x, y) := \frac{\lvert\sin(x + y)\rvert}{x + y}$ at $x = y = w = \frac{\pi}{2}$ as
     $1 = h(x + y, w) > \max\{h(x, y), h(y, w), h(x, w)\} = 0$.
   - *Formalization note*:
     - Because the denominator of $g(x) = \frac{\lvert\sin x\rvert}{x}$ is signed, $g$ is submaximal
       on the positive half-line $\mathbb{R}^+ = (0, +\infty)$ (matching `[ABC, Example 3.3]` and
       the third bullet of Remark 3.5) rather than on all of $\mathbb{R} \setminus \{0\}$: at
       $x_1 = -\frac{3\pi}{2}$ and $x_2 = 2\pi$, we have $x_1 + x_2 = \frac{\pi}{2} \neq 0$ and
       $g(x_1 + x_2) = \frac{2}{\pi} > 0 = \max\left\{-\frac{2}{3\pi}, 0\right\} =
       \max\{g(x_1), g(x_2)\}$ (`Papers.arxiv_2501_02218.not_isSubmaximal1D_sincRatio`, alongside
       `Papers.arxiv_2501_02218.sincRatio_add_le_max_of_pos` on $(0, +\infty)$).
     - At $x = y = w = \frac{\pi}{2}$, $x + y + w = \frac{3\pi}{2}$ gives
       $h(x + y, w) = \frac{\lvert\sin(3\pi/2)\rvert}{3\pi/2} = \frac{2}{3\pi}$ rather than $1$
       (`Papers.arxiv_2501_02218.sincSumDensity_pi_div_two_triple`). Since $\frac{2}{3\pi} > 0$,
       the strict inequality $h(x + y, w) > \max\{h(x, y), h(y, w), h(x, w)\} = 0$ and the
       conclusion of the remark remain completely valid: neither $h$ nor its diagonal envelope
       $\hat{h}$ is Cartesian submaximal
       (`Papers.arxiv_2501_02218.not_isCartesianSubmaximal_sincSumDensity`,
       `Papers.arxiv_2501_02218.not_isCartesianSubmaximal_diagEnvelope_sincSumDensity`), and the
       associated jump energy fails $L^1(a, b)$-lower semicontinuity
       (`Papers.arxiv_2501_02218.not_lowerSemicontinuous_nonlocalJumpEnergy_sincSumDensity`).

2. **Remark 3.5, second bullet (Section 3, Eq. (3.4), `arXiv:2501.02218v2`)**:
   - *Source text*: States that if a symmetric function $h: \mathbb{R}^+ \times \mathbb{R}^+ \to
     (0, +\infty)$ is such that $h(\cdot, y)$ is decreasing for almost every $y$ and $h^\star$ is
     defined by Eq. (3.4), then $h^\star$ is separately submaximal.
   - *Formalization note*: Because the jump energy $H^\star(u)$ evaluates $h^\star$ with respect to
     counting measure $\mathcal{H}^0$ at specific jump amplitudes $([u](s), [u](t))$, requiring
     monotonicity of $h(\cdot, y)$ only for Lebesgue-almost-every $y > 0$ without continuity allows
     an isolated drop on a single slice $y = 1$. Specifically,
     `Papers.arxiv_2501_02218.aeAntitoneCounterexample` defines
     $$h(w, y) = \begin{cases} \frac{1}{4} & \text{if } (w, y) = (1, 1), \\ \max\left\{\frac{1}{2w}, \frac{1}{2y}\right\} & \text{otherwise on } \mathbb{R}^+ \times \mathbb{R}^+, \end{cases}$$
     which maps $\mathbb{R}^+ \times \mathbb{R}^+$ into $(0, +\infty)$, is symmetric, yields a
     diagonal and lower semicontinuous extension $h^\star$ on
     $(\mathbb{R} \setminus \{0\}) \times (\mathbb{R} \setminus \{0\})$, and is nonincreasing in
     $w$ for every $y \neq 1$ (hence almost everywhere on $\mathbb{R}^+$), yet satisfies
     $h^\star(1, 1 + 1) = \frac{1}{2} > \frac{1}{4} = \max\{h^\star(1, 1), h^\star(1, 1)\}$. Thus
     $h^\star$ is neither separately submaximal nor Cartesian submaximal
     (`Papers.arxiv_2501_02218.not_isSeparatelySubmaximalEReal_posZeroTopExtend_aeAntitoneCounterexample`,
     `Papers.arxiv_2501_02218.not_isCartesianSubmaximalEReal_posZeroTopExtend_aeAntitoneCounterexample`),
     and the corresponding jump energy on `Papers.arxiv_2501_02218.PCFun a b` ($L^1(a, b)$
     equivalence classes) is not $L^1(a, b)$-lower semicontinuous
     (`Papers.arxiv_2501_02218.not_lowerSemicontinuous_nonlocalJumpEnergyEReal_aeAntitoneCounterexample`).
   - *Amended statements*: In `Papers/arxiv_2501_02218/Examples.lean`, we prove both natural
     sufficient conditions under which $h^\star$ is separately submaximal (and hence Cartesian
     submaximal) on $\mathbb{R} \times \mathbb{R}$:
     1. $w \mapsto h(w, y)$ is nonincreasing on $(0, +\infty)$ for **every** $y > 0$
        (`Papers.arxiv_2501_02218.isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_antitoneOn`);
        and
     2. $h$ is continuous on $(0, +\infty) \times (0, +\infty)$ and $w \mapsto h(w, y)$ is
        nonincreasing on $(0, +\infty)$ for **almost every** $y > 0$
        (`Papers.arxiv_2501_02218.isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_continuousOn_ae_antitoneOn`),
        which covers smooth examples such as $h(w, y) = \frac{1}{w + y}$
        (`Papers.arxiv_2501_02218.isSeparatelySubmaximalAllEReal_posZeroTopExtend_invAddDensity`).

## Source & Attribution

- **Title**: *Lower semicontinuity of nonlocal $L^\infty$ energies on $SBV_0(I)$*
- **Authors**: José Matias, Pedro Miguel Santos, and Elvira Zappale
- **Copyright**: Copyright © 2025 José Matias, Pedro Miguel Santos, and Elvira Zappale (retained
  under the source license below)
- **Source**: https://arxiv.org/abs/2501.02218v2 (`arXiv:2501.02218v2`, `2025-03-17` revision)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2501_02218.lean` and
  `Papers/arxiv_2501_02218/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint, translating its definitions,
  propositions, theorems, and examples into machine-checked Lean 4 statements and proofs. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every theorem, proposition, definition, and remark example in the preprint (`arXiv:2501.02218v2`)
is formalized in standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
custom axioms, zero `sorry`s, and zero external axiomatized pillars.

Given a bounded open interval $I = (a, b) \subset \mathbb{R}$, the space $PC(a, b) = SBV_0(a, b)$
of piecewise constant integrable functions (`Papers.arxiv_2501_02218.PCFun a b`, endowed with the
induced $L^1(a, b)$ metric topology) consists of $L^1(a, b)$ equivalence classes constant almost
everywhere on the subintervals of a finite partition $a = t_0 < t_1 < \dots < t_{N+1} = b$. At each
interior point $r \in (a, b)$, one-sided Lebesgue approximate limits $u(r^+)$ and $u(r^-)$ exist,
defining the approximate jump $[u](r) = u(r^+) - u(r^-)$ and the minimal finite jump set
$S(u) = \{r \in (a, b) : [u](r) \neq 0\}$.

For a supremand $h : (\mathbb{R} \setminus \{0\}) \times (\mathbb{R} \setminus \{0\}) \to \mathbb{R}$
(and more generally into $\overline{\mathbb{R}}$, modeled by `EReal`), the nonlocal supremal jump
functional is
$$H(u) := \mathcal{H}^0\text{-}\mathrm{ess\,sup}_{(s, t) \in S(u) \times S(u)} h([u](s), [u](t)).$$
Replacing $h$ by its symmetric-diagonal envelope
$\hat{h}(\xi, \eta) = \max\{h(\xi, \xi), h(\eta, \eta), h(\eta, \xi), h(\xi, \eta)\}$ leaves $H$
unchanged (Proposition 3.2). When $h$ is symmetric and diagonal, Theorem 1.1 characterizes the
$L^1(a, b)$-lower semicontinuity of $H$ as the conjunction of:
1. lower semicontinuity of $h$ on $(\mathbb{R} \setminus \{0\}) \times (\mathbb{R} \setminus \{0\})$,
   and
2. **Cartesian submaximality**:
   $$h(w_1 + w_2, y) \le \max\{h(w_1, y), h(w_2, y), h(w_1, w_2)\}$$
   for all $w_1, w_2, y \in \mathbb{R} \setminus \{0\}$ with $w_1 + w_2 \neq 0$ (equivalently for
   all $w_1, w_2, y \in \mathbb{R}$ under the zero-axis extension by $\inf h$).

## Section-to-Module Mapping

| Paper Section & Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Recalled 1D submaximality & zero-extension | `Papers/arxiv_2501_02218/DiagonalSymmetry.lean` | `Papers.arxiv_2501_02218.IsSubmaximal1D`, `Papers.arxiv_2501_02218.zeroExtend1D`, `Papers.arxiv_2501_02218.isSubmaximal1DEReal_and_lsc_zeroExtend1DEReal_iff`, `Papers.arxiv_2501_02218.isSubmaximal1D_and_lsc_zeroExtend1D_iff` |
| Section 1 & 3: Main $L^1(I)$ lower-semicontinuity theorem (Theorem 1.1) | `Papers/arxiv_2501_02218/LowerSemicontinuity.lean` | `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_iff`, `Papers.arxiv_2501_02218.seqLowerSemicontinuous_nonlocalJumpEnergy_iff`, `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyEReal_iff`, `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergyReal_iff`, `Papers.arxiv_2501_02218.liminf_nonlocalJumpEnergyEReal_ge_of_tendsto_L1_loc` |
| Section 1 & 2: One-sided approximate limits and jumps $[u](r)$ (Eq. (1.2)), $PC(a, b) = SBV_0(a, b)$, and minimal jump set $S(u)$ (Definition 2.1, Eq. (2.1)) | `Papers/arxiv_2501_02218/PiecewiseConstant.lean` | `Papers.arxiv_2501_02218.HasApproxRightLim`, `Papers.arxiv_2501_02218.HasApproxLeftLim`, `Papers.arxiv_2501_02218.hasApproxTendstoAt_iff_left_and_right`, `Papers.arxiv_2501_02218.approxJump`, `Papers.arxiv_2501_02218.IsPiecewiseConstantOn`, `Papers.arxiv_2501_02218.pcJumpSet`, `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.exists_minimal_partition`, `Papers.arxiv_2501_02218.IsPiecewiseConstantOn.approxLim_sub_eq_sum_pcJumpSet`, `Papers.arxiv_2501_02218.PCFun` |
| Section 2: Nonlocal jump energy $H(u)$ (Eq. (2.2)), $\arctan$ reduction, and zero-axis extension | `Papers/arxiv_2501_02218/LowerSemicontinuity.lean`, `Papers/arxiv_2501_02218/DiagonalSymmetry.lean` | `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal`, `Papers.arxiv_2501_02218.nonlocalJumpEnergy`, `Papers.arxiv_2501_02218.nonlocalJumpEnergyReal`, `Papers.arxiv_2501_02218.zeroExtendDensity`, `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_eq_full_essSup`, `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_arctan_iff` |
| Section 3: Symmetric-diagonal sets $\hat{E}$, sublevel sets $L_c(f)$, diagonal envelope $\hat{h}$ (Eqs. (3.1)–(3.2)), Definition 3.1, and Proposition 3.2 | `Papers/arxiv_2501_02218/DiagonalSymmetry.lean`, `Papers/arxiv_2501_02218/LowerSemicontinuity.lean` | `Papers.arxiv_2501_02218.diagSymSet`, `Papers.arxiv_2501_02218.sublevelSet`, `Papers.arxiv_2501_02218.diagEnvelopeEReal_eq_max`, `Papers.arxiv_2501_02218.diagEnvelope_eq_max`, `Papers.arxiv_2501_02218.IsSymmDensity`, `Papers.arxiv_2501_02218.IsDiagDensity`, `Papers.arxiv_2501_02218.nonlocalJumpEnergyEReal_diagEnvelopeEReal`, `Papers.arxiv_2501_02218.nonlocalJumpEnergy_diagEnvelope` |
| Section 3: Cartesian submaximality (Definition 3.3, Eq. (3.3)) & positive-quadrant $\mathrm{ess\,sup}$ extension (Remark 3.4) | `Papers/arxiv_2501_02218/DiagonalSymmetry.lean` | `Papers.arxiv_2501_02218.IsCartesianSubmaximal`, `Papers.arxiv_2501_02218.isCartesianSubmaximal_zeroExtend_iff`, `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal.finset_sum_both_le`, `Papers.arxiv_2501_02218.essSup_posQuadrant_eq_iSup`, `Papers.arxiv_2501_02218.posQuadrantExtend`, `Papers.arxiv_2501_02218.isCartesianSubmaximal_posQuadrantExtend` |
| Section 3: Remark 3.5 examples, counterexamples (Eq. (3.4)), separate submaximality, and concrete benchmark densities | `Papers/arxiv_2501_02218/Examples.lean`, `Papers/arxiv_2501_02218/LowerSemicontinuity.lean` | `Papers.arxiv_2501_02218.sincSumDensity`, `Papers.arxiv_2501_02218.IsSeparatelySubmaximal`, `Papers.arxiv_2501_02218.posZeroTopExtend`, `Papers.arxiv_2501_02218.aeAntitoneCounterexample`, `Papers.arxiv_2501_02218.isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_antitoneOn`, `Papers.arxiv_2501_02218.isSeparatelySubmaximalAllEReal_posZeroTopExtend_of_continuousOn_ae_antitoneOn`, `Papers.arxiv_2501_02218.invAddDensity`, `Papers.arxiv_2501_02218.sincMaxDensity`, `Papers.arxiv_2501_02218.sincConvDensity`, `Papers.arxiv_2501_02218.boundedSincMaxDensity`, `Papers.arxiv_2501_02218.lowerSemicontinuous_nonlocalJumpEnergy_boundedSincMaxDensity` |

## Verification

From the repository root, build and verify the umbrella target with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2501_02218
```

See [Formalization Notes](#formalization-notes) for notes on Remark 3.5.
