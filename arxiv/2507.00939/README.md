# Formalization of *Convergence Rate Analysis for Monotone Accelerated Proximal Gradient Method* (`arXiv:2507.00939v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Convergence Rate Analysis for Monotone Accelerated Proximal Gradient Method*
- **Author(s)**: Zepeng Wang, Juan Peypouquet
- **Copyright**: Copyright © 2026 Zepeng Wang, Juan Peypouquet (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2507.00939> (`arXiv:2507.00939v3`, staged LaTeX source in
  `main.tex`, updated `2026-08-19`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope**: Formalizes every formalizable definition, standing hypothesis, remark, lemma,
  proposition, theorem, and corollary in the compiled body of
  `main.tex` (`arXiv:2507.00939v3`, Sections 1–6, stopping strictly
  at `\end{document}`), with all paper declarations isolated inside
  `namespace Papers.arxiv_2507_00939`:
  - Composite convex optimization $\min_{x \in H} F(x) = f(x) + g(x)$ on an arbitrary complete real
    Hilbert space $H$, where $f : H \to \mathbb{R}$ is $\mu$-strongly convex and $L$-smooth
    ($0 \le \mu \le L$) and $g : H \to \mathbb{R} \cup \{\infty\}$ is proper, convex, and lower
    semicontinuous, together with the Monotone Accelerated Proximal-gradient Method (`M-APM`) driven
    by Nesterov's exact momentum weights $t_0 = 1$, $t_k = (1 + \sqrt{1 + 4 t_{k-1}^2}) / 2$ and
    correction parameter $\gamma \in (0, \infty)$ (reducing to `M-FISTA` at $\gamma = 1$).
  - Strongly convex proximal-gradient descent inequality, inertial iterate identity, Lyapunov energy
    $E_k(x^*) = \frac{1}{2}\|\xi_k - x^*\|^2 + \gamma s t_k(t_k - 1)(F(y_k) - F^*)$ with
    $\xi_k = (t_k - 1)(x_k - y_k) + x_k$ and $E_0 = \frac{1}{2}\|x_0 - x^*\|^2$, one-step Lyapunov
    difference bound, and nonincreasing monotonicity of $(E_k)$ for $s \in (0, 1/L]$ and
    $\gamma \in (0, 2 - s L]$.
  - In the convex setting ($\mu = 0$), for $s \in (0, 1/L]$ and $\gamma \in (0, 2 - s L]$, the
    sublinear objective rate $F(y_k) - F^* \le \frac{\|x_0 - x^*\|^2}{2 \gamma s t_k (t_k - 1)}$
    ($k \ge 1$), weak lower semicontinuity of $F = f + g$ and optimality of weak subsequential
    limit points of $(y_k)$, norm boundedness of $(x_k)$, $(y_k)$, $(z_k)$, the discrete
    integrating-factor / Stolz–Cesàro limit lemma, and optimality of all weak and norm
    subsequential limit points of $(x_k)$, $(y_k)$, $(z_k)$ when $s \in (0, 1/L]$ and
    $\gamma \in (0, 2 - s L)$.
  - In the strongly convex setting ($\mu > 0$, without algorithmic knowledge of $\mu$), the
    Lyapunov energy upper bound, the global linear-plus-sublinear rate for $s \in (0, 1/L]$,
    $\gamma \in \left(\frac{1 - s L}{4}, 2 - s L\right)$, and $k \ge 2$:
    $F(y_k) - F^* \le \frac{\|x_0 - x^*\|^2}{2 \gamma s t_k (t_k - 1)} (1 + \rho)^{-k + 2}$ with
    $\rho = \min\left\{\frac{\mu s (2 - \gamma - s L)}{1 - \mu s (2 - 4\gamma - s L)}, \frac{\mu \gamma s}{2}\right\}$,
    the base specialization $s = \frac{1}{2L}, \gamma = 1$ ($\rho = \frac{\mu}{4L + 5\mu}$), and
    the improved critical-step specialization $s = \frac{1}{L}, \gamma = \frac{2}{3}$
    ($\rho = \frac{\mu}{3L + 5\mu}$).
  - Section 5 generalized non-monotone accelerated proximal method (`G-APM`), its $\gamma = 1$
    reduction to `APM` (`TauCeti.IsAcceleratedProxGradSeq`), its shared inertial iterate identity,
    and the strong-convex rate $F(y_k) - F^* \le \frac{3 L \|x_0 - x^*\|^2}{4 t_k (t_k - 1)}
    \left(1 + \frac{\mu}{3L + 5\mu}\right)^{-k + 2}$ ($k \ge 2$) at $s = \frac{1}{L}$ and
    $\gamma = \frac{2}{3}$.

## Formalization Notes

None.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module |
| :--- | :--- | :--- |
| Section 1 — Problem (1), Eq. (2), and (M-APM) | Composite objective, Nesterov momentum weights `TauCeti.nesterovWeight`, monotone acceptance `Papers.arxiv_2507_00939.mapmNextY`, `M-APM` trajectory predicate `Papers.arxiv_2507_00939.IsMAPMSeq`, `γ = 1` reduction `isMAPMSeq_one_eq_mfista`, canonical recursion `mapmState` / `mapmX` / `mapmY` / `mapmZ` | [`Algorithm.lean`](Papers/arxiv_2507_00939/Algorithm.lean) |
| Section 2.1 — Eqs. (4)–(6) | Gradient mapping `TauCeti.gradMapping`, strongly convex proximal-gradient descent bound `Papers.arxiv_2507_00939.compositeObj_sub_smul_gradMapping_le`, inertial iterate identity `Papers.arxiv_2507_00939.IsMAPMSeq.inertial_identity` | [`Algorithm.lean`](Papers/arxiv_2507_00939/Algorithm.lean) |
| Section 2.1 — Hypothesis 2.1 and Remark 1 | Standing composite-objective assumption `Papers.arxiv_2507_00939.IsCompositeObjective` and convex specialization (`μ = 0`) `Papers.arxiv_2507_00939.isCompositeObjective_zero_iff` | [`Algorithm.lean`](Papers/arxiv_2507_00939/Algorithm.lean) |
| Section 2.2 — Eq. (7) | Inertial sequence `Papers.arxiv_2507_00939.mapmXi`, Lyapunov energy `Papers.arxiv_2507_00939.mapmEnergy`, and initial value `mapmEnergy_zero` | [`Energy.lean`](Papers/arxiv_2507_00939/Energy.lean) |
| Section 2.2 — Proposition 1 | Shared one-step Lyapunov bound `Papers.arxiv_2507_00939.energy_succ_sub_le_of_inertial` and M-APM difference bound `Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_sub_le` | [`Energy.lean`](Papers/arxiv_2507_00939/Energy.lean) |
| Section 2.2 — Remark 3 | Nonincreasing monotonicity of the Lyapunov energy `Papers.arxiv_2507_00939.IsMAPMSeq.antitone_energy` | [`Energy.lean`](Papers/arxiv_2507_00939/Energy.lean) |
| Section 3 — Theorem 2 | Weak lower semicontinuity of `erealCompositeObj`, sublinear objective rate, and optimality of weak subsequential limit points of `(y_k)` (`Papers.arxiv_2507_00939.IsMAPMSeq.convex_rate_and_weak_subseq_min`, `mapmY_convex_rate_and_weak_subseq_min`) | [`ConvexRate.lean`](Papers/arxiv_2507_00939/ConvexRate.lean) |
| Section 3 — Lemma 3 | Norm boundedness of `(x_k)`, `(y_k)`, and `(z_k)` (`Papers.arxiv_2507_00939.IsMAPMSeq.isBounded_range`, `mapm_isBounded_range`) | [`ConvexRate.lean`](Papers/arxiv_2507_00939/ConvexRate.lean) |
| Section 3 — Lemma 4 | Discrete integrating-factor / Stolz–Cesàro limit lemma (`Papers.arxiv_2507_00939.tendsto_of_tendsto_add_mul_sub`, `tendsto_of_tendsto_add_mul_sub_of_not_summable`) | [`ConvexRate.lean`](Papers/arxiv_2507_00939/ConvexRate.lean) |
| Section 3 — Theorem 5 | Asymptotic vanishing `‖x_k - z_k‖ → 0`, `‖x_k - y_k‖ → 0`, `‖z_k - y_k‖ → 0`, and optimality of all weak and norm subsequential limit points (`Papers.arxiv_2507_00939.IsMAPMSeq.weak_subseq_limits_mem_argmin`, `norm_subseq_limits_mem_argmin`) | [`ConvexRate.lean`](Papers/arxiv_2507_00939/ConvexRate.lean) |
| Section 4 — Proposition 6 | Strong-convex Lyapunov energy upper bound (`Papers.arxiv_2507_00939.IsMAPMSeq.energy_succ_le`, `energy_succ_le_of_isMinOn`) | [`StrongConvexRate.lean`](Papers/arxiv_2507_00939/StrongConvexRate.lean) |
| Section 4 — Theorem 7 | Linear rate `Papers.arxiv_2507_00939.mapmLinearRate` and global linear-plus-sublinear convergence rate (`Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_sub_le_strongConvex`, `mapmY_compositeObj_sub_le_strongConvex`) | [`StrongConvexRate.lean`](Papers/arxiv_2507_00939/StrongConvexRate.lean) |
| Section 4 — Remark 8 and Corollary 8 | Base specialization `s = 1 / (2L)`, `γ = 1` with `ρ = μ / (4L + 5μ)` (`Papers.arxiv_2507_00939.mapmLinearRate_one_div_two_mul`, `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_sub_le_one_div_two_mul`) | [`StrongConvexRate.lean`](Papers/arxiv_2507_00939/StrongConvexRate.lean) |
| Section 4 — Remark 9 and Corollary 9 | Critical-step specialization `s = 1 / L`, `γ = 2 / 3` with `ρ = μ / (3L + 5μ)` (`Papers.arxiv_2507_00939.mapmLinearRate_one_div_two_thirds`, `Papers.arxiv_2507_00939.IsMAPMSeq.compositeObj_y_sub_le_one_div_two_thirds`), plus $\ell^2(\mathbb{N})$ benchmark (`Papers.arxiv_2507_00939.exists_infinite_dim_lp_mapm_benchmark`) | [`StrongConvexRate.lean`](Papers/arxiv_2507_00939/StrongConvexRate.lean) |
| Section 5 — (G-APM) and Eq. (16) | Generalized accelerated method `Papers.arxiv_2507_00939.IsGAPMSeq` / `gapmX` / `gapmY`, `γ = 1` equivalence `isAcceleratedProxGradSeq_of_isGAPMSeq_one`, inertial identity `IsGAPMSeq.inertial_identity` | [`GeneralizedAPM.lean`](Papers/arxiv_2507_00939/GeneralizedAPM.lean) |
| Section 5 — Theorem 10 | Strong-convex linear-plus-sublinear rate for `G-APM` at `s = 1 / L`, `γ = 2 / 3` (`Papers.arxiv_2507_00939.IsGAPMSeq.compositeObj_y_sub_le_one_div_two_thirds`, `gapmY_compositeObj_sub_le_one_div_two_thirds`), plus $\ell^2(\mathbb{N})$ benchmark (`exists_infinite_dim_lp_gapm_benchmark`) | [`GeneralizedAPM.lean`](Papers/arxiv_2507_00939/GeneralizedAPM.lean) |
| Umbrella | Public re-export of all paper modules | [`../arxiv_2507_00939.lean`](Papers/arxiv_2507_00939/) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2507_00939
```
