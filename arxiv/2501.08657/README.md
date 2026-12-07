# Formalization of `arXiv:2501.08657`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Giulio Galise and Hitoshi Ishii, *Liouville type results for the fractional truncated Laplacians in a half-space*.

## Source & Attribution

- **Title**: *Liouville type results for the fractional truncated Laplacians in a half-space*
- **Author(s)**: Giulio Galise, Hitoshi Ishii
- **Copyright**: Copyright © 2025 Giulio Galise, Hitoshi Ishii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.08657 (`arXiv:2501.08657v1`); DOI: https://doi.org/10.1088/1361-6544/add835; *Nonlinearity* (2025-05-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, examples, scheme-table critical-exponent bounds, and the Open Problem 2 upper-bound construction in `main.tex` (`arXiv:2501.08657v1`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s.

Three localized inequalities/hypotheses in `main.tex` fail as literally stated in the preprint: the inequality `c_N^+(\gamma) < c(\gamma)` for all `\gamma > 0` in the proof of Lemma 4.1 (`main.tex:1464`), the strict step `-y_N > \sqrt{2} r` in Example 3.9 (`main.tex:1270`, using equation `311224eq3`), and the half-space lower semicontinuity hypothesis `v \in LSC(\mathbb{R}^N_+)` in Lemma A.3 (`main.tex:1964`). Each is formally disproved and sharply repaired under standard Lean axioms (`LiouvilleNonexistence.lean`, `StabilityCounterexample.lean`, `StabilityLemma.lean`), Proposition A.2 (`propS2`) is proved directly without invoking Lemma A.3, and all main theorems and propositions hold without modification; see [Formalization Notes](#formalization-notes) below for details. Among the three open problems posed in Section 1 (`main.tex:286-295`), Open Problems 1 and 3 remain open mathematical questions, while the partial upper bound `p^\star(\mathcal{I}^+_k) \le 1 + 2s/\bar\gamma` cited in Open Problem 2 (`main.tex:289-293`) is formalized and proved directly via whole-space radial-truncation supersolutions (`openProblem2_supersol`, `pStar_max_upper`, `pStar_max_mem_Icc`).

## Formalization Notes

Formalized from `main.tex` (`arXiv:2501.08657v1`, *Nonlinearity*, 2025, DOI `10.1088/1361-6544/add835`). All disproofs, sharp repairs, and downstream proofs below are established under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Confirmed Statement Discrepancies

1. **Unrestricted bound $c_N^+(\gamma) < c(\gamma)$ for $\gamma \in (0, +\infty)$ (`main.tex:1464`, proof of Lemma 4.1)**:
   - **Compiled source claim (`main.tex:1463-1465`, proof of Lemma 4.1)**: Inside the proof of Lemma 4.1, the display at `main.tex:1464` states $c_N^+(0^+) < 0$ and $c_N^+(\gamma) < c(\gamma)$ for $\gamma \in (0, +\infty)$, citing the relation $c_N^+(\gamma) = N c(\gamma) - \int_{\sqrt{N}}^{+\infty} (1 + \tau^2 - \frac{2}{\sqrt{N}}\tau)^{-\gamma/2} \tau^{-1-2s}\,d\tau$.
   - **Mathematical discrepancy**: Because $N \ge 2$ and $\lim_{\gamma \to +\infty} (c_N^+(\gamma) - N c(\gamma)) = 0$ while $c(\gamma) \to +\infty$ as $\gamma \to +\infty$ (`tendsto_cRadial_atTop`), for sufficiently large $\gamma > \tilde\gamma$ we have $c(\gamma) > 0$ and the tail integral is at most $(\sqrt{N})^{-2s}/(2s)$, so $c_N^+(\gamma) > c(\gamma)$.
   - **Formal disproof and sharp repairs (`LiouvilleNonexistence.lean`)**:
     - `Papers.arxiv_2501_08657.erratum_0701peq2_witness` and `Papers.arxiv_2501_08657.erratum_0701peq2_disproof` disprove `∀ γ > 0, cNPlus N s γ < cRadial N s γ` for every `N ≥ 2` and `s ∈ (0, 1)`.
     - `Papers.arxiv_2501_08657.erratum_0701peq2_repair_mul` establishes the valid global bound `cNPlus N s γ < (N : ℝ) * cRadial N s γ` for all `γ > 0`.
     - `Papers.arxiv_2501_08657.erratum_0701peq2_repair_le_gammaTilde` and `Papers.arxiv_2501_08657.erratum_0701peq2_repair_le_gammaPlus` recover `cNPlus N s γ < cRadial N s γ` on the valid intervals `(0, gammaTilde N s]` and `(0, gammaPlus N s]`.
     - Lemma 4.1 itself (`lemma_T49_1`) holds unconditionally because only the strict inequality at $\tilde\gamma$ and the behavior near $0^+$ and $+\infty$ are needed.

2. **Boundary strict inequality $-y_N > \sqrt{2} r$ (`main.tex:1270`, proof of Example 3.9)**:
   - **Compiled source claim (`main.tex:1236-1239, 1268-1270`, Example 3.9)**: Assuming $r > 0$ and $y_N \le -\sqrt{2} r$ (equation `311224eq3` inside Example 3.9), the proof writes for $x \in \mathbb{R}^N_+$ that $|x - y| \ge x_N - y_N > -y_N > \sqrt{2} r$.
   - **Mathematical discrepancy**: At the equality case $y_N = -\sqrt{2} r$ (which satisfies both $y_N \le -\sqrt{2} r$ and $y \in \mathbb{R}^N \setminus \overline{\mathbb{R}^N_+}$), one has $-y_N = \sqrt{2} r$, so $-y_N > \sqrt{2} r$ fails.
   - **Formal disproof and sharp repair (`LiouvilleNonexistence.lean`)**:
     - `Papers.arxiv_2501_08657.erratum_311224eq3_step_disproof` constructs the boundary point `y = (-Real.sqrt 2 * r) • eLast N` for any `N ≥ 1` and `r > 0`, showing `y ∉ closure (halfSpacePos N)`, `lastCoord y ≤ -Real.sqrt 2 * r`, and `¬ (-lastCoord y > Real.sqrt 2 * r)`.
     - `Papers.arxiv_2501_08657.erratum_311224eq3_step_repair` proves the exact intended distance inequality `Real.sqrt 2 * r < ‖x - y‖` directly from `x_N > 0` and `-y_N ≥ \sqrt{2} r`: $|x - y| \ge x_N - y_N > -y_N \ge \sqrt{2} r$. Thus `example_311224eq3` holds as stated under $y_N \le -\sqrt{2} r$.

3. **Lower semicontinuity domain $v \in LSC(\mathbb{R}^N_+) \cap \mathcal{S}$ in Lemma A.3 (`main.tex:1964-1979`)**:
   - **Compiled source claim (`main.tex:1964-1979`, Lemma A.3)**: Lemma A.3 assumes $v \in LSC(\mathbb{R}^N_+) \cap \mathcal{S}$, $v_\varepsilon \in LSC(\mathbb{R}^N) \cap \mathcal{S}$ is a viscosity supersolution of $\mathcal{I} v_\varepsilon + v_\varepsilon^q \le g_\varepsilon$ in $\mathbb{R}^N_+$ with $g_\varepsilon \to 0$ locally uniformly in $\mathbb{R}^N_+$, and $v_\varepsilon > v \ge -C$ on $\mathbb{R}^N$ with $v_\varepsilon \to v$ pointwise on $\mathbb{R}^N$, concluding that $v$ is a viscosity supersolution of $\mathcal{I} v + v^q \le 0$ in $\mathbb{R}^N_+$.
   - **Mathematical discrepancy**: Lower semicontinuity of $v$ only on the open half-space $\mathbb{R}^N_+$ does not prevent $v$ from having a strictly lower semicontinuous discontinuity along a line outside $\mathbb{R}^N_+$ accessed by the nonlocal tail integrals. Explicitly, in dimension $N = 2$ with $\mathcal{I} = \mathcal{I}^+_2$, $s = 1/4$, and $q = 2$, let $\chi \in C_c^\infty((-3, -1))$ be nonnegative with $\chi \not\equiv 0$, $g(t) = (1 + t^2)^{-1/4}$ (satisfying $(-\Delta)^{1/4} g(t) = c_0 (1 + t^2)^{-3/4}$ by the Möbius transformation), $\beta \in C_c^\infty((-1, 1))$ with $\beta(0) = 1$, and $\eta_\varepsilon = \min(\varepsilon, 1)^8$. Then $v(x_1, x_2) = \chi(x_2)\mathbf{1}_{\{x_1 = 0\}}$ satisfies $v \equiv 0$ in $\mathbb{R}^2_+$ (hence $v \in LSC(\mathbb{R}^2_+) \cap \mathcal{S}$ and $v \ge 0$), $v_\varepsilon(x_1, x_2) = \varepsilon + \varepsilon g(x_1 / \eta_\varepsilon) + \beta(x_1 / \eta_\varepsilon)\chi(x_2) \in C^2(\mathbb{R}^2) \cap \mathcal{S}$ satisfies $v_\varepsilon > v$ and $v_\varepsilon \to v$ pointwise on $\mathbb{R}^2$, and $g_\varepsilon := \max(0, \mathcal{I}^+_2 v_\varepsilon + v_\varepsilon^2) \to 0$ uniformly on $\mathbb{R}^2_+$ as $\varepsilon \to 0^+$, yet testing $v$ from below by $\varphi \equiv 0$ at $x_0 = e_2 \in \mathbb{R}^2_+$ gives $\mathcal{I}^+_2 v(e_2) + v(e_2)^2 > 0$.
   - **Formal disproof and sharp repairs (`StabilityCounterexample*.lean`, `StabilityLemma.lean`)**:
     - `Papers.arxiv_2501_08657.erratum_stability_witness` (`StabilityCounterexample.lean`) constructs the concrete witness `(stabilityCeLimit, stabilityCeApprox, stabilityCeRhs)` using `StabilityCounterexampleMobius.lean`, `StabilityCounterexampleProfiles.lean`, and `StabilityCounterexampleEstimates.lean`.
     - `Papers.arxiv_2501_08657.erratum_stability_eps_disproof`, `Papers.arxiv_2501_08657.erratum_stability_disproof`, and `Papers.arxiv_2501_08657.erratum_stability_le_disproof` disprove both the continuous-parameter ($\varepsilon \to 0^+$) and sequential forms under `LowerSemicontinuousOn v (halfSpacePos N)`, even under the standing hypotheses `2 ≤ N` and `1 ≤ op.rank ≤ N`.
     - Sharp repairs (`StabilityLemma.lean`): `stability` and `stability_eps` require global `LowerSemicontinuous v` on $\mathbb{R}^N$, matching where the Fatou argument evaluates $v$ along $x_\varepsilon \pm \tau\xi$; `stability_zero_ext` and `stability_eps_zero_ext` recover the exact `LowerSemicontinuousOn v (halfSpacePos N)` hypothesis whenever $v \ge 0$ everywhere and $v = 0$ on $\mathbb{R}^N \setminus \mathbb{R}^N_+$. Proposition A.2 (`propS2` in `AppendixStability.lean`) is proved directly without invoking Lemma A.3, so all downstream propositions and theorems remain intact.

### Minor Editorial and Formalization Notes

1. **Global comparison display (`main.tex:127`, Section 1)**: The right-hand side prints $\mathcal{I}^\pm_k u(x_0) \ge \mathcal{I}^\pm_k u(x_0)$ rather than $\mathcal{I}^\pm_k v(x_0)$ (`truncFracOp_mono_at` in `OperatorCalculus.lean`).
2. **Viscosity subsolution inequality (`main.tex:354`, Definition 2.3)**: The parenthetical subsolution inequality prints $\mathcal{I} u(x_0) + f(x_0, u(x_0)) \ge 0$ instead of evaluating $\mathcal{I}$ on the patched function $\psi$ (`IsViscositySubsol` in `Defs.lean`).
3. **Scheme table $\mathcal{I}^+_N$ row (`main.tex:276-279`)**: The $\mathcal{I}^+_N$ row repeats the piecewise case distinction `k = 1 and s \in [1/2, 1)` from the $\mathcal{I}^+_k$ ($k < N$) row above it, even though $N \ge 2$ (`pStar_max_lower_of_lt` in `CriticalExponents.lean`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2501_08657/Defs.lean) | Half-space geometry (`halfSpacePos`, `lastCoord`, `eLast`), fractional normalizing constant `fracConst`, growth space `MemGrowthSpaceOn`, directional and truncated operators (`dirFracOp`, `truncFracOpMin`, `truncFracOpMax`, `truncFracOp`), viscosity solutions |
| [`OperatorCalculus.lean`](Papers/arxiv_2501_08657/OperatorCalculus.lean) | Integrability of second differences, global comparison, scaling/translation, subadditivity/superadditivity, frame attainment, classical-to-viscosity criteria |
| [`RadialOperators.lean`](Papers/arxiv_2501_08657/RadialOperators.lean) | Symmetrized second-order bounds, logarithmic bounds, improper integral calculus, logarithmic principal-value helper `seriesIntegralJ` |
| [`RadialRepresentation.lean`](Papers/arxiv_2501_08657/RadialRepresentation.lean) | Radial integral evaluation $I(|x|, \theta)$, monotonicity and convexity in $\theta^2$, extremal frame attainment for $\mathcal{I}^+_k$ and $\mathcal{I}^-_N$ |
| [`Preliminaries.lean`](Papers/arxiv_2501_08657/Preliminaries.lean) | Smooth $C^3$ cubic-matched radial profiles $v_\gamma$, $v_{-\gamma}$ and parametric differentiation (`hasFDerivAt_dirFracOp`, Lemma 2.7) |
| [`StabilityLemma.lean`](Papers/arxiv_2501_08657/StabilityLemma.lean) | Viscosity supersolution stability (`stability`, `stability_eps`, `stability_zero_ext`, `stability_eps_zero_ext`, Lemma A.3) |
| [`StabilityCounterexampleMobius.lean`](Papers/arxiv_2501_08657/StabilityCounterexampleMobius.lean) | 1D conformal profile `g1D` and Möbius fractional identity `g1DIntegral_eq` |
| [`StabilityCounterexampleProfiles.lean`](Papers/arxiv_2501_08657/StabilityCounterexampleProfiles.lean) | Cutoff/concentration profiles (`bump1D`, `chi1D`, `etaScale`, `stabilityCeLimit`, `stabilityCeApprox`, `stabilityCeRhs`), half-space LSC, and pointwise convergence |
| [`StabilityCounterexampleEstimates.lean`](Papers/arxiv_2501_08657/StabilityCounterexampleEstimates.lean) | Fractional operator estimates (`stabilityCeApprox_isViscositySupersol`) and uniform RHS decay (`stabilityCeRhs_tendsto_zero`) |
| [`StabilityCounterexample.lean`](Papers/arxiv_2501_08657/StabilityCounterexample.lean) | Explicit witness (`erratum_stability_witness`) and formal disproofs (`erratum_stability_eps_disproof`, `erratum_stability_disproof`, `erratum_stability_le_disproof`) of literal Lemma A.3 without global LSC |
| [`AppendixStability.lean`](Papers/arxiv_2501_08657/AppendixStability.lean) | Power-transform invariance (`propS`, `propS2`, Propositions A.1 and A.2) |
| [`SymmetricQuadIntegrals.lean`](Papers/arxiv_2501_08657/SymmetricQuadIntegrals.lean) | Symmetric quadratic fractional kernels, radial $\mathcal{I}^-_N$ characteristic exponent `cRadial` ($c(\gamma)$), unique positive root `gammaTilde` ($\tilde\gamma$) |
| [`CharacteristicExponents.lean`](Papers/arxiv_2501_08657/CharacteristicExponents.lean) | Principal-value $\mathcal{I}^+_k$ exponents (`cHatPos`, `cPerp`, `cTrunc`), unique root `gammaBar` ($\bar\gamma \in (0, 1)$), and negative-power exponent `cHatNeg` |
| [`HalfSpacePowBarrier.lean`](Papers/arxiv_2501_08657/HalfSpacePowBarrier.lean) | Half-space power barrier $(x_N)_+^\mu$ (`halfSpacePow`, `halfSpacePowConst`), Proposition 2.9, and Remark 4.4 |
| [`FractionalTorsion1D.lean`](Papers/arxiv_2501_08657/FractionalTorsion1D.lean) | 1D fractional torsion bump `torsion1DBump` and exact 1D fractional torsion identity (`torsion1D_unit_eq`, `torsion1D_eq3`, `dirFracOp_torsion1D_coord`) |
| [`StrongMinimumPrinciple.lean`](Papers/arxiv_2501_08657/StrongMinimumPrinciple.lean) | Quantitative minimum principle (`prop_w`, `prop_extended`), strong minimum principle (`strongMinimumPrinciple`), and half-space cutoff estimates |
| [`Subsolutions.lean`](Papers/arxiv_2501_08657/Subsolutions.lean) | Strict exterior subsolution barriers (`propSubsol`, `propSubsol2`, `propSubsol3`) and half-space decay lower bounds (`decayestimate`, `decayestimate2`, `decayestimate3`) |
| [`ExistenceSupersolutions.lean`](Papers/arxiv_2501_08657/ExistenceSupersolutions.lean) | Existence constructions (`th1`, `lemma_T49_1`, `prop_T49_2`, `remark_T49_3`, `thIN`, `th_singular`) |
| [`LiouvilleNonexistence.lean`](Papers/arxiv_2501_08657/LiouvilleNonexistence.lean) | Nonexistence results (`thmsingular`, `prop_1novprop1`, `th_INsublinear`, `th3`, `th4`), global zero extension, `example_311224eq3`, and errata disproofs/repairs |
| [`CriticalExponents.lean`](Papers/arxiv_2501_08657/CriticalExponents.lean) | Remark 2.10, solution classes, critical exponents `pStar`/`pSubStar`/`pSubStarLittleO`, full scheme table, and Open Problem 2 upper bound |
| [`Validation.lean`](Papers/arxiv_2501_08657/Validation.lean) | Concrete `EuclideanSpace ℝ (Fin 2)` non-vacuity witnesses and joint consistency checks |

## Main Formalized Results

- **Section 1 & Section 5 (Main Theorems & Critical Exponents)**:
  - `th3` (`main.tex:147-157`), `th3_global_zero`: Liouville nonexistence for $\mathcal{I}^+_k$ when $0 < p < 1 + 2s / (\bar\gamma + 1)$ ($k \ge 2$ or $s < 1/2$).
  - `th4` (`main.tex:161-164`), `th4_global_zero`: Liouville nonexistence for $\mathcal{I}^+_1$ when $s \in [1/2, 1)$ and $0 < p < 1 / (1 - s)$.
  - `th1` (`main.tex:168-177`): periodic 1D-torsion comb supersolutions in $C^{0,s}(\mathbb{R}^N) \cap L^\infty(\mathbb{R}^N)$ for $\mathcal{I}^-_k$ ($1 \le k < N$) and any $p > 0$.
  - `th_INsublinear` (`main.tex:183-193`): Liouville nonexistence for $\mathcal{I}^-_N$ when $0 < p \le 1$.
  - `thIN` (`main.tex:208-217`): continuous bounded positive decaying supersolutions for $\mathcal{I}^-_N$ when $p > 1 + 2s / \gamma^+$, with $\gamma^+ \in (\tilde\gamma, \infty)$.
  - `thmsingular` (`main.tex:223-239`), `thmsingular_little_o`: nonexistence for all $\mathcal{I}^\pm_k$ when $p \le 0$ under polynomial growth $\alpha < 2s/(1-p)$ or $u(x) = o(|x|^{2s/(1-p)})$.
  - `th_singular` (`main.tex:243-249`): global $C^{0,2s/(1-p)}(\mathbb{R}^N) \cap C^\infty(\mathbb{R}^N_+)$ positive supersolutions for $\mathcal{I}^-_k$ ($1 \le k \le N$) and $\mathcal{I}^+_N$ when $p < -1$.
  - `pStar`, `pSubStar`, `pSubStarLittleO` (`main.tex:254-282`), `pStar_min_lt` through `pSubStar_max_eq_ge_neg_one`: critical exponents and every entry in the Introduction scheme table, plus `openProblem2_supersol` and `pStar_max_upper` for Open Problem 2 (`main.tex:289-293`).
- **Section 2 (Preliminaries)**: `MemGrowthSpaceOn`, `IsViscositySupersol`, `IsViscositySubsol`, `prop_w`, `prop_extended`, `strongMinimumPrinciple`, `hasFDerivAt_dirFracOp` (Lemma 2.7), `prop_0801prop1`, `remark_T49_5`.
- **Section 3 (Liouville-Type Results & Barriers)**: `prop_1novprop1` (and growth-free remark `prop_1novprop1_remark`), `propSubsol`/`decayestimate`, `propSubsol2`/`decayestimate2`, `propSubsol3`/`decayestimate3`, `example_311224eq3`.
- **Section 4 & Appendix (Existence & Exponent Transfers)**: `lemma_T49_1`, `prop_T49_2`, `remark_T49_3`, `remark_139eq1`, `propS`, `propS2`, `stability`, `stability_eps`.
