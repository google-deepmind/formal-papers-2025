# Time-Optimal Synchronisation to Self-Sustained Oscillations under Bounded Control

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, and A. Prados,
*Time-optimal synchronisation to self-sustained oscillations under bounded control*,
Phys. Rev. Research **7**, 043187 (2025) (`arXiv:2507.19560v2`).

## Formalization Notes

All compiled definitions, equations (`Eqs. (1)–(21)`), main results (`1`–`4`), and End Matter Appendix derivations in `main.tex` (`arXiv:2507.19560v2`, Phys. Rev. Research 7, 043187 (2025)) hold under the paper's standing classical Liénard hypotheses (`ODE.IsLienard`) and the following local clarifications:

- **Non-degeneracy at $x_1$-axis crossings along critical trajectories (`Main Result 3`, `IsCriticalTrajectory.axis_crossings_eq_bang_switches`)**: The converse characterization that every interior $x_1$-axis crossing $x_2(t_s) = 0$ is a switching point ($p_2(t_s) = 0$) requires $V'(x_1(t_s)) \neq F(t_s)$ at interior $x_1$-axis crossings on each open bang interval $(\tau_k, \tau_{k+1})$ (ruling out degenerate equilibrium segments where $V'(x_1) = \pm K$ and $x_2 \equiv 0$). This sharp condition applies both outside and inside the limit cycle, including crossings with $|V'(x_1)| \le K$.
- **Single-bang exterior sign obstruction vs. numerical phase portrait (`exterior_axis_initial_two_bang_criterion`, Section IV.A)**: `exterior_axis_initial_two_bang_criterion` proves the analytical obstruction that any 1-bang (zero-switch) exterior PMP extremal terminating at a non-extreme limit-cycle point ($x_2(t_f) \neq 0$) satisfies $p_2(t_f / 2)\, x_2(t_f) < 0$ and $F(t_f / 2)\, x_2(t_f) < 0$ (ruling out $F(0^+) x_2(t_f) > 0$). The stronger statement in Section IV.A (`Fig. 1`, left, $K = 2$) that two bangs are always necessary for initial points on the $x_1$-axis is a numerical property of the global optimal phase portrait at large $K$ (for smaller bounds $K < K_{c1}$, optimal 1-bang critical trajectories `BL+` / `BR-` can start on the $x_1$-axis at $\pm x_{c1}$).

## Source & Attribution

- **Title**: *Time-optimal synchronisation to self-sustained oscillations under bounded control*
- **Author(s)**: C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados
- **Copyright**: Copyright © 2025 C. Ríos-Monje, C. A. Plata, D. Guéry-Odelin, A. Prados (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.19560 (`arXiv:2507.19560v2`); DOI: https://doi.org/10.1103/ydzs-l1zd; Phys. Rev. Research 7, 043187 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

Every analytical definition, equation (`Eqs. (1)–(21)`), main result (`1`–`4`), and End Matter Appendix derivation in `main.tex` (`arXiv:2507.19560v2`), together with the analytical van der Pol terminal-bang laws and bang-count / axis-crossing results, is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2507_19560`. The numerical backward-integration phase portraits and plots (Figures 1–4) are outside the scope of the formal theorems.

## Module Map

- [`Papers/arxiv_2507_19560/PontryaginModel.lean`](Papers/arxiv_2507_19560/PontryaginModel.lean): driven Liénard control system (`Eqs. (1)–(5)`), Pontryagin Hamiltonian (`Eq. (6)`), costate adjoint vector field (`Eq. (7)`), $C^2$ limit-cycle defining function $\chi_{\ell c}$ (`Eqs. (5), (17)`), first- and second-order directional derivatives (`Eqs. (17), (19)–(20)`), and Pontryagin Maximum Principle extremals (`Eqs. (6)–(9)`).
- [`Papers/arxiv_2507_19560/BangBangAndTerminal.lean`](Papers/arxiv_2507_19560/BangBangAndTerminal.lean): inversion symmetry $(x, p, F) \mapsto (-x, -p, -F)$, positive costate rescaling, bang-bang control law $F(t) = \operatorname{sgn}(p_2(t)) K$ (`Main Result 1`, `Eq. (10)`), Kelley condition ruling out singular arcs (`Eqs. (12)–(14)`), and terminal costate characterization for non-extreme and extreme terminal states (`Main Result 2`, `Eqs. (11a)–(11b), (15)–(16)`).
- [`Papers/arxiv_2507_19560/CriticalAndFinalBang.lean`](Papers/arxiv_2507_19560/CriticalAndFinalBang.lean): critical trajectories terminating at $(\pm x_{\ell c}^{\max}, 0)$, equivalence between switching points and $x_1$-axis crossings (`Main Result 3`), and first- and second-order terminal bang sign laws including the small-bound critical trajectories `BL+` and `BR-` (`Main Result 4`, `Eqs. (17)–(21)`).
- [`Papers/arxiv_2507_19560/VanDerPolAndBangCount.lean`](Papers/arxiv_2507_19560/VanDerPolAndBangCount.lean): specialization to the van der Pol oscillator $h(x) = x^2 - 1$, $V(x) = x^2 / 2$, terminal sign obstruction for 1-bang exterior PMP extremals at non-extreme target states, bang-count classifications (`1`- and `2`-bang protocols), and exact equality between critical-trajectory switching points and interior $x_1$-axis crossings under $V'(x_1) \neq F$.
- [`PaperLib/Analysis/ODE/LienardFlow.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/ODE/LienardFlow.lean): general reusable theory of classical Liénard oscillators ($\ddot{x} + \mu h(x)\dot{x} + V'(x) = 0$), Liénard-plane conjugacy, energy coercivity, uniform Carathéodory trajectory bounds, global forward semiflow, and van der Pol instantiation.
