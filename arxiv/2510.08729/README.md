# Lean 4 Formalization of `arXiv:2510.08729v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Sanchita Pramanik and Timir Karmakar, *"An investigation into the combined effect
of steady and pulsatile flow within a wavy channel filled with an anisotropic porous medium"*
(`arXiv:2510.08729v1`, `manuscript.tex`) in Lean 4 inside
`namespace Papers.arxiv_2510_08729`.

## Source & Attribution

- **Title**: *An investigation into the combined effect of steady and pulsatile flow within a wavy channel filled with an anisotropic porous medium*
- **Author(s)**: Sanchita Pramanik, Timir Karmakar
- **Copyright**: Copyright © 2025 Sanchita Pramanik, Timir Karmakar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.08729 (`arXiv:2510.08729v1`); arXiv physics.flu-dyn (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formal claims in this directory are verified with zero `sorry`s and solely under **standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
additional axioms.

- **Analytical content formalized**:
  - **Section 2 (`manuscript.tex:118-232`) & opening of Section 3 (`233-246`)**: wavy channel
    geometry (with Case-1 wavelength repair for `manuscript.tex:119`), dimensional and
    dimensionless steady/pulsatile/time-dependent Darcy–Brinkman PDE and boundary-condition
    predicates, harmonic superposition and time-harmonic extraction converse, phasor vs. physical
    real flow-rate reconciliation, full dimensional/dimensionless `iff` equivalences, `Wo = 0`
    steady specialization, and `O(δ^4)` perturbation coefficient separation.
  - **Section 3.1 (`manuscript.tex:247-286, 313-321`)**: closed-form `O(1)` pulsatile pressure
    gradient `P1` and velocities `(up0, vp0, Pp0)`, complex Brinkman dispersion non-degeneracy
    (`sinh z ≠ z cosh z` for `Re(z) ≠ 0`), moving-boundary Leibniz flux-to-impermeability proof,
    full leading-order BVP verification and `C^2` uniqueness, and steady (`Wo = 0`) sign
    properties (`P1Steady < 0`, `us0 > 0`).
  - **Section 3.2 (`manuscript.tex:287-352`)**: `O(δ^2)` pressure-gradient elimination (`Eqs. 310,
    326`), closed-form forcing `F`, integral `G`, coefficients `c1, c3` (`b1 = 0, c2 = 0`), third-order
    ODE and full 2D `IsFirstOrderPulsatile` BVP verification, and real-valued `Wo = 0` steady
    specialization (`us1`).
  - **Section 4 Table 1 & Section 4.3.1 (`manuscript.tex:364-377, 548-569`)**: steady, pulsatile,
    combined, and time-averaged shear stress definitions, full-period vs. half-period averaging
    identities, pulsatile boundary layer thickness radical identity
    `Re √((i Wo + α^2) / M) = S`, strict monotonicity in `Wo`, `α`, `Da`, and `M`, and clear-flow
    limit `δ_puls → √(2 / Wo)` as `α → 0`, `M = 1`.
  - **Section 5 (`manuscript.tex:602-745`)**: far-from-wall Darcy `O(1)` and `O(δ^2)` solutions,
    real-part time-domain reduction with oscillatory factor `Σ(t)`, uniform bound
    `|Σ(t)| ≤ (α^2 + Wo)(α^2 λ^2 + Wo)`, `M → 0^+` Brinkman-to-Darcy interior convergence, sharp
    steady crest flow-reversal criterion, and Case-1 repairs for two Table 2 rows (`manuscript.tex:686,
    722`).
  - **Section 6 (`manuscript.tex:750-776`)**: flat-wall (`a = 0, M = 1`) reduction (including
    vanishing of `O(δ^2)` corrections), `csgn` square-root branch identity `√(z^2) = csgn(z) * z`,
    Loudon–Tordesillas clear-flow `O(α^2)` asymptotics as `α → 0`, and joint non-vacuity witnesses
    across all exact governing PDE and perturbation BVP predicates.
- **Plot & qualitative discussion sections**: Numerical streamline/velocity/pressure-drop figures and
  qualitative plot discussions in Sections 4.1–4.3 (beyond Table 1 and Section 4.3.1), Section 6
  Fig. 11 curve comparisons, Section 7 arterial plot discussions (`Da = 1`), and Section 8 prose
  conclusions are descriptive commentary on plotted profiles and do not contain formal analytical
  claims beyond the formulas already formalized above.

## Module Inventory

| Module | Source Coverage | Main Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2510_08729.lean](Papers/arxiv_2510_08729/) | Top-level re-export | Re-exports all seven modules |
| [Defs.lean](Papers/arxiv_2510_08729/Defs.lean) | Geometry, PDEs, dispersion | `wavyWall`, `dimWavyWall`, `partial{X,Y,XX,YY,XY,YX}`, `sinh_ne_mul_cosh_of_re_ne_zero`, `brinkmanDenom_ne_zero`, PDE/BC predicates |
| [Formulation.lean](Papers/arxiv_2510_08729/Formulation.lean) | Sec. 2, Sec. 3 intro | `harmonicField`, `isTimeDepDarcyBrinkmanDim_of_steady_and_pulsatile`, `isSteady_and_pulsatile_of_timeDep`, `isPulsatileDarcyBrinkmanDim_iff_dimensionless`, `perturbation_order_zero_and_two`, wall erratum |
| [LeadingOrder.lean](Papers/arxiv_2510_08729/LeadingOrder.lean) | Sec. 3.1 (`O(1)`) | `P1`, `a1`, `up0`, `vp0`, `Pp0`, `wall_normal_vel_zero_of_const_flux`, `isLeadingOrderPulsatile_solution`, `leadingOrder_unique_of_contDiff`, `P1Steady_neg`, `us0_pos` |
| [FirstOrder.lean](Papers/arxiv_2510_08729/FirstOrder.lean) | Sec. 3.2 (`O(δ^2)`) | `pressure_elimination_general`, `firstOrderF`, `firstOrderG`, `c1Coeff`, `c3Coeff`, `up1`, `vp1`, `Pp1`, `isFirstOrderPulsatile_solution`, `us1_coe` |
| [ShearAndBoundaryLayer.lean](Papers/arxiv_2510_08729/ShearAndBoundaryLayer.lean) | Sec. 4 Table 1 & Sec. 4.3.1 | `tauS`, `tauP`, `tauSP`, `tauAvg_full_period`, `tauAvg_half_period`, `blDecayS`, `pulsBoundaryLayer`, `re_sqrt_puls_eq_blDecayS`, monotonicity, `tendsto_pulsBoundaryLayer_clearFlow` |
| [DarcyAsymptotics.lean](Papers/arxiv_2510_08729/DarcyAsymptotics.lean) | Sec. 5 (Darcy & Table 2) | `P1Darcy`, `up0Darcy`, `up1Darcy`, `sigmaDarcy_le`, `tendsto_P1_to_P1Darcy`, `tendsto_up0_to_up0Darcy`, `usDarcy_crest_reversal_iff`, Table 2 errata |
| [SpecialCases.lean](Papers/arxiv_2510_08729/SpecialCases.lean) | Sec. 6 & non-vacuity | `flatPulsatileU0`, `up0_flat_eq`, `up1_flat_eq_zero`, `csgn`, `sqrt_sq_eq_csgn_mul`, `loudonTordesillasU0`, `flatPulsatileU0_isBigO_loudonTordesillas`, `nonvacuous_exact_governing_pdes`, `nonvacuous_full_pipeline_wavyChannel` |

## Formalization Notes

Three minor discrepancies in the compiled preprint (`arXiv:2510.08729v1`) are proved by
standard-Lean-axiom counterexamples and repaired in-place (see [Formalization Notes](#formalization-notes) for full
formulas and exact theorem names):

1. `manuscript.tex:119`: dimensional upper wall $H^*(x^*) = b(1 + a \sin(2\pi x^*))$ omits the
   wavelength divisor `/ L` inside $\sin(2\pi x^* / L)$.
2. `manuscript.tex:686`: Table 2 row $(t = 4 T_p / 4, \lambda = 1)$ reports `|y| > 0.75 (Circulation)`,
   whereas the composite Darcy velocity vanishes identically (`table2Composite 1 y 4 = 0`), and for
   $\lambda > 1$ the threshold is $y > 1.3 / \sqrt{3} \approx 0.7506$.
3. `manuscript.tex:722`: Table 2 row $(t = 7 T_p / 4, \lambda = 1.75)$ reports `|y| > 1.3
   (No circulation)`, whereas interior points below $H(0.25) = 1.3$ already satisfy
   `table2Composite < 0` (e.g. at $y = 1.295$).

All counterexamples, disproofs, and repairs below are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2510_08729` using the
paper's standing assumptions and exact governing equations.

### 1. Missing Wavelength Factor $1 / L$ in the Dimensional Wavy Wall (`manuscript.tex:119`, `arXiv:2510.08729v1`)

- **Statement in compiled source**: Section 2 (`manuscript.tex:119`) writes
  $$H^*(x^*) = b\bigl(1 + a \sin(2\pi x^*)\bigr)$$
  while defining $b$ as the channel mean half-width, $ba$ as the amplitude, and $L$ as the
  wavelength (shown geometrically in Fig. 1, `Geometry.png`), and immediately introducing the
  dimensionless axial coordinate $x = x^* / L$ (`manuscript.tex:198`) and dimensionless upper wall
  $H(x) = 1 + a \sin(2\pi x)$ (`manuscript.tex:119, 220, 405`).
- **Discrepancy**: For any $L \neq 1$, the literal expression $b(1 + a \sin(2\pi x^*))$
  (`Papers.arxiv_2510_08729.paperLiteralDimWavyWall`) has period $1$ rather than $L$ and fails
  to match $b H(x^* / L)$ under the paper's non-dimensionalization $x = x^* / L$.
- **Formal counterexample & repair** (`Papers/arxiv_2510_08729/Formulation.lean`):
  - `Papers.arxiv_2510_08729.paperLiteralDimWavyWall_ne_dimWavyWall`: at $(b, a, L, x^*) =
    (1, 0.3, 2, 0.25)$, `paperLiteralDimWavyWall` and the true rescaled profile disagree.
  - `Papers.arxiv_2510_08729.paperLiteralDimWavyWall_not_periodic`: for $L = 1.5$,
    `paperLiteralDimWavyWall 1 0.3 (0.25 + 1.5) ≠ paperLiteralDimWavyWall 1 0.3 0.25`.
  - `Papers.arxiv_2510_08729.dimWavyWall` defines $H^*(x^*) = b(1 + a \sin(2\pi x^* / L))$,
    proved $L$-periodic (`dimWavyWall_periodic`), positive for $b > 0$ and $|a| < 1$
    (`dimWavyWall_pos`), and equal to $b \cdot \mathrm{wavyWall}\ a\ (x^* / L)$
    (`dimWavyWall_eq_b_mul_wavyWall`), making all dimensional/dimensionless PDE and flux
    equivalences hold without further modification.

### 2. Table 2 Flow-Reversal Entry at $t = 4 T_p / 4$, $\lambda = 1$ (`manuscript.tex:686`, `arXiv:2510.08729v1`)

- **Statement in compiled source**: Table 2 (`manuscript.tex:686`, parameters $\delta = 0.3$,
  $a = 0.3$, $Da = 0.01$ i.e. $\alpha = 10$, $\chi = 1$, $\mathrm{Wo} = 100$, at the crest
  $x = 0.25$ with $H(0.25) = 1.3$ and half-period $T_p = \pi / \mathrm{Wo}$ matching the cycle
  $0, T_p/4, \dots, 8 T_p/4$ in Fig. 6 and Table 2) lists for $t = 4 T_p / 4$ and $\lambda = 1$:
  `R_zone: |y| > 0.75 (Circulation)`.
- **Discrepancy**: At $t = 4 T_p / 4 = \pi / \mathrm{Wo}$, one has $\cos(\mathrm{Wo}\, t) = -1$ and
  $\sin(\mathrm{Wo}\, t) = 0$, so $\Sigma(t) = -(\alpha^4 \lambda^2 + \mathrm{Wo}^2)$. With
  $\chi = 1$ and $\lambda = 1$, both the $O(1)$ term $(1 + \cos(\mathrm{Wo}\, t)) / H$ and the
  $O(\delta^2)$ coefficient $(\lambda^2 - 1)$ vanish identically. Thus the composite far-from-wall
  Darcy velocity $u^{\mathrm{Darcy}}(0.25, y, \pi / \mathrm{Wo})$ is identically $0$ for every
  $y \in \mathbb{R}$, leaving no region where $u^{\mathrm{Darcy}} < 0$. Moreover, for $\lambda > 1$,
  the threshold is $y > 1.3 / \sqrt{3} \approx 0.7506$ rather than $|y| > 0.75$.
- **Formal witness & repair** (`Papers/arxiv_2510_08729/DarcyAsymptotics.lean`):
  - `Papers.arxiv_2510_08729.table2_k4_lam1_identically_zero`: proves `table2Composite 1 y 4 = 0`
    for all $y \in \mathbb{R}$.
  - `Papers.arxiv_2510_08729.table2_k4_gt_one_reversal_iff` and
    `Papers.arxiv_2510_08729.table2_k4_gt_one_circulation_exists`: prove that for every
    $\lambda > 1$ and $y \ge 0$, `table2Composite lam y 4 < 0 ↔ (13 / 10) / √3 < y`, and that
    interior points with negative velocity exist on $[0, 1.3)$.

### 3. Table 2 Flow-Reversal Classification at $t = 7 T_p / 4$, $\lambda = 1.75$ (`manuscript.tex:722`, `arXiv:2510.08729v1`)

- **Statement in compiled source**: Table 2 (`manuscript.tex:722`, same parameters as above) lists
  for $t = 7 T_p / 4 = 7\pi / (4 \mathrm{Wo})$ and $\lambda = 1.75$:
  `R_zone: |y| > 1.3 (No circulation)`, alongside $H(0.25) = 1.3$.
- **Discrepancy**: At $\mathrm{Wo} = 100$, $\alpha = 10$, $\delta = 0.3$, $a = 0.3$, $\chi = 1$,
  $t = 7\pi / 400$, and $\lambda = 1.75$, we have $\cos(\mathrm{Wo}\, t) = \sqrt{2}/2$ and
  $\sin(\mathrm{Wo}\, t) = -\sqrt{2}/2$, so $\Sigma(t) = 10^4 \sqrt{2}$ and the combined
  $O(\delta^2)$ factor is $\lambda^2 + \Sigma(t) / (\alpha^4 + \mathrm{Wo}^2) = \lambda^2 +
  \sqrt{2}/2$. Solving `table2Composite (7 / 4) y 7 = 0` yields the critical height
  $$y_{\mathrm{crit}} \approx 1.2915 < 1.3 = H(0.25),$$
  so `table2Composite (7 / 4) y 7 < 0` already occurs strictly inside $(0, 1.3)$.
- **Formal witness** (`Papers/arxiv_2510_08729/DarcyAsymptotics.lean`):
  - `Papers.arxiv_2510_08729.table2_k7_lam175_reversal_witness`: proves that $y = 1.295$ lies
    strictly in $(0, \mathrm{wavyWall}\ (3 / 10)\ (1 / 4))$ and satisfies
    `table2Composite (7 / 4) (1295 / 1000) 7 < 0`.

### Notational Clarification: Period Symbol $T_p$ Across Sections 4 and 5

- In Section 4 Table 1 (`manuscript.tex:372`), the time-averaged shear stress integrates over $[0, T_p]$,
  which yields exact cancellation of the $e^{i\Omega_p t}$ harmonic mode only when $T_p = 2\pi / \Omega_p$
  (full period; `Papers.arxiv_2510_08729.tauAvg_full_period`).
- In Section 4.2 and Section 5 Table 2 (`manuscript.tex:445, 450, 686`), $2 T_p = 2\pi / \mathrm{Wo}$
  denotes the full pulsation cycle ($t = 0, T_p/4, \dots, 8 T_p/4$), so $T_p = \pi / \mathrm{Wo}$ is the
  half-period; integrating over $[0, \pi / \Omega_p]$ yields a nonzero residual
  $-\frac{2\chi}{\pi}\Im(\partial_y u^p + \delta^2 \partial_x v^p)$
  (`Papers.arxiv_2510_08729.tauAvg_half_period`). Both conventions are formalized explicitly in
  `Papers/arxiv_2510_08729/ShearAndBoundaryLayer.lean`.
