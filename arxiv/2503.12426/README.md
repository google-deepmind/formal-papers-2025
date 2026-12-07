# Traveling antiferromagnetic domain walls in a magnetic field

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of the analytical results of:

- **Authors**: George Theodorou, Stavros Komineas
- **Title**: *Traveling antiferromagnetic domain walls in a magnetic field*
- **Source**: `arXiv:2503.12426v1` ([https://arxiv.org/abs/2503.12426](https://arxiv.org/abs/2503.12426))

All formalized theorems and proofs reside strictly inside `namespace Papers.arxiv_2503_12426`
and rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms.

## Formalization Notes

The notes below record three localized algebraic/typographical discrepancies identified during
formal verification of `main.tex` (`arXiv:2503.12426v1`,
*Traveling antiferromagnetic domain walls in a magnetic field*, George Theodorou and Stavros
Komineas).

1. **Reversed inequality in the in-plane rotation length comparison (Section II.A, `main.tex` line 230)**
   - **Printed claim**:
     $(1 - v^2)/(hv) > \ell_w \Rightarrow v^2 > (1 - h^2)/(1 + h^2)$ for $h, v > 0$.
   - **Discrepancy and counterexample**:
     For $h > 0, v > 0$ with $h^2 + v^2 < 1$, canceling the positive factor $(1 - v^2)$ from
     $\frac{1 - v^2}{hv} < \frac{1 - v^2}{\sqrt{1 - h^2 - v^2}}$ yields
     $\sqrt{1 - h^2 - v^2} < hv \iff 1 - h^2 - v^2 < h^2 v^2 \iff v^2 > \frac{1 - h^2}{1 + h^2}$,
     so the inequality direction in `main.tex` line 230 should be `<` rather than `>`. (This also
     matches the surrounding physical discussion on lines 229–231: full rotation within the wall
     occurs when the rotation length scale $(1 - v^2)/(hv)$ is smaller than $\ell_w$.)
     Taking $h = 1/2$ and $v = 1/2$ satisfies $h > 0$, $v > 0$, $h^2 + v^2 = 1/2 < 1$, and
     $(1 - v^2)/(hv) = 3 > 3\sqrt{2}/4 = \ell_w(1/2, 1/2)$, while
     $v^2 = 1/4 \le 3/5 = (1 - h^2)/(1 + h^2)$, directly falsifying the printed implication
     $(1 - v^2)/(hv) > \ell_w \Rightarrow v^2 > (1 - h^2)/(1 + h^2)$. Conversely, $h = 1/2$ and
     $v = 4/5$ satisfy $v^2 = 16/25 > 3/5 = (1 - h^2)/(1 + h^2)$ while
     $(1 - v^2)/(hv) = 9/10 < \ell_w(1/2, 4/5)$.
   - **Formalization**:
     The equivalence `inPlaneRotationLength_lt_wallWidth_iff` and explicit counterexamples
     `erratum_inPlaneRotationLength_counterexample` are proved in
     [`WallWidthAnalysis.lean`](Papers/arxiv_2503_12426/WallWidthAnalysis.lean).

2. **Sign slip in the perturbed first-integral equation (Section II.B, Eq. `eq:Theta_integrated_phi`, `main.tex` line 261)**
   - **Printed claim**:
     Substituting $\Phi = k(\xi - x_1) + \phi(\xi)$ (with $k = -\frac{hv}{1 - v^2}$) into
     $\Theta'^2 - \left(\frac{1 - h^2}{1 - v^2} - \Phi'^2\right)\sin^2\Theta = 0$ is printed as
     $$\Theta'^2 - \left[\frac{1 - v^2 - h^2}{(1 - v^2)^2} - \phi'\left(\frac{2hv}{1 - v^2} - \phi'\right)\right]\sin^2\Theta = 0.$$
   - **Discrepancy and counterexample**:
     Expanding the coefficient of $\sin^2\Theta$ gives
     $$\frac{1 - h^2}{1 - v^2} - \left(-\frac{hv}{1 - v^2} + \phi'\right)^2 = \frac{1 - v^2 - h^2}{(1 - v^2)^2} + \phi'\left(\frac{2hv}{1 - v^2} - \phi'\right),$$
     with a **plus** sign before $\phi'(\frac{2hv}{1 - v^2} - \phi')$. Taking $h = 1/2$, $v = 1/2$,
     $x_1 = 0$, $\Theta(\xi) = \pi/2 + \frac{4}{5}\xi$, and $\phi(\xi) = \frac{14}{15}\xi$ at
     $\xi = 0$ satisfies $h^2 + v^2 = 1/2 < 1$ and the input equation
     `sphericalFirstIntegral h v Theta (chiralPhiAnsatz h v x₁ phi) 0 = 0`, and makes the true
     Eq. (`eq:Theta_integrated_phi`) residual vanish, whereas the printed formula with a minus sign
     evaluates to $-112/225 \neq 0$. (The subsequent $O(\lambda)$ reduction
     $\Theta = \Theta_0 + O(\lambda)$ in Eq. (17) and Section II.B is unaffected because the $\phi'$
     correction is $O(\lambda)$.)
   - **Formalization**:
     The exact identity `sphericalFirstIntegral_chiralAnsatz` and compiling counterexample
     `erratum_theta_integrated_phi_sign_counterexample` are proved in
     [`ChiralWall.lean`](Papers/arxiv_2503_12426/ChiralWall.lean).

3. **Inverted fraction for the spiral period at $v = v_c$ (Section III, `main.tex` line 356)**
   - **Printed claim**:
     Evaluating the spiral period $2\pi(1 - v^2)/(hv)$ at the critical velocity
     $v = v_c = \sqrt{1 - h^2}$ is printed as $2\pi\sqrt{1 - h^2}/h$.
   - **Discrepancy and counterexample**:
     At $v = v_c = \sqrt{1 - h^2}$ ($0 < h < 1$), one has $1 - v_c^2 = h^2$, so
     $$\frac{2\pi(1 - v_c^2)}{h v_c} = \frac{2\pi h^2}{h\sqrt{1 - h^2}} = \frac{2\pi h}{\sqrt{1 - h^2}}.$$
     For $h = 3/5$, $v_c = 4/5$, the exact period is $3\pi/2$, whereas $2\pi\sqrt{1 - h^2}/h$
     evaluates to $8\pi/3 \neq 3\pi/2$.
   - **Formalization**:
     The exact evaluation `spiralPeriod_at_criticalVelocity` and compiling counterexample
     `erratum_spiralPeriod_at_vc_counterexample` are proved in
     [`PropagatingSpiral.lean`](Papers/arxiv_2503_12426/PropagatingSpiral.lean).

## Source & Attribution

- **Title**: *Traveling antiferromagnetic domain walls in a magnetic field*
- **Author(s)**: George Theodorou, Stavros Komineas
- **Copyright**: Copyright © 2025 George Theodorou, Stavros Komineas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.12426 (`arXiv:2503.12426v1`); arXiv cond-mat.mes-hall (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Analytical scope**: All equations, analytical derivations, ODE/PDE equivalences, variational
  identities, domain-wall solutions, width regimes, perturbation integrals, and spiral energy/period
  results from Sections II–III of `main.tex` (`arXiv:2503.12426v1`)
  are formally proved under standard Lean axioms.
- **Numerical figures**: Figures 1–5 (`h05v06.png`, `h05v08.png`, `lw_v.png`, `h05v06dm05.png`,
  `h05v08dm05.png`, `lw_v_dm.png`, `h06v079dm02.png`) and the accompanying numerical simulation
  descriptions (such as numerically observed damping convergence to $x_0 = x_1$, hyperbolic-tangent
  fits for $\lambda \neq 0$ in Fig. 4, and the numerical three-component spiral at
  $(h, v, \lambda) = (0.6, 0.79, 0.2)$ in Fig. 5) are numerical experiments in the source paper
  rather than formalizable analytical theorems; the analytical claims corresponding to Figs. 1–2
  and the $O(\lambda)$ mechanism motivating Fig. 3 are formalized in `TravelingDomainWall.lean`,
  `WallWidthAnalysis.lean`, and `ChiralWall.lean`.
- **Source corrections**: Three localized algebraic/sign slips in `arXiv:2503.12426v1` are
  documented with compiling counterexamples and amended theorems in
  `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2503_12426.lean`](Papers/arxiv_2503_12426/): Root export importing all five modules.
- [`SigmaModel.lean`](Papers/arxiv_2503_12426/SigmaModel.lean): General 1D nonlinear $\sigma$-model PDE (Eq. 1), easy-axis
  reduction $\mathbf{h} = (0, 0, h)$ (Eq. 2), traveling-wave ODE equivalence (Eq. 3), spherical
  parametrization (Eq. 4), and vector-to-spherical ODE equivalence for arbitrary $\lambda \in \mathbb{R}$
  (Eqs. 5a–b, 12a–b).
- [`TravelingDomainWall.lean`](Papers/arxiv_2503_12426/TravelingDomainWall.lean): Conserved azimuthal momentum
  (Eq. 6), linear azimuthal precession $\Phi(\xi) = k(\xi - x_1)$ (Eq. 7), general-$\lambda$ first
  integral (Eq. 8) and $\lambda = 0$ reduction (Eq. 9), domain-wall width $\ell_w$, critical velocity
  $v_c = \sqrt{1 - h^2}$ (Eqs. 10–11), asymptotic boundary limits, and full verification that
  $\mathbf{n}(\Theta_\pm, \Phi)$ solves the PDE.
- [`WallWidthAnalysis.lean`](Papers/arxiv_2503_12426/WallWidthAnalysis.lean): Zero-field Lorentz-contracted limit
  $\ell(v) = \sqrt{1 - v^2}$, divergence $\ell_w(h, v) \to +\infty$ as $v \to v_c^-$, derivative
  $\partial_v \ell_w$, non-monotonic small-field regime $0 < |h| < 1/\sqrt{2}$ with global minimum
  $2|h|$ at $v = \sqrt{1 - 2h^2}$, monotonic strong-field regime $1/\sqrt{2} \le |h| < 1$, and
  in-plane rotation length comparison (including the counterexample and adjusted formulation for `main.tex`
  line 230).
- [`ChiralWall.lean`](Papers/arxiv_2503_12426/ChiralWall.lean): Integrated chiral azimuthal balance (Eqs. 13–15), first
  integral under the ansatz $\Phi = k(\xi - x_1) + \phi$ (Eq. 16, with on-shell counterexample and
  repair for the sign slip at `main.tex` line 261), global exponential tail bounds (Eq. 19),
  integrability of the $O(\lambda)$ chiral forcing integrand (Eq. 18), explicit running-integral
  solution $\phi_1'(\xi)$ with $\phi_1'(\xi) \to 0$ as $\xi \to \pm\infty$ for
  $x_1 = x_0 + m\pi/k$ ($m \in \mathbb{Z}$, including $x_1 = x_0$ and $x_1 = x_0 \pm \pi/k$), and
  necessity converse.
- [`PropagatingSpiral.lean`](Papers/arxiv_2503_12426/PropagatingSpiral.lean): Traveling variational functional $F$ (Eq. 20),
  first-variation integration by parts and Euler–Lagrange equivalence to Eq. 3 ($\lambda = 0$),
  in-plane ansatz reduction (Eq. 21), minimizing wavenumber (Eq. 22) and negative energy density
  $f = (1 - h^2 - v^2)/(2(1 - v^2)) < 0$ vs. polarized ground states $\pm\hat{\mathbf{e}}_3$ for
  $v_c < |v| < 1$, spatial period $2\pi(1 - v^2)/|hv|$, limit as $v \to 1^-$, and exact value at
  $v = v_c$ (with counterexample and repair for `main.tex` line 356).
- `## Formalization Notes`: Verified formalization notes with compiling counterexamples.
