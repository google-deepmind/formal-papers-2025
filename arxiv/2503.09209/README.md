# Periodic Orbits in Time-Dependent Planar Stark-Zeeman Systems (`arXiv:2503.09209v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Urs Frauenfelder, *Periodic orbits in time-dependent planar Stark-Zeeman
systems* (`arXiv:2503.09209v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture
hypotheses.

## Formalization Notes

The notes below record three minor formula and sign discrepancies noted during the Lean 4
formalization of Urs Frauenfelder, *Periodic orbits in time-dependent planar Stark-Zeeman systems*
(`arXiv:2503.09209v1`, https://arxiv.org/abs/2503.09209, compiled from
`main.tex`). Each item below cites the compiled source location,
points to a machine-checked counterexample on genuine carriers in
`Papers/arxiv_2503_09209/Examples.lean`, and records the amended formulation used across the
formalization under standard Lean axioms.

---

### 1. Spurious Imaginary Factor in the Loop-Space $L^2$-Inner Product (`main.tex`, Section 2, line 142)

- **Source statement** (`main.tex`, Section 2 `\label{stark}`, line
  142): defines the real $L^2$-inner product on $\mathfrak{L}\mathbb{C}$ by
  $$\langle \xi, \eta \rangle = \int_0^1 \mathrm{Re}\bigl(i\,\xi(t)\,\overline{\eta(t)}\bigr)\,dt,$$
  followed in line 144 by $\|\xi\| = \sqrt{\langle \xi, \xi \rangle}$.
- **Note**: For every complex number $w$, $\mathrm{Re}(i\,w\,\bar{w}) = \mathrm{Re}(i|w|^2) =
  0$, so the displayed formula is skew-symmetric with identically vanishing self-pairing
  $\langle \xi, \xi \rangle = 0$ on all of $\mathfrak{L}\mathbb{C}$. Under $\|\xi\| =
  \sqrt{\langle \xi, \xi \rangle}$, every loop would have norm zero and the blown-up loop space
  $\mathfrak{L^*Z}_0 = \{z \in \mathfrak{LZ}_0 : \|z\| \neq 0\}$ (line 204) would be empty. Later
  in Section 4 (line 271), the paper uses the standard Euclidean real part
  $\mathrm{Re}(\bar{z}(\sigma)\zeta(\sigma))$ without the factor $i$.
- **Machine-checked counterexample**: `Papers.arxiv_2503_09209.literal_l2Inner_self_eq_zero` in
  `Papers/arxiv_2503_09209/Examples.lean` proves that `literalSkewInner ξ ξ = 0` for every smooth
  loop `ξ : FreeLoop (univ : Set ℂ)` and `{z | √(literalSkewInner z z) ≠ 0} = ∅`, whereas on the
  constant unit loop `constOneLoop` (`t ↦ 1`) the Euclidean $L^2$-pairing satisfies
  `loopInner constOneLoop constOneLoop = 1`.
- **Formalized statement**: `Papers.arxiv_2503_09209.l2Inner` and
  `Papers.arxiv_2503_09209.loopInner` in `Papers/arxiv_2503_09209/LoopSpaces.lean` use the
  Euclidean inner product $\int_0^1 \mathrm{Re}\bigl(\xi(t)\,\overline{\eta(t)}\bigr)\,dt$.

---

### 2. Sign of the Magnetic `1`-Form Term in the Action Functionals $\mathfrak{F}$ and $\mathcal{F}$ (`main.tex`, Sections 2–4, lines 146, 150, 201, 208, 226, 241)

- **Source statement** (`main.tex`, Section 2, lines 146–153; Section
  3, lines 201 and 208; Section 4, lines 226 and 241): writes
  $$\mathfrak{F}(q) = \frac{1}{2}\|\dot{q}\|^2 - \int_{S^1} q^* A - \int_0^1 V_t(q(t))\,dt$$
  and differentiates the magnetic integral in line 150 as
  $d\bigl(\int_{S^1} q^* A\bigr)\xi = +\int_0^1 dA(q(t))(\dot{q}(t), \xi(t))\,dt =
  +\langle B i \dot{q}, \xi \rangle$ (and analogously writes $\mathcal{F} = \mathcal{K} -
  \mathcal{A} + \mathcal{C} - \mathcal{E}$ in line 226 together with
  $d\mathcal{A}(z)\zeta = +4\langle |z|^2 B(z^2) i z', \zeta \rangle$ in eq. `(11)` `\label{da}`,
  line 241).
- **Note**: With $\sigma = dA = B\,dq_1 \wedge dq_2$ (`main.tex`, lines 89–97) and
  $\lambda_A = \lambda + \pi^* A$ (`main.tex`, line 106), integration by parts on $S^1$ yields
  $$\left.\frac{d}{ds}\right|_{s=0} \int_0^1 A_{q(t) + s\xi(t)}\bigl(\dot{q}(t) +
    s\dot{\xi}(t)\bigr)\,dt
    = \int_0^1 dA_{q(t)}\bigl(\xi(t), \dot{q}(t)\bigr)\,dt
    = -\int_0^1 dA_{q(t)}\bigl(\dot{q}(t), \xi(t)\bigr)\,dt
    = -\langle B(q) i \dot{q}, \xi \rangle,$$
  and similarly $d\mathcal{A}(z)\zeta = -4\langle |z|^2 B(z^2) i z', \zeta \rangle$. Consequently,
  if $-\int_{S^1} q^* A$ and $-\mathcal{A}(z)$ are used in $\mathfrak{F}$ and $\mathcal{F}$, their
  critical points satisfy $\ddot{q} = +B(q) i \dot{q} - \nabla V_t(q)$ rather than the paper's
  second-order Stark-Zeeman ODE `(3)` `\label{ode2}` ($\ddot{q} = -B(q) i \dot{q} - |q|^{-3} q -
  \nabla E_t(q)$) and delay equation `(15)` `\label{delay}`. Notice that the Legendre transform of
  $\int_{S^1} x^* \lambda_A - \int_0^1 H_t(x(t))\,dt$ with $\lambda_A = p\,dq + \pi^* A$ indeed
  places $+\int_{S^1} q^* A$ in $\mathfrak{F}(q)$.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_09209.not_hasDerivAt_zero_literalMinusStarkZeemanAction_unitCircle` and
  `Papers.arxiv_2503_09209.not_isTwistedCriticalPoint_literalMinusMagneticBlownUpAction` in
  `Papers/arxiv_2503_09209/Examples.lean` construct an explicit system on $\mathfrak{Q}_0 =
  \mathbb{C}$ with constant magnetic field $B \equiv 1$, smooth potential
  $A = \frac{1}{2}(-q_2\,dq_1 + q_1\,dq_2)$ satisfying $dA = B\,dq_1 \wedge dq_2$, smooth
  time-periodic electric potential $E_t(q) = -(1 - 2\pi - 4\pi^2)\,\mathrm{Re}(q e^{-2\pi i t})$,
  and periodic solution $q_0(t) = e^{2\pi i t}$ of `(3)` `\label{ode2}`, and prove that the literal
  $-\int_{S^1} q^* A$ and $-\mathcal{A}(z)$ functionals have radial first variation $-4\pi \neq 0$
  and fail to have $q_0$ (respectively its twisted square-root lift) as a critical point.
- **Formalized statement**: `Papers.arxiv_2503_09209.starkZeemanAction` (`StarkZeeman.lean`) uses
  $+\int_{S^1} q^* A$, `Papers.arxiv_2503_09209.blownUpAction` (`LoopBlowUp.lean`) uses
  $\mathcal{F} = \mathcal{K} + \mathcal{A} + \mathcal{C} - \mathcal{E}$, and
  `Papers.arxiv_2503_09209.hasDerivAt_magneticPart` (`CriticalPoints.lean`) proves
  $d\mathcal{A}(z)\zeta = -4\langle |z|^2 B(z^2) i z', \zeta \rangle$, matching both `(3)`
  `\label{ode2}` and `(15)` `\label{delay}` verbatim.

---

### 3. Sign of the Coulomb Term $\pm \|z\|^{-2}$ in the Pullback Formula (`main.tex`, Section 3, lines 201 and 208)

- **Source statement** (`main.tex`, Section 3 `\label{blow}`, eq.
  `(9)` `\label{pullback}` line 201 and line 208): writes
  $$\Sigma^*\mathfrak{F}(z) = 2\|z\|^2\|z'\|^2 - \int_{S^1} z^*\varsigma^* A
    - \frac{1}{\|z\|^2} - \frac{1}{\|z\|^2}\int_0^1 E_{t_z(\tau)}\bigl(z^2(\tau)\bigr)
    |z(\tau)|^2\,d\tau.$$
- **Note**: Because $V_t(q) = E_t(q) - \frac{1}{|q|}$ (line 82) enters $\mathfrak{F}(q)$ as
  $-\int_0^1 V_t(q(t))\,dt = +\int_0^1 \frac{1}{|q(t)|}\,dt - \int_0^1 E_t(q(t))\,dt$ and eq. `(7)`
  `\label{pot}` (line 192) gives $\int_0^1 \frac{1}{|q_z(t)|}\,dt = +\frac{1}{\|z\|^2}$, the
  pulled-back Coulomb contribution has sign $+\frac{1}{\|z\|^2}$, as subsequently written in
  Section 4 (`\mathcal{C}(z) = \frac{1}{\|z\|^2}` and $\mathcal{F} = \mathcal{K} - \mathcal{A} +
  \mathcal{C} - \mathcal{E}$, lines 222 and 226) and used in deriving the $-\frac{1}{2\|z\|^6}z$
  term of `(15)` `\label{delay}`.
- **Machine-checked counterexample**:
  `Papers.arxiv_2503_09209.literalMinusCoulombBlownUpAction_ne_pullback` in
  `Papers/arxiv_2503_09209/Examples.lean` evaluates both expressions on $\mathfrak{Q}_0 =
  \mathbb{C}$ with $A = 0$, $E = 0$, and the constant unit loop $z(\tau) \equiv 1 \in
  \mathfrak{LZ}$, where $\mathfrak{F}(\Sigma(z)) = +1$ while the formula with $-\frac{1}{\|z\|^2}$
  evaluates to $-1 \neq \mathfrak{F}(\Sigma(z))$.
- **Formalized statement**: `Papers.arxiv_2503_09209.blownUpAction` (`LoopBlowUp.lean`) uses
  $+\mathcal{C}(z) = +\|z\|^{-2}$, proved equal to $\mathfrak{F}(\Sigma(z))$ in
  `starkZeemanAction_loopBlowUp` and `starkZeemanAction_twistedLoopBlowUp`.

## Source & Attribution

- **Title**: *Periodic orbits in time-dependent planar Stark-Zeeman systems*
- **Author(s)**: Urs Frauenfelder
- **Copyright**: Copyright © 2025 Urs Frauenfelder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09209 (`arXiv:2503.09209v1`); arXiv math.SG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Notes

All declarations are isolated inside `namespace Papers.arxiv_2503_09209` and exported by
`Papers/arxiv_2503_09209.lean`. Every mathematical section, calculation, and theorem of
`arXiv:2503.09209v1` (Sections 2–7, culminating in Theorem 7.1 `\label{main}`) is formalized under
standard Lean axioms:

1. **Section 2 — Time-dependent Stark-Zeeman systems (`StarkZeemanGeometry.lean`,
   `StarkZeeman.lean`, `LoopSpaces.lean`)**:
   - Models $S^1 = \mathbb{R}/\mathbb{Z}$ via `UnitAddCircle` with its smooth manifold structure,
     defines smooth free loops $\mathfrak{LQ}$ (`FreeLoop`) and `1`-antiperiodic twisted loops
     $\mathfrak{L}_-\mathfrak{Z}$ (`TwistedLoop`), and proves global exactness $\sigma = dA$ for
     every smooth magnetic two-form $\sigma = B\,dq_1 \wedge dq_2$ on an arbitrary open subset
     $\mathfrak{Q}_0 \subseteq \mathbb{C}$ (`exists_magneticPotential_of_isOpen`).
   - Constructs the twisted Liouville `1`-form $\lambda_A$ and twisted symplectic `2`-form
     $\omega_\sigma = d\lambda_A$, characterizes the twisted Hamiltonian vector field
     $X_{H_t}^\sigma$ via $dH_t = \omega_\sigma(\cdot, X_{H_t}^\sigma)$, proves the three-way
     equivalence between Hamiltonian periodic orbits, the first-order Stark-Zeeman system, and the
     second-order Lorentz-Coulomb ODE, and establishes the first-variation formula and critical-point
     characterization for the Lagrangian action functional $\mathfrak{F}$.

2. **Section 3 — Blowing up the loop space (`TimeReparam.lean`, `ParametricReparam.lean`,
   `LoopBlowUp.lean`)**:
   - Develops the complex squaring map $\varsigma(z) = z^2$, the nonlocal Sundman circle
     reparametrization $t_z : S^1 \to S^1$ and its inverse $\tau_z = t_z^{-1}$ (as a smooth circle
     diffeomorphism in the regular regime and a circle homeomorphism in the isolated-collision
     regime), the loop blow-up map $\Sigma(z)(t) = z(\tau_z(t))^2$, the kinetic, Coulomb, electric,
     and `1`-form pullback identities, and the extension of $\Sigma^*\mathfrak{F}$ to the blown-up
     loop spaces $\mathfrak{L^*Z}_0$ (`BlownUpFreeLoop`) and $\mathfrak{L^*_-Z}_0$
     (`BlownUpTwistedLoop`).

3. **Section 4 — Critical points (`CriticalPoints.lean`)**:
   - Computes $\varsigma^*(dq_1 \wedge dq_2) = 4|z|^2\,dz_1 \wedge dz_2$ and
     $\varsigma^*\sigma(z) = 4|z|^2 B(z^2)\,dz_1 \wedge dz_2$, proves the directional-derivative
     formulas for $\mathcal{K}$, $\mathcal{A}$, $\mathcal{C}$, $t_z$, $\mathcal{E}$, and
     $\mathcal{F}$, establishes the conserved first integral, and proves that critical points of
     $\mathcal{F}$ on $\mathfrak{L^*Z}_0$ and $\mathfrak{L^*_-Z}_0$ coincide with solutions of the
     regularized second-order delay equation (`SatisfiesDelayEq`).

4. **Section 5 — Regular solutions (`RegularSolutions.lean`)**:
   - Checks directly by chain rule and reparametrization identities that noncollisional solutions
     of the regularized delay equation transform to solutions of the unregularized second-order
     delay equation (`SatisfiesUnregularizedDelayEq`), proves conservation of
     $|q(t)|^3\,\mathrm{Re}\,\beta(t)$, identifies $\mu = -1$ by integration over a period, and
     establishes full equivalence with periodic solutions of the Stark-Zeeman ODE.

5. **Section 6 — Collisions (`CollisionTimes.lean`, `Collisions.lean`,
   `ConverseRegularization.lean`)**:
   - Rewrites the regularized delay equation as a second-order linear homogeneous ODE, proves
     $z'(\tau_0) \neq 0$ at every collision time $\tau_0 \in \mathfrak{C}_z$ and finiteness of
     $\mathfrak{C}_z$, proves $\mathfrak{C}_z = \mathrm{crit}(t_z)$ and the inflection-point
     property $t_z'(\tau_0) = t_z''(\tau_0) = 0 < t_z'''(\tau_0)$, decomposes $S^1 \setminus C$
     into adjacent open collision intervals, proves conservation of the regularized energy
     $H(\tau) \equiv 1$ and $\mu_j = -1$ on every collision-free arc, and proves both the forward
     and converse Sundman–Levi-Civita regularization theorems across collisions.
   - **Formalization note on collisional periodic solutions**: Because the unregularized ODE breaks
     down at $q = 0$, naive piecewise solutions on $S^1 \setminus q^{-1}(0)$ would allow non-elastic
     angle changes or energy jumps across collisions. `IsCollisionalPeriodicOrbit` makes explicit
     the classical intrinsic Sundman–Levi-Civita collision-regularizability condition (integrability
     of $|q|^{-1}$ over a period and existence of a smooth square-root lift of the
     Sundman-reparametrized trajectory through $z \mapsto z^2$, without referencing $\mathcal{F}$ or
     the delay equation), which reduces unconditionally to `IsStarkZeemanPeriodicOrbit` when
     $q$ has no collisions (`isCollisionalPeriodicOrbit_iff_isStarkZeemanPeriodicOrbit`) and yields
     the exact bijection of Theorem 7.1.

6. **Section 7 — Correspondence of solutions (`LoopDiffeomorphisms.lean`, `Correspondence.lean`,
   `Examples.lean`)**:
   - Equips the untwisted and twisted loop spaces and their integer and half-integer winding-number
     sectors with canonical infinite-dimensional diffeologies (`DiffeologicalSpace`) and proves the
     sector diffeomorphisms $\Sigma_n: \mathfrak{L}_n\mathfrak{Z}/I \simeq_{C^\infty}
     \mathfrak{L}_{2n}\mathfrak{Q}$ (`loopBlowUpSectorDiffeomorph`,
     `twistedLoopBlowUpSectorDiffeomorph` via `Diffeology.DDiffeomorph`).
   - Proves the regular critical-point correspondence matching winding number $m$ with $m/2$
     (`evenSectorCriticalPointEquiv`, `oddSectorCriticalPointEquiv`, `regularCriticalPointEquiv`),
     defines the $\mathbb{Z}/2\mathbb{Z}$ winding number modulo $2$ (`collisionalWindingModTwo`,
     shown to agree with `loopWindingNumber` mod $2$ on collision-free orbits), and proves Theorem
     7.1 (`mainCollisionalCorrespondenceEquiv`, `main_correspondence_theorem`, and the
     potential-free corollary `exists_magneticPotential_main_correspondence` starting solely from a
     smooth magnetic field $B$). Note that in Section 7 (`main.tex`, lines 567–576), the source
      denotes the extended blown-up action functional (defined by eq. `(9)` `\label{pullback}`) by
      $\mathcal{E}$; in Lean, `blownUpAction` is used uniformly for the total blown-up action
      functional and `electricPart` for its electric component.
   - Three minor formula/sign discrepancies in Sections 2–4 of the preprint (a spurious $i$ factor
     in the $L^2$-inner-product display, the sign of $\int_{S^1} q^* A$ and $\mathcal{A}(z)$, and
     the sign of $\|z\|^{-2}$ in the Section 3 pullback display) are documented with machine-checked
     counterexamples in `## Formalization Notes` and `Examples.lean`, alongside explicit
     intended-domain witnesses for untwisted and twisted collisional periodic orbits and magnetized
     non-autonomous orbits ($B \neq 0$, $\partial_t E \neq 0$).

## Module Map

| Module | File | Description |
|:--- |:--- |:--- |
| `Papers.arxiv_2503_09209` | `Papers/arxiv_2503_09209.lean` | Top-level umbrella re-exporting all paper modules |
| `Papers.arxiv_2503_09209.LoopSpaces` | `Papers/arxiv_2503_09209/LoopSpaces.lean` | Smooth free and twisted loop spaces on $S^1$, $L^2$ calculus, and variational lemmas |
| `Papers.arxiv_2503_09209.StarkZeemanGeometry` | `Papers/arxiv_2503_09209/StarkZeemanGeometry.lean` | Potentials, planar forms, global magnetic exactness $\sigma = dA$, and twisted symplectic form $\omega_\sigma$ |
| `Papers.arxiv_2503_09209.StarkZeeman` | `Papers/arxiv_2503_09209/StarkZeeman.lean` | Section 2 Hamiltonian/first-order/second-order equivalence and action functional $\mathfrak{F}$ |
| `Papers.arxiv_2503_09209.TimeReparam` | `Papers/arxiv_2503_09209/TimeReparam.lean` | Sundman circle reparametrization, blown-up curve calculus, winding numbers, and square-root lifts |
| `Papers.arxiv_2503_09209.ParametricReparam` | `Papers/arxiv_2503_09209/ParametricReparam.lean` | Parametric smooth inverse theorems for Sundman and inverse-norm circle reparametrizations |
| `Papers.arxiv_2503_09209.LoopBlowUp` | `Papers/arxiv_2503_09209/LoopBlowUp.lean` | Section 3 loop blow-up $\Sigma$, blown-up loop spaces, $\mathcal{F}$, pullback identity, and delay interfaces |
| `Papers.arxiv_2503_09209.CriticalPoints` | `Papers/arxiv_2503_09209/CriticalPoints.lean` | Section 4 action variations, conserved first integral, and critical-point equivalence with the delay equation |
| `Papers.arxiv_2503_09209.RegularSolutions` | `Papers/arxiv_2503_09209/RegularSolutions.lean` | Section 5 unregularized delay equation, $\beta$-conservation, $\mu = -1$, and regular ODE equivalence |
| `Papers.arxiv_2503_09209.CollisionTimes` | `Papers/arxiv_2503_09209/CollisionTimes.lean` | Section 6 linear homogeneous ODE, nonvanishing collision velocity, finiteness of $\mathfrak{C}_z$, and inflection points |
| `Papers.arxiv_2503_09209.Collisions` | `Papers/arxiv_2503_09209/Collisions.lean` | Section 6 interval decomposition, $\mu_j = -2\|z\|^4|z'(\tau_j^\pm)|^2 = -1$, `IsCollisionalPeriodicOrbit`, and forward blow-up |
| `Papers.arxiv_2503_09209.ConverseRegularization` | `Papers/arxiv_2503_09209/ConverseRegularization.lean` | Converse Sundman–Levi-Civita reconstruction, ODE-to-delay across collisions, sign uniqueness, and parity disjointness |
| `Papers.arxiv_2503_09209.LoopDiffeomorphisms` | `Papers/arxiv_2503_09209/LoopDiffeomorphisms.lean` | Section 7 winding sectors, doubling map $\Delta$, loop diffeologies, and diffeomorphisms $\Sigma_n$ |
| `Papers.arxiv_2503_09209.Correspondence` | `Papers/arxiv_2503_09209/Correspondence.lean` | Section 7 regular critical-point correspondence, winding mod $2$, and Theorem 7.1 (`main_correspondence_theorem`) |
| `Papers.arxiv_2503_09209.Examples` | `Papers/arxiv_2503_09209/Examples.lean` | Machine-checked counterexamples for `## Formalization Notes` and collisional / magnetized non-autonomous witnesses |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2503_09209'
lake exe axioms --module 'Papers.arxiv_2503_09209'
```
