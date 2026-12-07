# Relativistic One-Dimensional Billiards (`arXiv:2504.00166v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Alfonso Artigue
- **Title**: *Relativistic one-dimensional billiards*
- **Publication**: *Journal of Statistical Physics* 191, 156 (2024), DOI `10.1007/s10955-024-03364-y`
- **arXiv version formalized**: `arXiv:2504.00166v1`
- **Umbrella module**: `Papers.arxiv_2504_00166` (`Papers/arxiv-2504.00166.lean`)

## Formalization Notes

Source: Alfonso Artigue, *Relativistic one-dimensional billiards*, *Journal of Statistical Physics* 191, 156 (2024), `arXiv:2504.00166v1`.

---

### 1. Continuous-Time vs. Discrete Collision-Time Convergence in Proposition 16 (label `propSquareLaw`)

- **Source location**: `main.tex`, Section 4.2, Proposition 16 (label `propSquareLaw`, lines 729–733) and its proof (lines 735–751), in `arXiv:2504.00166v1`.
- **Source statement**:
  > If $\Delta \ge 0$ then $E_2(t) x_1(t)$ converges as $t \to \pm\infty$. If $\Delta = 0$ both limits coincide.
- **Mathematical analysis**:
  The proof in lines 735–751 uses the discrete invariant $k = x_1^0 E_2^0 / \sigma_1^0$ from Lemma 12 (label `lemSuperRecurrencia`) together with $\sigma_1^n = f^n(\sigma_1^0) \to \sigma_{\mathrm{at}}$ ($n \to +\infty$) and $\sigma_1^n \to \sigma_{\mathrm{re}}$ ($n \to -\infty$) to establish the discrete collision-step limits
  $$x_1^n E_2^n \longrightarrow k \sigma_{\mathrm{at}} \quad (n \to +\infty), \qquad x_1^n E_2^n \longrightarrow k \sigma_{\mathrm{re}} \quad (n \to -\infty).$$
  In continuous time $t \in [t_n, t_{n+1})$, however, the middle massless particle energy $E_2(t) = E_2^n$ remains constant across the entire interval (including at the central $2$-$3$ collision at $x = 0$, where $E_2 = E_3$), while the outer particle moves affinely from $x_1(t_n) = x_1^n$ to $x_1(t_{n+1}) = x_1^{n+1} = (\mu / (\sigma_1^n)^2) x_1^n$. Consequently, as $t$ traverses $[t_n, t_{n+1})$, the product $E_2(t) x_1(t)$ interpolates linearly between
  $$E_2^n x_1^n = k \sigma_1^n \xrightarrow{n \to +\infty} k \sigma_{\mathrm{at}} \qquad \text{and} \qquad E_2^n x_1^{n+1} = \frac{k \mu}{\sigma_1^n} \xrightarrow{n \to +\infty} \frac{k \mu}{\sigma_{\mathrm{at}}} = k \sigma_{\mathrm{re}}$$
  (and similarly as $n \to -\infty$).
  - When $\Delta = 0$, $\sigma_{\mathrm{at}} = \sigma_{\mathrm{re}} = \mathcal{E}$, so both endpoints converge to $k \mathcal{E}$ and continuous-time convergence $E_2(t) x_1(t) \to k \mathcal{E}$ as $t \to \pm\infty$ holds.
  - When $\Delta > 0$, $\sigma_{\mathrm{at}} \neq \sigma_{\mathrm{re}}$. Along the outer collision times $t_n \to +\infty$, $E_2(t_n) x_1(t_n) \to k \sigma_{\mathrm{at}}$, whereas along the central collision times $t_{\mathrm{mid}, n} = t_n - x_1^n \to +\infty$, $E_2(t_{\mathrm{mid}, n}) x_1(t_{\mathrm{mid}, n}) \to k \mu / \mathcal{E} \neq k \sigma_{\mathrm{at}}$ (and similarly as $t \to -\infty$). Thus the continuous-time function $t \mapsto E_2(t) x_1(t)$ does not converge to a single real limit as $t \to +\infty$ or as $t \to -\infty$, although it remains asymptotically bounded between $\min(k \sigma_{\mathrm{at}}, k \sigma_{\mathrm{re}})$ and $\max(k \sigma_{\mathrm{at}}, k \sigma_{\mathrm{re}})$.
- **Verified Lean counterexample (`Papers/arxiv-2504.00166/NonnegDiscriminant.lean`)**:
  `Papers.arxiv_2504_00166.posDiscrCounterexample` and `Papers.arxiv_2504_00166.posDiscrCounterexample_not_convergent` construct an explicit global collapse-free $4$-particle mirror billiard trajectory (`Papers.arxiv_2504_00166.IsFullRelativisticBilliardTrajectory 4`) with $\mu = 1$ ($m_1 = m_4 = 1 > 0$), $\mathcal{E} = 5/4$ ($\Delta = 9/16 > 0$, $\sigma_{\mathrm{at}} = 1/2$, $\sigma_{\mathrm{re}} = 2$), initial positions $x_1^0 = -1 = -x_4^0$, positive-energy outer massive particles $E_1^0 = E_4^0 = 17/8 > 0$, and negative-energy massless middle particles $E_2^0 = E_3^0 = -7/8 < 0$ ($k = 7/2$), satisfying every standing and local assumption of the paper while proving
  $$\neg \exists L \in \mathbb{R},\ \lim_{t \to +\infty} E_2(t) x_1(t) = L \qquad \text{and} \qquad \neg \exists L \in \mathbb{R},\ \lim_{t \to -\infty} E_2(t) x_1(t) = L.$$
- **Amended statements proved (`Papers/arxiv-2504.00166/NonnegDiscriminant.lean`)**:
  1. `Papers.arxiv_2504_00166.MirrorOrbit.propSquareLaw_discrete`: for all $\Delta \ge 0$, $x_1^n E_2^n \to k \sigma_{\mathrm{at}}$ as $n \to +\infty$ and $x_1^n E_2^n \to k \sigma_{\mathrm{re}}$ as $n \to -\infty$, with both limits equal to $k \mathcal{E}$ when $\Delta = 0$.
  2. `Papers.arxiv_2504_00166.MirrorOrbit.propSquareLaw_continuous_of_discriminant_eq_zero`: when $\Delta = 0$, $E_2(t) x_1(t) \to k \mathcal{E}$ in continuous time as $t \to +\infty$ and as $t \to -\infty$.
  3. `Papers.arxiv_2504_00166.MirrorOrbit.eventually_energy₂_mul_pos₁_mem_Icc_atTop` and `Papers.arxiv_2504_00166.MirrorOrbit.eventually_energy₂_mul_pos₁_mem_Icc_atBot`: for all $\Delta \ge 0$ and $\varepsilon > 0$, $E_2(t) x_1(t)$ eventually lies in $[\min(k \sigma_{\mathrm{at}}, k \sigma_{\mathrm{re}}) - \varepsilon, \max(k \sigma_{\mathrm{at}}, k \sigma_{\mathrm{re}}) + \varepsilon]$ as $t \to \pm\infty$.
  4. `Papers.arxiv_2504_00166.MirrorOrbit.exists_tendsto_energy₂_mul_pos₁_atTop_iff` and `Papers.arxiv_2504_00166.MirrorOrbit.exists_tendsto_energy₂_mul_pos₁_atBot_iff`: for $\Delta \ge 0$, continuous-time convergence of $E_2(t) x_1(t)$ as $t \to +\infty$ (respectively $t \to -\infty$) holds if and only if $\Delta = 0$.

## Source & Attribution

- **Title**: *Relativistic one-dimensional billiards*
- **Author(s)**: Alfonso Artigue
- **Copyright**: Copyright © 2025 Alfonso Artigue (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00166v1 (`arXiv:2504.00166v1`); DOI: https://doi.org/10.1007/s10955-024-03364-y; J Stat Phys 191, 156 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Foundations

This directory formalizes Sections 2–5 (all mathematical sections, definitions, lemmas, propositions, theorems, examples, and quantitative remarks) of `arXiv:2504.00166v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No external axiomatized megatheorems or unproven conjecture hypotheses are used, and no sections of the paper are omitted.

One statement discrepancy in Section 4.2, Proposition 16 (label `propSquareLaw`) concerning continuous-time versus discrete collision-time convergence of $E_2(t) x_1(t)$ for strictly positive discriminant $\Delta > 0$ is documented in `## Formalization Notes`, accompanied by a concrete rational counterexample trajectory (`Papers.arxiv_2504_00166.posDiscrCounterexample_not_convergent`) and sharp discrete and continuous-time characterizations.

## Section-to-Module Mapping

| Paper Section | Module | Mathematical Contents |
|:--- |:--- |:--- |
| §2 (`secFreeP`) & §3 (`secDefDyn`, `secTachCol1`, `secZECol`) | `Papers/arxiv-2504.00166/FreeParticle.lean` | Free one-dimensional relativistic particles (`Papers.arxiv_2504_00166.RelativisticParticle`) with $E \neq 0$ and signed squared mass $\mu = E^2 - P^2$; massless, tachyon, and bradyon velocity regimes; light-cone coordinates $(\sigma, \rho) = (E + P, E - P)$ and rational velocity formula; watch-spin kinematics $\mathcal{S} = m / E$; algebraic classification of binary elastic collisions (`Papers.arxiv_2504_00166.lemaSudoku`); equal-squared-mass exchange; tachyonic binary collisions and bradyon energy sign reversal (`Papers.arxiv_2504_00166.propTachColi_left`, `Papers.arxiv_2504_00166.propTachColi_right`); zero-energy tachyonic collision example (`Papers.arxiv_2504_00166.zeroEnergyExample_collision`); continuous-time $N$-particle relativistic billiard trajectories (`Papers.arxiv_2504_00166.IsRelativisticBilliardTrajectoryOn`, `Papers.arxiv_2504_00166.IsFullRelativisticBilliardTrajectory`), conservation laws, and absence of finite-time collapse (`Papers.arxiv_2504_00166.not_hasFiniteTimeCollapse_of_full`). |
| §4.1.1 (`secMirrorSystem`, `secReductionOneDim`) & §4.2–§4.3 conjugacies | `Papers/arxiv-2504.00166/MirrorMap.lean` | Symmetric $4$-particle binary collision reductions (`1`-`2`, `3`-`4`, and central `2`-`3`); one-dimensional collision map $f(\sigma) = \mu / (2 \mathcal{E} - \sigma)$ (`Papers.arxiv_2504_00166.mirrorMap`), algebraic inverse (`Papers.arxiv_2504_00166.mirrorInvMap`), and discriminant $\Delta = \mathcal{E}^2 - \mu$ (`Papers.arxiv_2504_00166.mirrorDiscriminant`); attracting, repelling, indifferent, and parabolic fixed-point multiplier classifications (`Papers.arxiv_2504_00166.mirrorAttractingPt`, `Papers.arxiv_2504_00166.mirrorRepellingPt`); polymorphic Möbius conjugacy (`Papers.arxiv_2504_00166.mirrorMobius`), parabolic reciprocal conjugacy for $\Delta = 0$, and complex unit-circle rotation conjugacy for $\Delta < 0$ (`Papers.arxiv_2504_00166.mirrorComplexMultiplier`); bilateral $\mathbb{Z}$-iterates and general existence of regular initial conditions (`Papers.arxiv_2504_00166.exists_isRegularMirrorInitial`). |
| §4.1.2 (`lemSuperRecurrencia`) & §4.2 collapse freedom | `Papers/arxiv-2504.00166/MirrorSystem.lean` | Bilateral $4$-particle mirror orbits (`Papers.arxiv_2504_00166.MirrorOrbit`); invariance of $k = x_1^n E_2^n / \sigma_1^n$ across $n \in \mathbb{Z}$ (`Papers.arxiv_2504_00166.MirrorOrbit.lemSuperRecurrencia`); rational position recovery $x_1^n = L(\sigma_1^n)$ (`Papers.arxiv_2504_00166.mirrorPosFun`); universal positive lower bound on inter-collision dwell times $\tau_n$ for all $\Delta \in \mathbb{R}$; global continuous-time $4$-particle billiard embedding (`Papers.arxiv_2504_00166.MirrorOrbit.isFullRelativisticBilliardTrajectory`) and absence of finite-time collapse (`Papers.arxiv_2504_00166.MirrorOrbit.not_hasFiniteTimeCollapse`); initial-value constructor (`Papers.arxiv_2504_00166.MirrorOrbit.ofInitial`) and global existence for every $\mu > 0$ and $\mathcal{E} \in \mathbb{R}$ (`Papers.arxiv_2504_00166.exists_mirrorOrbit`). |
| §4.2 (`propEGtoZero`, `propSquareLaw`) | `Papers/arxiv-2504.00166/NonnegDiscriminant.lean` | Bilateral convergence $\sigma_1^n \to \sigma_{\mathrm{at}}$ ($n \to +\infty$) and $\sigma_1^n \to \sigma_{\mathrm{re}}$ ($n \to -\infty$) for $\Delta \ge 0$; discrete and continuous-time outer-particle escape ($x_1 \to -\infty$, $x_4 \to +\infty$), inner-particle energy decay ($E_2, E_3 \to 0$), and asymptotic velocity limits (`Papers.arxiv_2504_00166.MirrorOrbit.propEGtoZero`); discrete collision-time limits $x_1^n E_2^n \to k \sigma_{\mathrm{at}}$ and $k \sigma_{\mathrm{re}}$ (`Papers.arxiv_2504_00166.MirrorOrbit.propSquareLaw_discrete`); continuous-time convergence of $E_2(t) x_1(t)$ when $\Delta = 0$, asymptotic interval bounds for $\Delta \ge 0$, equivalence of continuous-time convergence with $\Delta = 0$ (`Papers.arxiv_2504_00166.MirrorOrbit.exists_tendsto_energy₂_mul_pos₁_atTop_iff`), and explicit $\Delta > 0$ counterexample (`Papers.arxiv_2504_00166.posDiscrCounterexample_not_convergent`). |
| §4.3 (`secSmallSP`) | `Papers/arxiv-2504.00166/NegDiscriminant.lean` | Global spatial boundedness of all four continuous-time particle trajectories when $\Delta < 0$ (`Papers.arxiv_2504_00166.MirrorOrbit.bounded_pos_of_discriminant_neg`); topological density of periodic parameters in the negative-discriminant region (`Papers.arxiv_2504_00166.exists_periodicMirrorParam_near`, `Papers.arxiv_2504_00166.subset_closure_isPeriodicMirrorParam_prod`); minimal discrete period $b$ and continuous-time periodicity of positions and particle states with period $T = 2 k b \mu / (\mu - \mathcal{E}^2)$ when $\lambda = e^{i (a / b) 2 \pi}$ for coprime positive integers $a, b$ (`Papers.arxiv_2504_00166.MirrorOrbit.thmNegDiscriminant`). |
| §5 (`secTachCol`, `thmCondTach`, `propEscalaTach`, `secEstimation`) | `Papers/arxiv-2504.00166/TachyonicCollisions.lean` | Equivalence of $0 < \sigma_1^n (\sigma_1^n - 2 \mathcal{E})$ with continuous-time outer tachyonic binary collisions and bradyon energy sign reversal, plus non-tachyonicity of central $2$-$3$ collisions; full discriminant classification of tachyonic collisions (`Papers.arxiv_2504_00166.MirrorOrbit.thmCondTach`: infinitely many for $\Delta < 0$, two consecutive collisions for $\Delta = 0$, and two consecutive collisions iff $(\sigma_1^0 - \mathcal{E})^2 > \Delta$ for $\Delta > 0$); positivity of $\kappa = -2 E_2^0 / \sigma_1^0$ (`Papers.arxiv_2504_00166.MirrorOrbit.kappa_pos_of_tachyonic`); scaling upper bound $x_1^n / x_1^0 \le 4 \kappa \mathcal{E}^2 / \mu$ for $\Delta \ge -\mathcal{E}^2$ (`Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach`, `Papers.arxiv_2504_00166.MirrorOrbit.propEscalaTach_collisionSite`); and $\Delta = 0$ gravitational scale bound $|x_1^n| \le 8 |k| = 2 G |\mathcal{E}| = 2 G m$ (`Papers.arxiv_2504_00166.MirrorOrbit.tachyonic_gravitational_scale_bound`). |

## Verification

Build and lint from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2504_00166'
```
