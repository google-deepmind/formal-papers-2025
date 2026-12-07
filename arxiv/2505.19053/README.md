# Structured Reinforcement Learning for Combinatorial Decision-Making

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical foundations and primal–dual analysis in Heiko Hoppe,
Léo Baty, Louis Bouvier, Axel Parmentier, and Maximilian Schiffer, *Structured Reinforcement
Learning for Combinatorial Decision-Making* (`arXiv:2505.19053v2`).

## Formalization Notes

The notes below record two statement discrepancies observed in the compiled manuscript
`neurips_2025.tex` (`arXiv:2505.19053v2`, *Structured
Reinforcement Learning for Combinatorial Decision-Making* by Heiko Hoppe, Léo Baty, Louis
Bouvier, Axel Parmentier, and Maximilian Schiffer), together with the formal theorems and
compiling counterexamples establishing the sharp statements under standard Lean axioms.

### 1. Convexity of the Unregularized Fenchel–Young Loss (Section 2.1, Line 409)

- **Source statement (`neurips_2025.tex`, Eq. `(1)` at line 407 and prose at line 409)**: After
  defining $\mathcal{L}_\Omega(\theta; \widehat{a}) = \max_{a \in \mathcal{A}(s)} \theta^\top a -
  \theta^\top \widehat{a}$, line 409 writes:
  *"Due to the piecewise constant CO-layer $f$, the loss in this form is neither smooth or convex
  in $\theta$."*
- **Mathematical note**: Because $\mathcal{A}(s)$ is finite and nonempty, $\theta \mapsto
  \max_{a \in \mathcal{A}(s)} \langle \theta, a \rangle - \langle \theta, \widehat{a} \rangle$
  is the pointwise maximum of a finite nonempty family of affine functions, and is therefore
  **globally convex** (indeed convex, continuous, and piecewise linear) on the entire score space.
  What fails is **differentiability** (smoothness) at normal-cone boundaries and **strict
  convexity** (the loss is constant on rays and vanishes throughout the normal cone of
  $\widehat{a}$). Note that the vector-valued CO-layer $f(\theta, s)$ itself is piecewise constant,
  whereas the scalar loss $\mathcal{L}_\Omega(\theta; \widehat{a})$ in Equation `(1)` is convex.
- **Formal verification**:
  - `Papers.arxiv_2505_19053.convexOn_unregularizedFYLoss` (`ActorAndGeometry.lean`) proves
    `ConvexOn ℝ Set.univ (fun θ ↦ unregularizedFYLoss 𝒜 h𝒜 θ aHat)` for every nonempty finite
    action set `𝒜` and target `aHat`.
  - `Papers.arxiv_2505_19053.unregularizedFYLoss_fin2_convex_not_smooth_not_strictConvex`
    (`ActorAndGeometry.lean`) exhibits the explicit two-action set $\mathcal{A} = \{e_0, e_1\}
    \subset \mathbb{R}^2$ and midpoint $\widehat{a} = \frac{1}{2}(e_0 + e_1) \in \mathcal{C}$
    and simultaneously proves global convexity, non-differentiability at $\theta = 0$, and failure
    of strict convexity.

### 2. Boundary Subdifferential Emptiness in the Dual Step of Proposition 2 (Eq. `(8e)`, Line 490, Appendix B.3)

- **Source statement (`neurips_2025.tex`, Eq. `(8e)`, line 490
  and Appendix B.3 at lines 670–673)**: Proposition 2 states the static sampling-based
  primal–dual updates `(8a)`–`(8e)` (lines 483–492), where step
  `(8e)` requires $\theta^{(t+1)} \in
  \partial \Omega_{\varepsilon, \mathcal{C}}(\mu^{(t+1)})$ and Appendix B.3 rewrites this
  inclusion via Fenchel duality as $\theta^{(t+1)} \in \arg\min_\theta
  \mathcal{L}_{\Omega_{\varepsilon, \mathcal{C}}}(\theta; \mu^{(t+1)})$, without requiring
  $\mu^{(t+1)}$ to lie in the relative interior of the moment polytope $\mathcal{C}$ (for
  example, when only a strict subset of extreme actions is sampled).
- **Mathematical note**: While the equivalence $\theta^{(t+1)} \in
  \partial \Omega_{\varepsilon, \mathcal{C}}(\mu^{(t+1)}) \iff \theta^{(t+1)} \in \arg\min_\theta
  \mathcal{L}_{\Omega_{\varepsilon, \mathcal{C}}}(\theta; \mu^{(t+1)})$ holds unconditionally on
  $\mathcal{C}$ (`relation_primal_dual_static` in `PrimalDualStatic.lean`), for every $\varepsilon
  \ne 0$ the full-support Gaussian perturbation $Z \sim \mathcal{N}(0, I)$ assigns strictly
  positive probability to every action $b \in \mathcal{A}$ having a nonempty open strict normal
  cone (`strictNormalCone 𝒜 b`). Consequently, $\nabla_\theta
  \mathcal{L}_{\Omega_{\varepsilon, \mathcal{C}}}(\theta; \mu) = A \nabla
  \Omega_{\varepsilon, \Delta}^*(A^\top \theta) - \mu$ cannot vanish whenever $\mu$ lies on a
  proper exposed face $\{x \in \mathcal{C} \mid \langle v, x \rangle = M\}$ separated from at
  least one such action ($\langle v, b \rangle < M$). In all such boundary cases, $\partial
  \Omega_{\varepsilon, \mathcal{C}}(\mu^{(t+1)}) = \emptyset$, no finite dual iterate
  $\theta^{(t+1)}$ exists, and the Fenchel–Young loss has no finite global minimizer (its
  infimum is approached only asymptotically as $\|\theta\| \to \infty$ inside the normal cone).
  Conversely, existence of a finite dual iterate holds whenever every action in $\mathcal{A}$ is
  sampled at least once (`exists_isStaticPrimalDualStep_of_surjective`).
- **Formal verification and compiling counterexamples**:
  - `Papers.arxiv_2505_19053.subdifferential_sparsePerturbMomentReg_eq_empty_of_exposed`
    (`PrimalDualStatic.lean`): general proof that $\partial \Omega_{\varepsilon, \mathcal{C}}(\mu)
    = \emptyset$ on any proper exposed face separated from an action with nonempty strict normal
    cone when $\varepsilon \ne 0$.
  - `Papers.arxiv_2505_19053.not_exists_isStaticPrimalDualStep_fin2_single_sample`
    (`PrimalDualStatic.lean`): explicit counterexample on $\mathcal{A} = \{e_0, e_1\} \subset
    \mathbb{R}^2$ with $m = 1$ sample showing no static primal–dual iterate exists for any
    $\varepsilon \ne 0$, critic `Q`, and temperature `τ`.
  - `Papers.arxiv_2505_19053.assortment32_not_exists_staticPrimalDualStep_exposed_edge`
    (`AssortmentAndSIL.lean`): explicit $(n = 3, K = 2)$ assortment polytope counterexample in
    $\mathbb{R}^3$ with $m = 2$ distinct samples ($\{0, 1\}$ and $\{0, 2\}$), where
    $\mu^{(t+1)}$ lies strictly in the relative interior of the 1-dimensional exposed edge
    $\{x \in \mathcal{C}_{3, 2} \mid x_0 = 1\}$ yet no static primal–dual iterate exists for any
    $\varepsilon \ne 0$.
  - `Papers.arxiv_2505_19053.not_exists_isMinOn_silActorLoss_of_exposed` (`AssortmentAndSIL.lean`):
    corresponding non-existence of finite global minimizers of the SIL Fenchel–Young loss on
    exposed faces when $\varepsilon \ne 0$.

## Source & Attribution

- **Title**: *Structured Reinforcement Learning for Combinatorial Decision-Making*
- **Author(s)**: Heiko Hoppe, Léo Baty, Louis Bouvier, Axel Parmentier, Maximilian Schiffer
- **Copyright**: Copyright © 2025 Heiko Hoppe, Léo Baty, Louis Bouvier, Axel Parmentier, Maximilian
  Schiffer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.19053 (`arXiv:2505.19053v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, algorithmic characterizations, and counterexamples in
`Papers/arxiv-2505.19053/` are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero external megatheorems.

- **Mathematical scope formalized**:
  - Combinatorial Markov Decision Processes (Problem 1; Section 2.2, Eq. `(5)`), the
    exogenous vs. endogenous noise dichotomy, Bellman optimal $Q$-operator contraction and
    uniqueness, and finite-horizon optimality of stage-wise greedy policies.
  - Combinatorial optimization (CO) layers, normal-fan partitions of the moment polytope
    $\mathcal{C}(s) = \mathrm{conv}(\mathcal{A}(s))$, Lebesgue and Gaussian a.e. vanishing of the
    Fréchet derivative of $f(\theta, s)$, convexity and non-smoothness / non-strict-convexity of
    the unregularized Fenchel–Young loss, and high-/zero-temperature asymptotics of softmax target
    actions.
  - Simplex-to-polytope convex duality (`momentPolytopeReg`), Fenchel–Young optimality and dual
    minimization equivalences, regularized actor policy gradients, deterministic primal–dual
    updates, negentropy conjugate/softmax duality, and extended-real boundary extensions on
    $\Delta^{\mathcal{A}}$.
  - Gaussian sparse-perturbation smoothing (`sparsePerturbPotential`, `sparsePerturbSimplexReg`,
    `sparsePerturbMomentReg`), $\Gamma_0$ and effective-domain identifications, interior
    subdifferential nonemptiness, almost-sure argmax uniqueness, Berthet–Bouvier pathwise gradient,
    i.i.d. Gaussian sampling-law equivalence, and $-\infty$ score extension invariance.
  - Static sampling-based primal–dual equivalence (Proposition 2, Equations `(8a)`–`(8e)` and
    Appendix B.3), existence of dual iterates under full action coverage, exposed-face subdifferential
    emptiness sharpness, Algorithm 1 transition-step calculus, Structured Imitation Learning (SIL)
    loss characterization, and a concrete multinomial-logit $(n = 3, K = 2)$ Dynamic Assortment
    C-MDP instantiation.
- **Empirical benchmark sections**: Experimental benchmarks, neural-network architectures, runtime
  comparisons, plots, and benchmark reward tables across the six test environments (WSPP, SMSP,
  SVSP, DVSP, DAP, GSPP) in Section 3, Appendix C, and Appendix D are empirical evaluations rather
  than mathematical theorems; the combinatorial action polytope and multinomial-logit choice
  dynamics of the Dynamic Assortment Problem are formally instantiated in
  `Papers/arxiv-2505.19053/AssortmentAndSIL.lean`.

Two statement discrepancies identified in `arXiv:2505.19053v2` (the convexity of the unregularized
Fenchel–Young loss in Section 2.1 and the boundary subdifferential emptiness in Proposition 2 /
Appendix B.3 under $\varepsilon \ne 0$) are documented with compiling Lean counterexamples and sharp
characterizations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2505_19053`](Papers/arxiv_2505_19053/) | Public umbrella re-exporting all six submodules |
| [`Defs.lean`](Papers/arxiv_2505_19053/Defs.lean) | `CombinatorialMDP`, noise predicates, `coLayer`, `momentPolytope`, simplex/moment regularizers, boundary extensions |
| [`ActorAndGeometry.lean`](Papers/arxiv_2505_19053/ActorAndGeometry.lean) | Bellman contraction and finite-horizon optimality, normal fan, a.e. zero Fréchet derivative, unregularized loss, softmax target limits |
| [`SimplexDuality.lean`](Papers/arxiv_2505_19053/SimplexDuality.lean) | Action/score-lift adjointness, Fenchel–Young optimality, pushforward duality, deterministic primal–dual step, negentropy boundary extensions |
| [`SparsePerturbation.lean`](Papers/arxiv_2505_19053/SparsePerturbation.lean) | Sparse perturbation $\Gamma_0$ duality, interior subdifferential existence, Berthet–Bouvier gradient, i.i.d. Gaussian sampling law, $-\infty$ invariance |
| [`PrimalDualStatic.lean`](Papers/arxiv_2505_19053/PrimalDualStatic.lean) | Static primal–dual actor equivalence (Proposition 2), smooth actor loss calculus, surjective coverage existence, exposed-face sharpness |
| [`AssortmentAndSIL.lean`](Papers/arxiv_2505_19053/AssortmentAndSIL.lean) | Algorithm 1 step properties, SIL boundary-minimizer contrast, concrete $(n = 3, K = 2)$ MNL assortment C-MDP instantiation |
