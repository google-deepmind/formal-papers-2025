# Dynamics of the Kac Ring Model with Switching Scatterers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the analytical definitions, conservation laws, ergodic averages, and exact finite-ring asymptotic theorems in Sections 2–4 of `arXiv:2510.04104v1`.

## Source & Attribution

- **Title**: *Dynamics of the Kac Ring Model with switching scatterers*
- **Author(s)**: Leonid A. Bunimovich, Emilio N. M. Cirillo, Matteo Colangeli, Lamberto Rondoni
- **Copyright**: Copyright © 2025 Leonid A. Bunimovich, Emilio N. M. Cirillo, Matteo Colangeli, Lamberto Rondoni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.04104 (`arXiv:2510.04104v1`); arXiv cond-mat.stat-mech (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization establishes every analytical statement in Sections 2–4 of `arXiv:2510.04104v1` (`preprint.tex`, lines 1–784) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Model, Conservation Laws & General Asymptotics (Section 2)**:
  - State space $Q = \{-1, 0, 1\} \times \{-1, 0, 1\} \times \{0, \dots, r-1\}$, annulus $\Lambda_L = \mathbb{Z}/L\mathbb{Z}$, configuration space $X_L = Q^{\Lambda_L}$, clockwise (`step`) and anticlockwise (`anticlockwiseStep`) cellular automaton rules, sweeps, population counts ($N, S, N_w, N_b, S_a, S_p$), and macroscopic order parameters $\chi, \Phi, \sigma_i, \Sigma$.
  - Exact preservation of $N$ and $S$, bounds $\chi(t), \Phi(t) \in [-1, 1]$ and $\Sigma(t) \in [0, 1]$, and invariance and reversibility of full-ring frozen states with $(\overline{\chi}, \overline{\Phi}, \overline{\Sigma}) = (-1, 1, 0)$.
  - Eventual periodicity of all trajectories with sweep-multiple period $m L$ (Lemma 2.1), finiteness and non-uniqueness of periodic attractors (Remark 2.1), eventual periodicity and finite-horizon infinite-rigidity limit ($r > T$) of the classical Kac ring model (Corollary 2.1), and Cesàro time-average convergence to period averages on asymptotic periodic orbits (Corollary 2.2).
- **Single-Particle Dynamics (Section 3)**:
  - Scatterer count identities $S_a(t) = (1 - \Phi(t)) L / 2$ and $S_p(t) = (1 + \Phi(t)) L / 2$ when $S = L$, and exact trajectory reductions for homogeneous scatterers $(o_0(0), s_i(0)) \in \{(-1, 1), (-1, -1), (1, 1)\}$.
  - Exact classification for $N = 1$ with $o_0(0) = 1$, $s_i(0) = -1$, $c_i(0) = 0$ (Lemma 3.1): convergence to the frozen state $(-1, 1, 0)$ at time $2r - 1$ when $L = 1$, and convergence at time $2(r - 1)$ to an oscillating periodic orbit of period $8r - 2$ when $L = 2$.
- **Multi-Particle Uniform Dynamics (Section 4)**:
  - Spatial uniformity invariance reducing homogeneous $L$-site evolution to $L = 1$, proving convergence at time $2r - 1$ to the frozen state $(-1, 1, 0)$ for $L = 2, N = 2$ (Lemma 4.1) and for arbitrary $L \ge 1, N = L$ (Corollary 4.1).

Numerical simulation tables (`Tables 1–5`) and plots (`Figs. 3–4`) in Sections 3–4 are empirical computations and are outside the scope of the analytical theorem suite.

## Module Structure

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2510_04104.lean`](Papers/arxiv_2510_04104/) | Sections 2–4 | Root umbrella re-exporting all formalization modules |
| [`Defs.lean`](Papers/arxiv_2510_04104/Defs.lean) | Section 2 | `SignOrZero`, `SiteState`, `Config`, `step`, `anticlockwiseStep`, `sweep`, `particleCount`, `scattererCount`, `orderChi`, `orderPhi`, `orderSigma`, `periodAverage`, `IsFrozenConfig`, `IsFrozenOrbit`, `IsOscillatingOrbit`, `ClassicalKacConfig`, `classicalKacStep`, `embedClassicalKac` |
| [`GeneralDynamics.lean`](Papers/arxiv_2510_04104/GeneralDynamics.lean) | Section 2 | `particleCount_step`, `scattererCount_step`, `orderChi_mem_Icc`, `orderPhi_mem_Icc`, `orderSigma_mem_Icc`, `IsFrozenConfig.reversible`, `eventually_periodic` (Lemma 2.1), `finite_periodicPts`, `nonunique_periodic_attractors` (Remark 2.1), `classicalKac_eventually_periodic`, `classicalKac_infinite_rigidity_limit` (Corollary 2.1), `tendsto_cesaro_periodAverage`, `tendsto_cesaro_on_periodicOrbit` (Corollary 2.2) |
| [`SingleParticle.lean`](Papers/arxiv_2510_04104/SingleParticle.lean) | Section 3 | `activeCount_eq_of_scattererCount_eq`, `passiveCount_eq_of_scattererCount_eq`, `homog_negOne_posOne_frozen`, `homog_negOne_negOne_step`, `homog_posOne_posOne_sweeps`, `singleParticle_len1_frozen` (Lemma 3.1(1)), `singleParticle_len2_oscillating` (Lemma 3.1(2)) |
| [`MultiParticle.lean`](Papers/arxiv_2510_04104/MultiParticle.lean) | Section 4 | `uniformConfig`, `iterate_step_uniformConfig`, `twoParticle_len2_frozen` (Lemma 4.1), `fullRing_uniform_frozen` (Corollary 4.1) |
