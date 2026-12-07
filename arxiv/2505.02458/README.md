# The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Quantum Random Energy Model is the Limit of Quantum $p$-Spin Glasses*
- **Author(s)**: Anouar Kouraich, Chokri Manai, Simone Warzel
- **Copyright**: Copyright © 2026 Anouar Kouraich, Chokri Manai, Simone Warzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.02458 (`arXiv:2505.02458v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the mathematical definitions, lemmas, propositions, and main theorem in Kouraich, Manai, and Warzel (`arXiv:2505.02458v2`). All declarations are placed inside `namespace Papers.arxiv_2505_02458` and exported through `Papers/arxiv-2505.02458.lean`.

For centered Gaussian $p$-spin processes $U_{p,N}$ on the Ising hypercube $\mathcal{Q}_N = \{-1, 1\}^N$ whose normalized covariance functions $c_{p,N} : [-1, 1] \to [-1, 1]$ converge uniformly to $x \mapsto x^p$ as $N \to \infty$, we formalize the finite-volume quantum pressure
$$\Phi_{p,N}(\beta, \Gamma) = \frac{1}{N} \ln \left( \frac{1}{2^N} \operatorname{Re}\operatorname{Tr} \exp(-\beta (U_{p,N} - \Gamma T)) \right)$$
in a transverse magnetic field of strength $\Gamma \ge 0$ at inverse temperature $\beta \ge 0$, and prove that as $p \to \infty$, both the lower and upper thermodynamic limits of the quenched pressure converge to the quantum random energy model (QREM) pressure
$$\Phi_\infty(\beta, \Gamma) = \max\left\{ \Phi_\infty(\beta, 0), \ln \cosh(\beta \Gamma) \right\}.$$
Every external prerequisite cited in the preprint (classical $p \to \infty$ REM convergence via the truncated second-moment method, Gaussian Lipschitz self-averaging, the quantum Gibbs variational principle, and the operator norm bound on Hamming balls) is proved from scratch under standard Lean axioms.

## Module Structure

| Module | Source Correspondence | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers/arxiv-2505.02458.lean` | Whole paper | Root umbrella module re-exporting all submodules in `Papers.arxiv_2505_02458`. |
| `Papers/arxiv-2505.02458/Defs.lean` | Sections 1.1–1.2 (Eqs. 1.1–1.13) | Configuration space `SpinConfig N`, normalized overlap `overlap`, `IsPSpinProcess`, pure $p$-spin energy `purePSpinEnergy`, classical/quantum/QREM pressures, critical thresholds `betaCrit` and `gammaCrit`, and `SatisfiesPressureSelfAveraging`. |
| `Papers/arxiv-2505.02458/TransverseField.lean` | Sections 2.1–2.2 (`lem:opnormT`) | Unitary Walsh–Hadamard diagonalization of `transverseField N`, exact paramagnetic trace $(2\cosh t)^N$, uniform Gibbs diagonal $2^{-N}$, entrywise power-series trace-exponential monotonicity, and Lemma 2.3 (`opNorm_restrictedTransverseField_le_of_diam`). |
| `Papers/arxiv-2505.02458/GaussianConcentration.lean` | Sections 1.1–1.2 (Eqs. 1.4, 1.13, 2.8) | Gaussian lower-tail bound, Massart finite-maximum bound, Lipschitz continuity of `quantumPressure`, self-averaging concentration (`isPSpinProcess_satisfiesPressureSelfAveraging`), and pure $p$-spin realization (`isPSpinProcess_purePSpinEnergy`). |
| `Papers/arxiv-2505.02458/ClassicalLimit.lean` | Section 1.1 (`prop:Clpinfty`, Eq. 1.7) | Annealed and derivative upper bounds, Hölder convexity of classical pressure, truncated second-moment lower bound via binary entropy, and Proposition 1.1 (`classicalPressure_liminf_tendsto_remPressure`, `classicalPressure_limsup_tendsto_remPressure`). |
| `Papers/arxiv-2505.02458/LowerBound.lean` | Section 2.1 (`prop:lower`, Eqs. 2.1–2.3) | Gibbs variational principle applied to classical and paramagnetic Gibbs states, establishing finite-volume and asymptotic lower bounds (`quantumPressure_liminf_ge_qremPressure`). |
| `Papers/arxiv-2505.02458/ExtremeDeviations.lean` | Section 2.2 (Def. 2.2, Eqs. 2.4–2.9) | Extreme negative deviation sets $\mathcal{L}_\varepsilon, \mathcal{L}_\varepsilon^+$, Hamiltonian direct-sum decomposition, maximal $r$-connected components $\mathcal{C}_{\varepsilon,r}$, last-exit path thinning (`exists_separated_extremeNeg_path`), Hamming ball volume bound, and scale selection. |
| `Papers/arxiv-2505.02458/ClusterProbability.lean` | Section 2.2 (`lem:prob`, Eqs. 2.7–2.10) | Union bound over separated extreme-deviation paths and exponential tail estimate for maximal cluster diameters (`exists_cluster_scale_prob_bound`). |
| `Papers/arxiv-2505.02458/MainTheorem.lean` | Sections 1.1, 1.2, 2.3 (`thm:main`, Eq. 1.11) | Trace-exponential decoupling (Eqs. 2.11–2.13), Borel–Cantelli upper bound (`quantumPressure_limsup_le_qremPressure`), Theorem 1.2 (`quantumPSpin_pressure_limit_eq_qremPressure`), Remark 1 even-$p$ corollary, and pure $p$-spin instantiation. |
