# Every Recurrent Network Has a Potential Tending to Infinity

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled LaTeX source
(`PotentialKernel.tex`, `arXiv:2502.17285`, published as
*Comptes Rendus. Mathématique*, 2025, DOI `10.5802/crmath.758`) and its formalization in
`Papers.arxiv_2502_17285`.

### 1. Omitted recurrence hypothesis in the uniqueness remark (`PotentialKernel.tex`, Section 1, lines 304–305)

- **Source location**: `PotentialKernel.tex`, Section 1, Remark 1.2 immediately following Theorem 1.1 (lines 304–305).
- **Source statement**:
  > Theorem 1.1 implies that if a rooted network admits a unique potential, then it must tend to infinity. This answers a question raised following [1, Prop. 5.1].
- **Note**: Theorem 1.1 assumes that the rooted network is *recurrent*, whereas Remark 1.2 omits the recurrence hypothesis and states the implication for an arbitrary rooted network. Without recurrence, a transient rooted network can admit a unique network potential that remains bounded and therefore does not tend to infinity.
- **Formalized counterexample**: In `Papers/arxiv-2502.17285/Defs.lean` (`exists_unique_isNetworkPotential_and_not_tendstoInfty_natExp`), consider the infinite connected locally finite half-line graph on `ℕ` (`natHalfLineGraph`) with nearest-neighbor conductances `c(k, k + 1) = 2^k` (`natExpConductance`) rooted at `0`. By Nash–Williams's criterion (`isTransient_natExpConductance`), the network random walk is transient. Solving the discrete harmonic recurrence from `h(0) = 0` and `(Δh)(0) = 1` shows that `h(n) = 2 - 2^(1 - n)` (`natExpPotential`) is the unique network potential on `(natExpConductance, 0)` (`existsUnique_isNetworkPotential_natExpConductance`), yet `h(n) ≤ 2` for every `n : ℕ`, so `h` does not tend to infinity (`not_tendstoInfty_natExpPotential`).
- **Formalized statement**: In `Papers/arxiv-2502.17285/MainTheorem.lean` (`tendstoInfty_of_unique_isNetworkPotential_of_isRecurrent`), adding the hypothesis `(infConductanceKernel c).IsRecurrent o` makes the implication hold: on any infinite connected locally finite *recurrent* network `(G, c, o)`, if there exists a unique network potential `h`, then `TendstoInfty h`.

## Source & Attribution

- **Title**: *Every recurrent network has a potential tending to infinity*
- **Author(s)**: Asaf Nachmias, Yuval Peres
- **Copyright**: Copyright © 2025 Asaf Nachmias, Yuval Peres (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17285 (`arXiv:2502.17285v1`); DOI: https://doi.org/10.5802/crmath.758; Comptes Rendus. Mathématique (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes all definitions, remarks, claims, lemmas, and Theorem 1.1 of Asaf Nachmias and Yuval Peres (`arXiv:2502.17285`) in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, every result in `PotentialKernel.tex` is proved on canonical conductance-network, Markov-kernel, and Sion-minimax carriers (`ProbabilityTheory.IsConductanceNetwork`, `ProbabilityTheory.discreteLaplacian`, `ProbabilityTheory.infConductanceKernel`, `ProbabilityTheory.Kernel.IsRecurrent`, `ProbabilityTheory.markovChainLaw`, `ProbabilityTheory.hittingAfter`, `ProbabilityTheory.cond`, and `Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn`):

- **Section 1**: Network potentials, `TendstoInfty`, recurrence implied by a potential tending to infinity (Remark 1.3), one-dimensional integer-line potentials, and a formal counterexample (`Defs.lean`) plus amended statement (`MainTheorem.lean`) for Remark 1.2 (see `## Formalization Notes`).
- **Section 2**: Killed Green kernel `G_o(x, y)` and symmetric Green density `g_o(x, y)`, dipole characterization and uniform Harnack upper bounds (Claim 2.1), Tychonoff compactness and nonemptiness of the potential set (Claim 2.2), and excursion / first-return identities.
- **Section 3 & Section 3.1**: Radial minimum monotonicity (Remark 3.2), Sion minimax duality, Doob `h`-transform Markov chain (the telescoping product identity, initial-measure path relation, Green kernel identity, and Claim 2.3), escape of the `h`-process to infinity (Claim 2.4), and finite-step trajectory concentration (Lemma 3.3).
- **Section 3.2**: Conditional dipole-potential tail bound (Lemma 3.4), radial divergence of the maximin sphere potential (Lemma 3.1), and construction of a network potential tending to infinity on every infinite connected locally finite recurrent network (Theorem 1.1), accompanied by a joint non-vacuity witness on `(ℤ, 1)`.

## File and Section Map

| File | Paper Reference | Key Declarations (`Papers.arxiv_2502_17285.*`) |
|:--- |:--- |:--- |
| [`../arxiv-2502.17285.lean`](Papers/arxiv_2502_17285/) | Root umbrella | Re-exports all six submodules |
| [`Defs.lean`](Papers/arxiv_2502_17285/Defs.lean) | §1, §3 (`PotentialKernel.tex:262–310, 396`) | `IsEdgeConductance`, `sphere`, `IsNetworkPotential`, `potentialSet`, `TendstoInfty`, `isRecurrent_of_isNetworkPotential_tendstoInfty`, `isNetworkPotential_and_tendstoInfty_convex_int`, `exists_unique_isNetworkPotential_and_not_tendstoInfty_natExp` |
| [`Stopping.lean`](Papers/arxiv_2502_17285/Stopping.lean) | §1 (Remark 1.3), §3 (Remark 3.2), §3.2 (Lemma 3.4) | `martingale_stoppedAt_of_harmonic_off`, `sInf_sphere_mono` (Remark 3.2), `cond_prob_potential_ge_le_div` (Lemma 3.4) |
| [`Dipole.lean`](Papers/arxiv_2502_17285/Dipole.lean) | §2 (Claims 2.1–2.2) | `killedGreenKernel`, `greenDensity`, `IsDipole`, `isDipole_greenDensity_and_bddAbove` (Claim 2.1), `nonempty_isCompact_convex_potentialSet` (Claim 2.2), `infVertexConductance_mul_prob_hit_before_posReturn_eq_inv_greenDensity` |
| [`DoobTransform.lean`](Papers/arxiv_2502_17285/DoobTransform.lean) | §2.2 (Claim 2.3) | `hProcessKernel`, `prod_hProcessKernel_real_eq`, `markovChainLaw_hInitialMeasure_cylinder_eq`, `hProcessGreenKernel_eq_killedGreenKernel_mul_div`, `isTransient_hProcessKernel`, `tsum_hInitialMeasure_mul_hProcessGreenKernel` (Claim 2.3) |
| [`DoobConvergence.lean`](Papers/arxiv_2502_17285/DoobConvergence.lean) | §2.2 (Claim 2.4), §3.1 (Lemma 3.3) | `tendsto_prob_hProcess_gt` (Claim 2.4), `cond_prob_prefix_eq_mul_greenDensity` (conditioned excursion identity), `tendsto_sum_sphere_mul_cond_prob_prefix` (Lemma 3.3), `exists_step_le_liminf_sum_sphere_cond_prob_potential_ge` |
| [`MainTheorem.lean`](Papers/arxiv_2502_17285/MainTheorem.lean) | §1 (Theorem 1.1, Remark 1.2), §3 (Lemma 3.1, Remark 3.2), §3.2 | `sphereProbWeights`, `minSphereValue`, `maxMinSpherePotential`, `maxMinSpherePotential_mono`, `maxMinSpherePotential_eq_minMax` (minimax duality), `tendsto_maxMinSpherePotential_atTop` (Lemma 3.1), `exists_isNetworkPotential_tendstoInfty` (Theorem 1.1), `tendstoInfty_of_unique_isNetworkPotential_of_isRecurrent`, `joint_main_theorem_witness_int` |
