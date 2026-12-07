# Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gareth O. Roberts and Jeffrey S. Rosenthal, *Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms* (`arXiv:2501.16506`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Gareth O. Roberts and Jeffrey S. Rosenthal, *Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms* (`arXiv:2501.16506`, `nonrevtemp.tex`).

### 1. Omitted Reversibility and Non-Constancy Hypotheses in Section 3 Log-Concave Maximization

- **Source location**: `nonrevtemp.tex`, Section 3, unlabelled Proposition at lines 338–350:
  > If $\mathcal{A}(\ell)$ is positive, log-concave, $C^1$, and non-increasing, then there exists a unique $\ell_* > 0$ which maximises $\mathrm{eff}(\ell)$.
- **Note**:
  1. **Omitted reversibility assumption ($\mathcal{B}(\ell) = \mathcal{A}(\ell)$)**: The proof at line 342 substitutes $\mathrm{eff}(\ell) = \ell^2 \mathcal{A}(\ell)$, which matches the definition $\mathrm{eff}(\ell) = \ell^2 \bigl[(\mathcal{A}(\ell)-\mathcal{B}(\ell))^2/\mathcal{C}(\ell) + \mathcal{A}(\ell) + \mathcal{B}(\ell)\bigr]$ (up to the constant factor $2$) only in the reversible regime $\mathcal{B}(\ell) = \mathcal{A}(\ell)$. In the non-reversible regime $\mathcal{B}(\ell) = 0$, $\mathcal{C}(\ell) = 1 - \mathcal{A}(\ell)$, one has $\mathrm{eff}(\ell) = \ell^2 \mathcal{A}(\ell) / (1 - \mathcal{A}(\ell))$, and a positive, $C^1$, strictly log-concave, strictly decreasing function $\mathcal{A}(\ell) \to 0$ can achieve its global maximum along an entire interval $(0, 4]$ rather than at a unique point.
  2. **Omitted non-constancy assumption**: Even when $\mathcal{B}(\ell) = \mathcal{A}(\ell)$, the constant function $\mathcal{A}(\ell) \equiv 1/3$ is positive, $C^1$, log-concave, and non-increasing on $(0, \infty)$, yet $\mathrm{eff}(\ell) = \frac{2}{3}\ell^2$ is strictly increasing and unbounded on $(0, \infty)$, so no maximizer exists.
- **Formalization**:
  - Non-reversible non-uniqueness counterexample: `Papers.arxiv_2501_16506.exists_strictLogConcave_strictAnti_nonUnique_max_rescaledEff` in [`Rescaling.lean`](Papers/arxiv_2501_16506/Rescaling.lean).
  - Reversible constant-function non-existence counterexample: `Papers.arxiv_2501_16506.exists_rev_const_no_max_rescaledEff` in [`Rescaling.lean`](Papers/arxiv_2501_16506/Rescaling.lean).
  - Amended theorem under the reversibility hypothesis `B ℓ = A ℓ` and non-constancy of `A` on `(0, ∞)`: `Papers.arxiv_2501_16506.existsUnique_max_rescaledEff_rev` and `Papers.arxiv_2501_16506.isStrictMaxOn_rescaledEff_rev` in [`Rescaling.lean`](Papers/arxiv_2501_16506/Rescaling.lean).

## Source & Attribution

- **Title**: *Quantifying the Speed-Up from Non-Reversibility in MCMC Tempering Algorithms*
- **Author(s)**: Gareth O. Roberts, Jeffrey S. Rosenthal
- **Copyright**: Copyright © 2025 Gareth O. Roberts, Jeffrey S. Rosenthal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.16506 (`arXiv:2501.16506v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, theorems, and corollaries in Sections 2, 3, 4, and 6 of `nonrevtemp.tex` (up to `\end{document}`) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 5 reports empirical computer simulation runs and contains no mathematical statements to formalize.

In Section 3, the paper's first proposition (Proposition 2) on log-concave maximization omits the reversibility assumption $\mathcal{B}(\ell) = \mathcal{A}(\ell)$ and non-constancy of $\mathcal{A}$ on $(0, \infty)$; see `## Formalization Notes` for explicit counterexamples and the repaired uniqueness theorem.

## Module Map

- [`Papers/arxiv-2501.16506.lean`](Papers/arxiv_2501_16506/): Root umbrella module exporting all project files under `Papers.arxiv_2501_16506`.
- [`DoubleBirthDeath.lean`](Papers/arxiv_2501_16506/DoubleBirthDeath.lean): Section 2 double-birth-death transition kernel on `ℤ × Bool`, reversible symmetric lazy random walk lumping and non-lumping counterexample, vertical-horizontal reflection symmetry, and volatility formula `v = (A - B)^2 / C + (A + B)` (Eqs. (1)–(3)).
- [`RegenerativePath.lean`](Papers/arxiv_2501_16506/RegenerativePath.lean): Section 6 conditional `±1` step distribution, canonical regenerative product probability space `DbdRegenOmega`, cycle stopping times `T_n`, and cycle displacement identity.
- [`CycleIndependence.lean`](Papers/arxiv_2501_16506/CycleIndependence.lean): Independence and identical distribution of full regenerative cycle blocks `(G_n, H_n, E_{n,·}, F_{n,·})` and excursion times.
- [`RegenerativeCoupling.lean`](Papers/arxiv_2501_16506/RegenerativeCoupling.lean): Path-law coupling between the regenerative construction and `markovChainLaw` of the double-birth-death kernel, proving Lemma 8.
- [`CycleMoments.lean`](Papers/arxiv_2501_16506/CycleMoments.lean): Wald's identities for geometric stopped sums (Eq. (4)), square-integrability, and cycle duration/displacement expectations and variances, proving Lemma 9.
- [`DiffusionLimit.lean`](Papers/arxiv_2501_16506/DiffusionLimit.lean): Diffusively rescaled path and marginal observables `Z_{M,t} = M^{-1/2} X_{⌊Mt⌋}`, Brownian time-rescaling invariance, and uniform renewal-count approximation bounds.
- [`DiffusionProcessLimit.lean`](Papers/arxiv_2501_16506/DiffusionProcessLimit.lean): Theorem 1 (and Eq. (1)) — functional central limit theorem on `SkorokhodSpace ℝ`, `C(unitInterval, ℝ)`, and `SkorokhodD01` for arbitrary initial laws `ν` on `ℤ × Bool`, and fixed-time marginal convergence to `N(0, v t)`.
- [`Rescaling.lean`](Papers/arxiv_2501_16506/Rescaling.lean): Section 3 spatial rescaling volatility and efficiency, counterexamples and sharp amended theorem for reversible log-concave maximization (Proposition 2), and non-reversible efficiency maximization (Proposition 3).
- [`Tempering.lean`](Papers/arxiv_2501_16506/Tempering.lean): Section 4 tempering efficiency-versus-acceptance curves (Theorem 4), reversible and non-reversible optimal scaling and certified numerical bounds (Theorem 5), the 42% optimal speed-up ratio (Corollary 6), and small-spacing acceptance and efficiency-ratio asymptotics (Corollary 7).

## Source Correspondence

| Source Reference (`nonrevtemp.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2 (lines 162–188) | `dbdKernel`, `hasLaw_fst_markovChainLaw_prod_fairSignMeasure`, `not_hasLaw_fst_markovChainLaw_prod_fairSignMeasure_of_ne` |
| Eqs. (1), (2), (3) (lines 218–254) | `dbdVolatility`, `dbdVolatility_rev`, `dbdVolatility_nonrev` |
| Theorem 1 (lines 209–226) | `tendstoInDistribution_dbdRescaledSkorokhod`, `tendstoInDistribution_dbdRescaledSkorokhod_of_hasLaw`, `tendsto_map_dbdRescaledMarginal`, `tendsto_map_dbdRescaledMarginal_of_hasLaw` |
| Section 3 (lines 315–331) | `rescaledVolatility`, `rescaledEff`, `rescaledEff_rev`, `rescaledEff_nonrev` |
| Proposition 2 (lines 338–350) | `exists_strictLogConcave_strictAnti_nonUnique_max_rescaledEff`, `exists_rev_const_no_max_rescaledEff`, `existsUnique_max_rescaledEff_rev`, `isStrictMaxOn_rescaledEff_rev` |
| Proposition 3 (lines 354–362) | `exists_max_rescaledEff_nonrev`, `exists_max_rescaledEff_nonrev_exp` |
| Theorem 4 (lines 487–499) | `temperingRevEff_eq_of_acc`, `temperingNonrevEff_eq_of_acc` |
| Theorem 5 (lines 551–572) | `existsUnique_temperingRevOpt`, `abs_mul_temperingRevOpt_sub_lt`, `abs_temperingAcc_temperingRevOpt_sub_lt`, `abs_sq_mul_temperingRevEff_temperingRevOpt_sub_lt`, `existsUnique_temperingNonrevOpt`, `abs_mul_temperingNonrevOpt_sub_lt`, `abs_temperingAcc_temperingNonrevOpt_sub_lt`, `abs_sq_mul_temperingNonrevEff_temperingNonrevOpt_sub_lt` |
| Corollary 6 (lines 677–682) | `temperingOptEffRatio_eq_const`, `temperingOptEffRatio_bounds` |
| Corollary 7 (lines 696–703) | `tendsto_temperingAcc_nhdsGT_zero`, `temperingEffRatio_eq`, `tendsto_temperingEffRatio_nhdsGT_zero` |
| Lemma 8 (lines 817–832) | `hasLaw_dbdRegenPath`, `exists_regen_coupling_markovChainLaw` |
| Lemma 9 (lines 867–888) | `integral_dbdCycleLen`, `integral_dbdCycleDisp`, `variance_dbdCycleDisp` |
| Eq. (4) (lines 932–939) | `variance_dbdPlusHalfDisp` |
