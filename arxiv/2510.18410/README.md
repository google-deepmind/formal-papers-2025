# MAGDrop: Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees (`arXiv:2510.18410v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *MAGDrop: Momentum Adaptive Gradient Dropout With Provable Generalization Guarantees*
- **Author(s)**: Adeel Safder, Bum Jun Kim
- **Copyright**: Copyright © 2026 Adeel Safder, Bum Jun Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.18410 (`arXiv:2510.18410v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Formalization Overview

This package formalizes 100% of the mathematical definitions, lemmas, propositions, theorems, and analytical calculations in `main.tex` (`arXiv:2510.18410v3`, 1,727 compiled lines):

- **MAGDrop Adaptive Variance Schedule (Section 3 / `sec:method`)**: Exponential moving average gradient momentum (`momentumStep`, `momentumSeq`), mean normalization (`meanMomentum`, `normMomentum`, `eq:momentum-normalization`), clamped adaptive multiplier (`gammaUpdate`, `eq:gamma_update`), per-unit variance boundedness (`lem:stability`), and the zero-mean fallback remark (Remark, `main.tex:891-897`).
- **MAGDrop-Subspace Affine Parameterization (Section 3.1 / `sec:subspace`, `alg:subspace`)**: Orthonormal-column parameterization `W = W₀ + reshapeVec (U *ᵥ z)` (`subspaceMap`), latent and pushed-forward Gaussian priors/posteriors (`subspaceLatentPrior`, `subspaceLatentPosterior`, `subspacePrior`, `subspacePosterior`, `eq:subspace_posterior`), exact KL divergences via injective pushforward (`eq:subspace_kl`), initialization KL (`eq:kl_init`), and the two-phase prior/posterior kernel formulation (`subspacePriorKernel`, `subspacePosteriorKernel`, `alg:subspace`).
- **PAC-Bayes Generalization Guarantees (Section 3.2 / `sec:pacbayes`)**:
  - **Theorem 1 (`thm:main`)**: Simultaneous-over-all-`Q` PAC-Bayes--Hoeffding generalization bound (`eq:bound`) via Donsker--Varadhan variational inequality and Hoeffding's lemma (`pacBayes_hoeffding_bound`, `pacBayes_sample_theorem1_pair`), exact full-head and subspace Gaussian KL evaluation (`eq:kl`, `eq:subspace_kl`), optimal-`λ` square-root Pinsker bound (`eq:bound_opt`), full-head classification Theorem 1 (`magdrop_fullHead_pacBayes_theorem1`), MAGDrop-Subspace Theorem 1 (`magdrop_subspace_pacBayes_theorem1`), and two-phase Phase-1-to-Phase-2 kernel Theorem 1 (`magdrop_subspace_twoPhase_product_theorem1`).
  - **PAC-Bayes-kl, KL Inversion, and Pinsker Tightness**: Uniform Langford--Seeger--Maurer PAC-Bayes-kl bound (`pacBayes_binaryKL_uniform_of_eight_le`, `eq:kl_bound`) built via `MaurerBinomial.integral_exp_mul_binaryKL_pi_le_two_sqrt`, KL inversion (`klInv` abbreviating `InformationTheory.binaryKLUpperInv`, `pacBayes_klInv_uniform`, `eq:kl_inv`), Proposition 1 (`prop:tight`, `klInv_le_min_add_sqrt_div_two`) showing `kl⁻¹(p̂, ε) ≤ min(1, p̂ + √(ε/2))`, and Pinsker consequence `pacBayes_sqrt_of_binaryKL`.
  - **Monte Carlo Certification Correction**: Joint sample-and-Monte-Carlo Hoeffding certificate with confidence `1 - δ_PB - δ_MC` (`mc_certificate_joint`, `subspace_mc_certificate_joint`, `subspace_mc_certificate_joint_of_params`).
- **Analytical Computations in Experiments and Discussion (Sections 4–5)**: Numerical CIFAR-10 `r = 50` KL-at-initialization (`klInit_approx_fifty_bounds`), full-head variance-mismatch KL (`cifar10_fullHead_variance_mismatch_bounds`), CIFAR-10 MC correction (`mcCorrection_cifar10_bounds`), qualitative directional noise-cost covariance trace identity `half_trace_subspaceInitCov_mul` (`eq:qual_noise_cost`), multi-layer product KL additivity (`InformationTheory.klDiv_pi_eq_sum`, `multilayer_pacBayes_theorem1`), and a joint intended-domain non-vacuity witness (`exists_magdrop_pacBayes_intended_witness`).

*(Note: Empirical training runs, benchmark tables, and empirical accuracy plots in Section 4 are experimental measurements rather than mathematical theorems; all mathematical identities and bounds referenced in Sections 4–5 are formalized.)*

## Section-to-Module Mapping

| Paper Section / Label | Lean Module | Key Declarations (`Papers.arxiv_2510_18410.*`) |
|---|---|---|
| Section 3 (`sec:method`, `eq:momentum-normalization`, `eq:gamma_update`, `lem:stability`, Remark) | `Defs.lean`, `Algorithm.lean` | `defaultSigmaBaseSq`, `defaultBeta`, `defaultAdaptCoeff`, `defaultGammaMin`, `defaultGammaMax`, `defaultLatentLR`, `meanAbsGrad`, `momentumSeq`, `normMomentum`, `gammaUpdate`, `phase2Gamma`, `unitPosteriorVar_phase2Gamma_mem_Icc`, `subspacePosteriorVar_phase2Gamma_mem_Icc`, `gammaUpdate_of_meanMomentum_eq_zero` |
| Section 3.1 (`sec:subspace`, `eq:subspace_posterior`, `eq:subspace_kl`, `eq:kl_init`, `alg:subspace`) | `Defs.lean`, `SubspaceKL.lean` | `subspaceMap`, `subspaceProj`, `subspaceLatentPrior`, `subspaceLatentPosterior`, `subspacePrior`, `subspacePosterior`, `injective_subspaceMap`, `klDiv_subspaceMap_eq`, `toReal_klDiv_fullHead_eq`, `toReal_klDiv_subspace_eq`, `toReal_klDiv_subspace_init` |
| Section 3.2 (`eq:kl_bound`, `eq:kl_inv`, `prop:tight`, `eq:bound_opt`) | `Defs.lean`, `PacBayesKL.lean` | `klInv` (`InformationTheory.binaryKLUpperInv`), `binaryKL_integral_le`, `lintegral_exp_mul_binaryKL_le_two_sqrt`, `pacBayes_binaryKL_uniform`, `pacBayes_binaryKL_uniform_of_eight_le`, `pacBayes_klInv_uniform`, `klInv_le_min_add_sqrt_div_two`, `pacBayes_sqrt_of_binaryKL` |
| Section 3.2 (`thm:main`, `eq:bound`, `eq:kl`, `eq:bound_opt`) | `PacBayesBound.lean` | `headPredict`, `headZeroOneLoss`, `measurable_headZeroOneLoss`, `pacBayes_hoeffding_bound`, `pacBayes_sample_theorem1_pair`, `magdrop_fullHead_pacBayes_theorem1`, `magdrop_subspace_pacBayes_theorem1`, `subspacePriorKernel`, `magdrop_subspace_twoPhase_product_theorem1` |
| Section 3.2 MC Certificate, Section 4 (`eq:qual_noise_cost`, CIFAR-10), Section 5 (Multi-layer) | `SubspaceKL.lean`, `MCCertificate.lean` | `klInit_approx_bounds`, `klInit_approx_fifty_bounds`, `cifar10_fullHead_variance_mismatch_bounds`, `subspaceInitCov`, `half_trace_subspaceInitCov_mul`, `mcEmpRisk_hoeffding`, `mc_certificate_joint`, `subspace_mc_certificate_joint`, `subspace_mc_certificate_joint_of_params`, `mcCorrection_cifar10_bounds`, `multilayer_pacBayes_theorem1`, `exists_magdrop_pacBayes_intended_witness` |

## Build & Verification

```bash
lake build
```
