# Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in Luo Long, Coralia Cartis, and Paz Fink Shustin,
*Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization* (`arXiv:2510.15435`).

## Source & Attribution

- **Title**: *Nonlinear Dimensionality Reduction Techniques for Bayesian Optimization*
- **Author(s)**: Luo Long, Coralia Cartis, Paz Fink Shustin
- **Copyright**: Copyright © 2026 Luo Long, Coralia Cartis, Paz Fink Shustin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.15435 (`arXiv:2510.15435v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, lemmas, propositions,
theorems, corollaries, and structural appendix constructions in `arXiv:2510.15435` (numbered using
the paper's compiled shared theorem counter):

- **Fixed-representation BO–VAE convergence theory** (Section 3.2 & Appendix C):
  - Assumption 1 (Reconstruction certificate) and Assumption 2 (Fixed-prior EI specification),
  - Theorem 3 (Fixed-representation BO–VAE): high-probability two-stage expected ambient
    simple-regret bound, combining the representation-gap certificate with a self-contained proof
    of Bull (2011), Theorem 2 for fixed-prior Matérn-$5/2$ Expected Improvement in
    `PaperLib.Statistics.Bayesian.ExpectedImprovementRate`,
  - Corollary 4 (Fixed-representation asymptote): asymptotic convergence of expected ambient
    simple regret to $\Delta_{\mathrm{rep}}$ as $n \to \infty$,
  - Corollary 5 (Exact representation): $O(n^{-1/d})$ exact-representation rate, sufficiency of
    $\delta_{\mathcal{M}} = \varepsilon_N^{\mathrm{cert}} = 0$, and an explicit non-necessity
    witness with $\Delta_{\mathrm{rep}} = 0$ while $\delta_{\mathcal{M}} > 0$ and
    $\varepsilon_N^{\mathrm{cert}} > 0$,
  - Lemma 6: PAC–Bayes population reconstruction certificate, including a self-contained proof of
    the specialized Mbacke–Clerc–Germain (2023), Theorem 4.3 bound from Donsker–Varadhan duality,
    KL tensorization, Fubini's theorem, Hoeffding's lemma, Markov's inequality, and
    Kantorovich–Rubinstein weak duality,
  - Lemma 7: average-to-uniform conversion under a local lower-mass condition and its closed-form
    balancing radius,
  - Lemma 8: Lipschitz continuity of population reconstruction loss and uniform reconstruction
    within the conditioned BO latent region,
  - Proposition 9: certified two-sided bound on the fixed-VAE representation gap.
- **Preliminaries, diagnostics, and appendix constructions** (Sections 1, 2.2–2.3, 3, 4.3, and
  Appendices B, D, E):
  - Diagonal Gaussian VAE KL and Bures–Wasserstein-2 closed forms, soft-triplet smoothing limit,
    stochastic decoder-induced latent lower bound, and diagnostic representation-floor upper
    estimates,
  - Curved-preimage benchmark constructions, exact preimage parametrization, global-minimum
    preservation, and Ackley/Rastrigin/Rosenbrock/Branin–Hoo domain transforms (Appendix B),
  - Sequential Domain Reduction feasibility, incumbent containment, non-nesting, and expansion
    witnesses (Appendix D),
  - Regularized empirical covariance positive-definiteness, Cholesky factorization, and affine
    latent calibration equivalences (Appendix E).

Empirical benchmark plots, training scripts, and experimental tables in Section 4 and Appendix F
contain no mathematical theorems and are not formalized.

## Module Structure

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| `PaperLib.Statistics.Bayesian.ExpectedImprovementRate` | Fixed-prior Matérn-$5/2$ RKHS, GP posterior mean/std, Expected Improvement trajectories, packing bound, and Bull (2011) Theorem 2 | Cited external result (Section 3.2, Appendix C.3) |
| `Papers.arxiv_2510_15435.Defs` | Ambient/latent objectives, domain and representation gaps, diagonal Gaussian KL & $W_2$, certificates, soft-triplet smoothing, diagnostic floor | Sections 1, 2.2–2.3, 3, 3.2, 4.3, Appendix C.1 |
| `Papers.arxiv_2510_15435.PacBayesCertificate` | KL tensorization, encoder-shift bound, Mbacke–Clerc–Germain Theorem 4.3, Lemma 6 | Appendix C.1 (Lemma 6) |
| `Papers.arxiv_2510_15435.RepresentationGap` | Lemma 7 (average-to-uniform & closed form), Lemma 8 (conditioned uniform reconstruction), Proposition 9 (certified representation gap) | Appendix C.1–C.2 |
| `Papers.arxiv_2510_15435.MainTheorem` | Expected ambient simple regret, Theorem 3, Corollary 4, Corollary 5 | Section 3.2, Appendix C.3 |
| `Papers.arxiv_2510_15435.Witnesses` | Concrete $D = 2, d = 1$ non-necessity witness for Corollary 5 and intended-domain joint non-vacuity witness for Theorem 3 and Corollary 4 | Section 3.2 |
| `Papers.arxiv_2510_15435.CurvedPreimageAndSDR` | Curved-preimage benchmarks and transforms, SDR feasibility/non-nesting/expansion, latent calibration bijections | Appendices B, D, E |
| `Papers.arxiv_2510_15435` | Top-level entry point re-exporting all paper modules | All |

## Formalization Notes

None.
