# Cellular, Cell-less, and Everything in Between: A Unified Framework for Utility Region Analysis in Wireless Networks

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Renato Luis Garrido Cavalcante, Tomasz Piotrowski, and Sławomir Stańczak**, *"Cellular, Cell-less, and Everything in Between: A Unified Framework for Utility Region Analysis in Wireless Networks"*, `arXiv:2507.23707v6` (*IEEE Transactions on Signal Processing*, 2026).

## Source & Attribution

- **Title**: *Cellular, Cell-less, and Everything in Between: A Unified Framework for Utility Region Analysis in Wireless Networks*
- **Author(s)**: Renato Luis Garrido Cavalcante, Tomasz Piotrowski, Slawomir Stanczak
- **Copyright**: Copyright © 2026 Renato Luis Garrido Cavalcante, Tomasz Piotrowski, Slawomir Stanczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.23707 (`arXiv:2507.23707v6`); IEEE Transactions on Signal Processing, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2507.23707v6` (matching the latest arXiv version).
- **Namespace**: All paper declarations reside in `namespace Papers.arxiv_2507_23707` across the modules in `Papers/arxiv_2507_23707/`.
- **Shared mathematical prerequisites**: General matrix theory for inverse Z-matrices and inverse M-matrices — including the Fiedler–Pták / Johnson–Smith equivalence for nonnegative matrices (`Matrix.isInverseZMatrix_iff_isInverseMMatrix_of_nonneg`), `2 × 2` determinant criteria (`Matrix.isInverseZMatrix_finTwo_iff_det_pos`), complementary principal-minor positivity (`Matrix.IsInverseZMatrix.principalMinor_pos`, `Matrix.IsInverseZMatrix.det_submatrix_two_pos`), Neumann-series diagonal shifts (`Matrix.exists_pos_smul_add_isInverseZMatrix`), Sherman–Morrison nonnegative diagonal perturbations (`Matrix.IsInverseMMatrix.add_diagonal`), and Friedland's diagonal-scaling Perron-root convexity theorem (`Matrix.perronRoot_diagonal_mul_convexOn`) — is formalized in `PaperLib/LinearAlgebra/Matrix/InverseZMatrix.lean` and reused directly by the paper modules.

## Section-to-Module Mapping

| Paper Section / Material | Source Items (`scheduling.tex`) | Lean Module |
| :--- | :--- | :--- |
| Section I.A — Time sharing, weak Pareto efficiency & max-min fairness | Utility form `(1)` & full-cone weak Pareto boundary norm equality (`PowerConstrainedRegions.lean`), weighted max-min problem `(2)`, convex invariance vs. nonconvex strict time-sharing gain (Fig. 1) | `Papers/arxiv_2507_23707/PowerConstrainedRegions.lean`, `Papers/arxiv_2507_23707/SumRateAndSelfInterference.lean` |
| Section II.A — Notation, interference mappings & asymptotic mappings | Definite seminorms, monotone and polyhedral norms, Definitions 1–2 (`def.sif`, `def.am`) | `Papers/arxiv_2507_23707/InterferenceDefs.lean` |
| Section II.A–II.B & Supplemental Material — Nonlinear spectral radius & spectral gauge | Definition 3 (`def.nl_radius`), linear Perron consistency, spectral gauge continuity & convexity extension, Supplemental Facts `fact.achieved`, `fact.ineq_spec`, `fact.continuity` | `Papers/arxiv_2507_23707/NonlinearSpectralRadius.lean` |
| Section II.B–II.C & Supplemental Material — Conditional eigenpairs & norm-coupled mappings | Krause conditional eigenpair & normalized iteration (`fact.cond_eig`, `(39)`), fixed-point & feasibility criteria (`fact.tinf`, `fact.feasibility`), Lemma 1 (`lemma.f`), Definition 4 (`def.compatible`), Proposition 1 (`proposition.cond_eig`), Examples 1–3, Remark 1 | `Papers/arxiv_2507_23707/SpectralTheory.lean` |
| Section II.D — Norm-inducing mappings | Propositions 2–3 (`proposition.qnorm`, `prop.norm`), Definition 5 (`def.norm_inducing`), Example 4 (`example.M`), Remark 2 (`remark.triangular` for both symmetric PSD and triangular matrices), Example 5 (`example.induced_norm`, `(16)`) | `Papers/arxiv_2507_23707/NormInducing.lean` |
| Section III.A–III.B — Wireless interference models & unconstrained regions | Unified uplink SINR `(19)` & interference `(21)` (`UplinkNetwork`), cell-less UatF beamforming on probability spaces (`example.cell-less`, `(20)` & Remark 3 on channel estimation), cellular site selection (`example.cellular`), affine model (`example.linear`, `(28)`), unconstrained SINR `(26)` & rate `(29)` regions, Proposition 4 (`proposition.Rconvexity`), Corollary 1 (`cor.setr`), Remark 4 (`remark.nopc`) | `Papers/arxiv_2507_23707/UplinkNetworks.lean` |
| Section III.C — Power-constrained SINR & rate regions | Power-constrained SINR `(32)` & rate `(33)` regions, Proposition 5 (`proposition.wp` & boundary norm equality), closed regions `(34)`–`(35)`, Proposition 6 (`proposition.norm_inducing_G`), Corollary 2 (`cor.withpc`), Remark 5 (`remark.simplicity`) | `Papers/arxiv_2507_23707/PowerConstrainedRegions.lean` |
| Section IV.B–IV.D & Section V — Channel Z-compatibility, numerical check & conjecture disproof | Favorable propagation, Definition 6 (`def.ch_compatible`), Remark 6 (`remark.zmatrix`), Section V `3 × 3` simulation matrix obstruction, Lyapunov diagonal scaling, and disproof of both directions of the Stańczak–Wiczanowski–Boche conjecture (`subsect.conjecture`) | `Papers/arxiv_2507_23707/ConjectureCounterexample.lean` |
| Section IV.A & IV.E — Self-interference, sum-rate maximization & hidden convexity | Corollary 3 (`cor.selfint`), Z-compatibility convexity certificates, weighted sum-rate maximization `(37)` & unique optimal power recovery (`subsect.sum`), Remark 7 (`remark.design` explicit `2 × 2` separation between nonconvex SINR region and convex closed rate region) | `Papers/arxiv_2507_23707/SumRateAndSelfInterference.lean` |
| Supplemental Material — Inverse Z-/M-matrix facts | Facts `fact.2x2`, `fact.diag`, `fact.dsum`, `fact.zm`, `fact.friedland` | `PaperLib/LinearAlgebra/Matrix/InverseZMatrix.lean` |
