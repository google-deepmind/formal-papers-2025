# Formalization of *On random matrices with large corank* (`arXiv:2510.12933v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zach Hunter, Matthew Kwan, Lisa Sauermann, and Mehtaab Sawhney,
*On random matrices with large corank* (`arXiv:2510.12933`, v1, submitted 2025-10-14;
`draft.tex`).

## Formalization Notes

Two minor discrepancies in `draft.tex` (empty-slice boundary inclusion at $\theta_i = 0$ in the
coordinate compression definition, and a $(1 - 2p)^{nk/2}$ typo in the thin-subspace exponent in
the proof of Theorem 1.1) plus a reversed slice-inclusion symbol in the proof of Lemma 4.3 are
formalized, repaired, and documented in [Formalization Notes](#formalization-notes).

All notes below pertain to the compiled source `draft.tex`
(`arXiv:2510.12933`, v1, submitted 2025-10-14). Each formal counterexample in
[`Errata.lean`](Papers/arxiv_2510_12933/Errata.lean) is proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Empty-slice boundary inclusion in coordinate compression (`draft.tex:393–395, 401–404, 414–416`)

- **Compiled text (`draft.tex:393–395`)**: Coordinate compression $\pi_i(S)$ is defined by setting
  $(\theta_1, \dots, \theta_k) \in \pi_i(S)$ iff $\theta_i \le \mu(S_\theta)$, where $\theta_i \in
  [0, 1)$ and $S_\theta$ is the $i$-th coordinate slice of $S$.
- **Note**: When the slice $S_\theta$ is empty, $\mu(S_\theta) = 0$, so the literal inequality
  $0 \le \mu(S_\theta)$ still holds when $\theta_i = 0$. Consequently, the literal compression
  `Papers.arxiv_2510_12933.literalTorusCompress` includes the measure-zero slice
  $\{\theta : \theta_i = 0\}$ across all other coordinates, even outside the projection of $S$.
  Because adding $\{\theta_i = 0\}$ to the nonempty part of the compression can expand the sumset
  beyond a null set, both Lemma 4.3 (`lem:compression`, `draft.tex:401–404`) and Lemma 4.4
  (`lem:container`, `draft.tex:414–416`) fail literally for `literalTorusCompress`:
  - `Papers.arxiv_2510_12933.errata_compression_literal_counterexample`: exhibits a nonempty,
    closed, positive-measure rectangle $S \subseteq \mathbb{T}^2$ with
    $\mu(S + S) \le 1/8 < 1/4 \le \mu(\pi_1^{\mathrm{lit}}(S) + \pi_1^{\mathrm{lit}}(S))$.
  - `Papers.arxiv_2510_12933.errata_container_literal_counterexample`: exhibits nonempty, closed,
    positive-measure intervals $A_0, A_1 \subseteq \mathbb{T}$ for which
    $\pi_0^{\mathrm{lit}}(\pi_1^{\mathrm{lit}}(A_0 \times A_1)) \ne [0, \mu(A_0)] \times
    [0, \mu(A_1)]$.
- **Repair in formalization**: `Papers.arxiv_2510_12933.torusCompress` adds the intended
  nonempty-slice condition `(torusSlice i θ S).Nonempty`. With this repair, Fact 4.2, Lemma 4.3,
  Lemma 4.4 (for nonempty closed $A_j$), and Lemma 3.1 all hold and are proved in full in
  [`Compression.lean`](Papers/arxiv_2510_12933/Compression.lean).

### 2. Thin-subspace exponent typo in the proof of Theorem 1.1 (`draft.tex:232, 252`)

- **Compiled text (`draft.tex:232, 252`)**: After fixing $p = 1 / 32$, line 232 chooses $c > 0$
  such that $e^{-4c} > \max(1 - 2p, \gamma)$, and line 252 cites Claim 2.2 (`clm:thin`,
  `draft.tex:243`) with $(1 - 2p)^{nk / 2}$ in place of $(1 - p)^{nk / 2}$ to bound
  $2^n (1 - 2p)^{nk/2} + n 2^{2n} \gamma^{nk/2} \le n 2^{2n+1} \exp(-2cnk)$.
- **Note**: Claim 2.2 gives the weaker bound $2^n (1 - p)^{nk/2}$, not
  $2^n (1 - 2p)^{nk/2}$. When $\gamma \le 1 - 2p$, choosing $c > 0$ solely so that
  $e^{-4c} > \max(1 - 2p, \gamma)$ allows $\exp(-2cnk) < (1 - p)^{nk/2}$. This gap is verified
  in Lean by `Papers.arxiv_2510_12933.errata_thin_exponent_gap`.
- **Repair in formalization**: Choosing $c > 0$ via $\delta_0 := \max(1 - p, \gamma) < 1$
  (`Papers.arxiv_2510_12933.main_corank_bound` in [`MainTheorem.lean`](Papers/arxiv_2510_12933/MainTheorem.lean))
  simultaneously controls both $(1 - p)^{nk/2}$ and $\gamma^{nk/2}$ and completes the proof of
  Theorem 1.1.

### 3. Reversed slice inclusion symbol in the proof of Lemma 4.3 (`draft.tex:411`)

- **Compiled text (`draft.tex:411`)**: In the proof of `lem:compression`, the slice inclusion is
  written as $(S + S)_{\theta + \psi} \subseteq S_\theta + S_\psi$, immediately followed by
  $\mu((S + S)_{\theta + \psi}) \ge \mu(S_\theta + S_\psi)$.
- **Note**: The intended and true direction is $S_\theta + S_\psi \subseteq (S + S)_{\theta + \psi}$,
  proved in `Papers.arxiv_2510_12933.torusSlice_add_superset` ([`Defs.lean`](Papers/arxiv_2510_12933/Defs.lean)) and used
  directly in [`Compression.lean`](Papers/arxiv_2510_12933/Compression.lean).

### Note on Standard Tacit Nonemptiness Conventions

Theorem 4.1 (`thm:kneser-mc`, `draft.tex:388–391`) and Lemma 4.4 (`lem:container`,
`draft.tex:414–416`) state closed subsets without explicitly repeating nonemptiness, following
standard additive-combinatorics convention (`AddCircle.exists_empty_add_sharpness_witness` in
`PaperLib/Combinatorics/Additive/CircleSumset.lean` shows the boundary behavior when $A = \emptyset$).
Both `AddCircle.haarAddCircle_real_add_ge_min` and `Papers.arxiv_2510_12933.torusCompressAll_pi`
include the explicit nonemptiness hypotheses directly.

## Source & Attribution

- **Title**: *On random matrices with large corank*
- **Author(s)**: Zach Hunter, Matthew Kwan, Lisa Sauermann, Mehtaab Sawhney
- **Copyright**: Copyright © 2025 Zach Hunter, Matthew Kwan, Lisa Sauermann, Mehtaab Sawhney (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.12933 (`arXiv:2510.12933`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- [`Papers/arxiv-2510.12933.lean`](Papers/arxiv_2510_12933/): Umbrella module re-exporting the
  formalization.
- [`Defs.lean`](Papers/arxiv_2510_12933/Defs.lean): $p$-lazy Rademacher distributions on $\mathbb{R}$ and $\mathbb{Q}$,
  product laws $\mu_p^{\otimes n}$, $\rho_V$, $\mathcal{V}_{\mathrm{thin}}$ /
  $\mathcal{V}_{\mathrm{thick}}$, rank bridges, torus slices, and repaired coordinate compression.
- [`Compression.lean`](Papers/arxiv_2510_12933/Compression.lean): Closedness, measure preservation, sumset contraction (via
  `AddCircle.haarAddCircle_real_add_ge_min` in
  [`CircleSumset.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/CircleSumset.lean)), iterated
  product container compression, and high-dimensional torus doubling via Brunn–Minkowski.
- [`FourierReduction.lean`](Papers/arxiv_2510_12933/FourierReduction.lean): Trigonometric inequality (`lem:trig-iden`),
  integral orthogonal-complement matrix `L`, and Fourier inversion on `UnitAddTorus (Fin k)`.
- [`RelativeConcentration.lean`](Papers/arxiv_2510_12933/RelativeConcentration.lean): Level-set slicing, box pigeonholing,
  and relative anticoncentration (`prop:relative`) plus the $\gamma \ge 1/2$ lower bound.
- [`ThinSubspaces.lean`](Papers/arxiv_2510_12933/ThinSubspaces.lean): Weighted Odlyzko lemma (Tao–Vu 2007, Lemma 4.3) and
  thin-subspace probability bound (`clm:thin`).
- [`ThickSubspaces.lean`](Papers/arxiv_2510_12933/ThickSubspaces.lean): Thick-subspace probability bound (`clm:thick`).
- [`MainTheorem.lean`](Papers/arxiv_2510_12933/MainTheorem.lean): Theorem 1.1 (`thm:main`) for abstract probability spaces
  and the canonical product space `iidMatrixMeasure`.
- [`Errata.lean`](Papers/arxiv_2510_12933/Errata.lean): Counterexamples under standard Lean axioms documenting two minor
  statement/proof discrepancies (`## Formalization Notes`).

## Source Correspondence

| Source label (`draft.tex`) | Lean declaration(s) |
|:--- |:--- |
| Theorem 1.1 (`thm:main`, L185) | `Papers.arxiv_2510_12933.main_corank_bound`, `main_corank_bound_canonical` |
| Proposition 2.1 (`prop:relative`, L216) | `Papers.arxiv_2510_12933.relative_subspace_concentration`, `relative_subspace_concentration_iSup` |
| Remark after Prop. 2.1 (L220–224) | `Papers.arxiv_2510_12933.lazyRademacherMeasure_half`, `relative_subspace_concentration_gamma_ge_half` |
| Claim 2.2 (`clm:thin`, L241) | `Papers.arxiv_2510_12933.thin_subspaces_prob_le` |
| Claim 2.3 (`clm:thick`, L245) | `Papers.arxiv_2510_12933.thick_subspaces_prob_le_of_relative`, `thick_subspaces_prob_le` |
| Weighted Odlyzko lemma (L284; Tao–Vu 2007, Lem. 4.3) | `Papers.arxiv_2510_12933.weighted_odlyzko_lemma` |
| Lemma 3.1 (`lem:frieman-check`, L305) | `Papers.arxiv_2510_12933.torus_doubling_of_subset_closed_half_ennreal`, `torus_doubling_of_subset_closed_half` |
| Fourier reduction (L314–335) | `Papers.arxiv_2510_12933.exists_orth_int_matrix`, `prob_add_mem_subspace_le_integral`, `prob_lazy_mem_subspace_eq_integral` |
| Lemma 3.2 (`lem:trig-iden`, L337) | `Papers.arxiv_2510_12933.abs_cos_mul_abs_cos_le` |
| Theorem 4.1 (`thm:kneser-mc`, L388) | `AddCircle.haarAddCircle_add_ge_min`, `AddCircle.haarAddCircle_real_add_ge_min` (reused from [`CircleSumset.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Additive/CircleSumset.lean)) |
| Compression def & Fact 4.2 (`fct:comp`, L393–399) | `Papers.arxiv_2510_12933.torusCompress`, `isClosed_torusCompress`, `volume_torusCompress`, `torusCompress_mono` |
| Lemma 4.3 (`lem:compression`, L401) | `Papers.arxiv_2510_12933.torusCompress_add_subset`, `volume_torusCompress_add_le` |
| Lemma 4.4 (`lem:container`, L414) | `Papers.arxiv_2510_12933.torusCompress_pi`, `torusCompressAll_pi` |
