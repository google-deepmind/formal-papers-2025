# Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems (`arXiv:2506.18265v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel de Roux, Zedong Peng, and David E. Bernal Neira,
*Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems*
([`arXiv:2506.18265v1`](https://arxiv.org/abs/2506.18265v1)).

## Scope

All theorems and definitions are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), covering the mathematical content of Sections 1.1, 2, 3, 4,
and 5 (Subsections 5.1–5.2) of `arXiv:2506.18265v1`:

- **Formalized**:
  - Frobenius inner product, `ISDP`, `BSDP`, `BQCQP`, Theorem 1 (`BQCQP`–`BSDP` exact
    equivalence, with the repaired `2 d_iᵀ x` constraint factor), Schur-complement block-border
    equivalence, cardinality-constrained Boolean least squares (`BLSSDP`), and quadratic knapsack
    (`QK` and `QKSDP`).
  - Polyhedral outer approximations $P_{\mathcal{T}}$ (Definition 1), `OASDP(P_T)`, `SDP(X^L)`,
    sandwich inequality, `DSDP(X^L)` (Observation 1), finite-convergence duality (Lemma 1),
    initialization cuts $\{(e_i \pm e_j)(e_i \pm e_j)^\top\}$ and $2|X_{ij}| \le X_{ii} + X_{jj}$,
    and non-cycling / finite termination of Algorithm 1.
  - Simultaneous orthogonal diagonalization of pairwise commuting real symmetric matrices,
    commuting aggregation LP, Lorentz and rotated second-order cones (with the repaired
    Euclidean-norm Lorentz cone definition) and their linear equivalence, $2 \times 2$ minor
    RSOC/SOC cuts, continuous `QCQP`/Shor/Shor-SOC relaxations, `SOC(𝒮, 𝒯)`, bordered inner
    Lagrangian dual `DSDP(x^L)` with unconditional strong duality (`exists_borderDual_strong_duality`),
    and correctness / spectral-separation / finite-termination invariants for Algorithms 2 and 3.
  - Spectral eigendecomposition cut disaggregation (Observation 2), bordered SOC disaggregation
    (Lemma 2, including the sharp cut-only form without redundant PSD assumptions), and
    Kim–Kojima–Yamashita RSOC disaggregation.
  - Nontrivial `Fin 1` / `Fin 2` / `Fin 3` feasibility, optimality, and separation witnesses, plus
    Lean counterexamples and repaired formulations for the two source discrepancies under
    `## Formalization Notes` below.
- **Out of scope**: Empirical solver benchmarks, runtime plots/tables, and prose concluding remarks (Sections 6 and 7).

## Formalization Notes

1. **Factor of `2` in the linear terms of `\eqref{BSDP}`, `\eqref{qcqp_prob_shor}`,
   `\eqref{shor_soc}`, and `\eqref{soc_bsdp}`** (`arxiv-format.tex:228`, `arxiv-format.tex:466`, `arxiv-format.tex:476`, `arxiv-format.tex:493`, Sections 2.3 and 4.1, `arXiv:2506.18265v1`):
   - *Source discrepancy*: `\eqref{BQCQP}` and `\eqref{qcqp_prob}` write quadratic objective and
     inequality constraint terms as $x^\top C x + 2 d_0^\top x$ and
     $x^\top A_i x + 2 d_i^\top x \le b_i$. In the reformulation `\eqref{BSDP}` and relaxation
     `\eqref{soc_bsdp}`, the linear constraint term is printed as $\langle A_i, X \rangle + d_i^\top x \le b_i$
     without the factor of `2`; in `\eqref{qcqp_prob_shor}` and `\eqref{shor_soc}`, the factor
     of `2` does not appear in either $\langle C, X \rangle + d_0^\top x$ or
     $\langle A_i, X \rangle + d_i^\top x \le b_i$.
   - *Lean counterexamples*:
     - `Papers.arxiv_2506_18265.bsdp_literal_missing_two_counterexample`
       ([`Preliminaries.lean`](Papers/arxiv_2506_18265/Preliminaries.lean)) constructs a `BQCQP 1 1 0` instance in which
       `(!![1], ![1])` satisfies the literally printed `(BSDP)` constraints with objective `-2`,
       whereas `![1]` is infeasible for `(BQCQP)` and the sole `(BQCQP)`-feasible point `![0]`
       has objective `0`.
     - `Papers.arxiv_2506_18265.shor_missing_two_counterexample`
       ([`SpectralSOC.lean`](Papers/arxiv_2506_18265/SpectralSOC.lean)) gives a `QCQP 1 0` instance where `![-1]` attains
       objective `-1` while every literally printed Shor-feasible point has objective `≥ -1/4`,
       and a `QCQP 1 1` instance where `![1]` is `QCQP`-feasible while `(!![1], ![1])` violates
       the literally printed Shor constraint.
   - *Repaired statements*: Including `2 * (P.d i ⬝ᵥ x)` (and `2 * (P.d0 ⬝ᵥ x)` in the Shor
     relaxations) restores exact equivalence in `bqcqp_equiv_bsdp`, relaxation soundness in
     `QCQP.shor_lower_bound` and `QCQP.shorSOC_lower_bound`, and `isSOCBSDPFeasible_of_isBSDPFeasible`.

2. **Squared Euclidean norm in the definition of `\mathcal{L}^{1+n}`** (`arxiv-format.tex:435`, Section 4.1, `arXiv:2506.18265v1`):
   - *Source discrepancy*: Section 4.1 defines the second-order cone as
     $\mathcal{L}^{1+n} = \{(r, t) \in \mathbb{R}^{1+n} : r \ge \|t\|_2^2\}$, squaring the norm
     $\|t\|_2$, and immediately states that $(r, s, t) \in \mathcal{V}^{2+n}$ if and only if
     $(r + s, r - s, \sqrt{2}\, t_1, \dots, \sqrt{2}\, t_n) \in \mathcal{L}^{2+n}$. Under
     $r \ge \|t\|_2^2$, the set fails closure under positive scalar multiplication and the stated
     linear equivalence with $\mathcal{V}^{2+n}$ does not hold.
   - *Lean counterexample*: `Papers.arxiv_2506_18265.lorentz_squared_norm_counterexample`
     ([`SpectralSOC.lean`](Papers/arxiv_2506_18265/SpectralSOC.lean)) verifies that `(1, 1 / 2, ![1])` lies in
     `memRotatedSOC`, while `(3 / 2, ![1 / 2, √2])` violates `IsLiteralSquaredLorentz`, and
     `2 • (1, ![1])` exits `IsLiteralSquaredLorentz`.
   - *Repaired statement*: Defining `memLorentzCone` via `r ≥ ‖t‖₂` (matching
     `ProperCone.secondOrderCone`) restores cone closure and the linear equivalence
     `memRotatedSOC_iff_memLorentzCone`.

## Module Map

| Source section | Lean module | Main declarations |
| :--- | :--- | :--- |
| Core shared structures | [`Papers/arxiv_2506_18265/Defs.lean`](Papers/arxiv_2506_18265/Defs.lean) | `frobInner`, `ISDP`, `ISDP.IsFeasible`, `ISDP.IsBSDP`, `BQCQP`, `BQCQP.IsFeasible`, `BQCQP.IsBSDPFeasible` |
| Sections 1.1, 2, 5.1–5.2 | [`Papers/arxiv_2506_18265/Preliminaries.lean`](Papers/arxiv_2506_18265/Preliminaries.lean) | `frobInner`, `ISDP`, `BQCQP`, `bqcqp_equiv_bsdp`, `BLSProblem`, `bls_equiv_blssdp`, `QKPProblem`, `qkp_equiv_qksdp` |
| Section 3 | [`Papers/arxiv_2506_18265/OuterApprox.lean`](Papers/arxiv_2506_18265/OuterApprox.lean) | `IsPolyhedralOuterApprox`, `polyOuterApprox`, `ISDP.sandwich_inequality`, `ISDP.observation_1_weak_duality`, `ISDP.lemma_1_finiteSDP`, `initCutSet`, `alg1_no_cycling`, `alg1_finite_termination` |
| Sections 4, 4.1 | [`Papers/arxiv_2506_18265/SpectralSOC.lean`](Papers/arxiv_2506_18265/SpectralSOC.lean) | `IsCommutingAggFeasible`, `exists_simultaneous_eigbasis_of_commute`, `spectralLinear_exact_of_simultaneous_diag`, `memLorentzCone`, `memRotatedSOC`, `memRotatedSOC_iff_memLorentzCone`, `minor_rsoc_of_posSemidef`, `minor_soc_cut_of_posSemidef`, `QCQP`, `BQCQP.IsSOCBSDPFeasible`, `soc_bsdp_lower_bound`, `spectral_lazy_cut_of_not_posSemidef` |
| Section 4.1 (Algorithms 2 & 3) | [`Papers/arxiv_2506_18265/SpectralAlgorithms.lean`](Papers/arxiv_2506_18265/SpectralAlgorithms.lean) | `BQCQP.IsBorderDualFeasible`, `BQCQP.borderDualObj`, `BQCQP.exists_borderDual_strong_duality`, `BQCQP.lemma_1_soc_bsdp`, `BQCQP.IsSpectralInitSet`, `SpecSocOAIterate`, `alg2_no_cycling`, `alg2_finite_termination`, `soc_bsdp_lazy_cut_of_eigenvalue_lt_neg`, `alg2_fin_two_witness`, `alg2_pos_obj_witness` |
| Section 4.2 | [`Papers/arxiv_2506_18265/CutDisaggregation.lean`](Papers/arxiv_2506_18265/CutDisaggregation.lean) | `observation_2_eig_disaggregation`, `lemma_2_soc_valid_of_cuts`, `lemma_2_soc_valid`, `posSemidef_iff_removeIdx`, `rsoc_cut_equiv`, `rsoc_cut_of_posSemidef`, `rsoc_cut_single_recovers_minor` |
| Umbrella | [`Papers/arxiv_2506_18265.lean`](Papers/arxiv_2506_18265/) | Re-exports all five paper modules |

## Source & Attribution

- **Title**: *Spectral Outer-Approximation Algorithms for Binary Semidefinite Problems*
- **Author(s)**: Daniel de Roux, Zedong Peng, David E. Bernal Neira
- **Copyright**: Copyright © 2025 Daniel de Roux, Zedong Peng, David E. Bernal Neira (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.18265 (`arXiv:2506.18265v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
