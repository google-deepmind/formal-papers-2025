# SubApSnap: Solving Parameter-Dependent Linear Systems with a Snapshot and Subsampling (`arXiv:2510.04825`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of all deterministic algorithmic properties, theoretical
near-optimality bounds, and mathematical benchmark systems in Eleanor Jones and Yuji Nakatsukasa,
*SubApSnap: Solving parameter-dependent linear systems with a snapshot and subsampling*.

## Formalization Notes

All compiled mathematical statements in Eleanor Jones and Yuji Nakatsukasa, *SubApSnap: Solving
parameter-dependent linear systems with a snapshot and subsampling* (`arXiv:2510.04825`, published
`2025-10-06`; `main.tex`) are formalizable directly as written,
with one minor typographical statement discrepancy in Corollary 5.3.

### 1. Index Typo in Corollary 5.3 (`main.tex:933`, eq. `(5.6)`)

- **Source location**: `main.tex`, Corollary 5.3,
  line `933` (`arXiv:2510.04825v1`, submitted `2025-10-06`, announced `2025-10-07`).
- **Note**: For a snapshot family `{p_i}` covering `Ω` within radius `h` (`min_i ‖p - p_i‖₂ ≤ h`),
  the global constant bound `(5.6)` at lines `929–935` is stated as:
  > $\frac{\|B(p_*) \hat c(p_*) - b(p_*)\|_2}{\|B(p_*) c(p_*) - b(p_*)\|_2} \le \frac{1}{\min_i (\sigma_{\min}(S U(p_i))) - \hat C \hat \delta}$
  > provided that $\min_i (\sigma_{\min}(S U(p_{i\star}))) > \hat C \hat \delta$,
  where $p_{i\star}$ denotes the snapshot point nearest to the test parameter $p_*$ (fixed
  independently of the dummy index $i$, so the minimum over $i$ collapses to the single value
  $\sigma_{\min}(S U(p_{i\star}))$).
  The accompanying proof at `main.tex:951` uses the stronger global hypothesis
  $\min_i (\sigma_{\min}(S U(p_i))) > \hat C \hat \delta$, which is needed to ensure both that the
  denominator $\min_i (\sigma_{\min}(S U(p_i))) - \hat C \hat \delta$ in `(5.6)` is positive and
  that Theorem 5.2 applies around every snapshot point.
- **Compiling Lean counterexample**:
  `Papers.arxiv_2510_04825.cor_maincor_line933_counterexample_fin_two` in
  [`PerturbationWitnesses.lean`](Papers/arxiv_2510_04825/PerturbationWitnesses.lean) constructs an explicit $2 \times 2$
  real system ($n = 2$, $r = 1$, $s = 1$) on $\Omega = [0, 7/8]$ with $9$ equispaced snapshots
  $p_i = (7/64) i$ ($h = 7/128$), $Q_X = [1, 0]^T$, $S = [1, 0]$,
  $A(p) = \begin{bmatrix} 1 - p & -p \\ p & 1 - p \end{bmatrix}$ ($L = 3/2$), test point
  $p_* = 0$ (nearest snapshot $p_{i\star} = p_0 = 0$), and $b_* = [0, 1]^T$.
  Every matrix $A(p)$ is invertible and every $S A(p) Q_X$ has full column rank across all of
  $\Omega$ ($0 < \sigma_{\min}(S U(p_i))$ for all $i$, so $0 < \min_i \sigma_{\min}(S U(p_i))$),
  and the literal line-933 guard $\sigma_{\min}(S U(p_{i\star})) = 1 > \hat C \hat \delta$ holds.
  Yet at $p_8 = 7/8$ we have $\sigma_{\min}(S U(p_8)) = \frac{1/8}{\sqrt{50/64}} < \frac{63}{256}
  \le \hat C \hat \delta$, so the right-hand side of `(5.6)` evaluates to a negative number while
  the residual ratio equals $1$.
- **Amended Lean formalization**:
  `Papers.arxiv_2510_04825.cor_maincor_global` and
  `Papers.arxiv_2510_04825.cor_maincor_global_ratio` (together with the Footnote 6 weighted
  variants `Papers.arxiv_2510_04825.cor_maincor_global_weighted` and
  `Papers.arxiv_2510_04825.cor_maincor_global_weighted_ratio` in
  [`ParameterPerturbation.lean`](Papers/arxiv_2510_04825/ParameterPerturbation.lean)) formalize `(5.6)` under the proof's
  intended global condition $\min_i \sigma_{\min}(S U(p_i)) > \hat C \hat \delta$ (`main.tex:951`).

### Routine Formalization Hypotheses (Not Discrepancies)

Standard tacit non-degeneracy conditions (such as full column rank $0 < \sigma_{\min}(A(p_0) Q_X)$,
$0 < \sigma_{\min}(S U(p_0))$, nonzero optimal residual $0 < \|B c_{\mathrm{opt}} - b\|_2$ when
writing residual ratios, nonnegativity $0 \le L$ on global covering bounds, and strict positivity
$\sigma_{\min}(S U(p_{i\star})) > \widetilde C \widetilde \delta$ at `main.tex:919` to guard
division by zero in `(5.5)`) are made explicit in the Lean signatures alongside both product and
quotient versions.

## Source & Attribution

- **Title**: *SubApSnap: Solving parameter-dependent linear systems with a snapshot and subsampling*
- **Author(s)**: Eleanor Jones and Yuji Nakatsukasa (Mathematical Institute, University of Oxford)
- **Copyright**: Copyright © 2025 Eleanor Jones and Yuji Nakatsukasa (retained under CC BY 4.0)
- **Source**: [arXiv:2510.04825v1](https://arxiv.org/abs/2510.04825v1) (`arXiv:2510.04825v1`,
  submitted `2025-10-06`, announced `2025-10-07`; compiled source `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  `https://creativecommons.org/licenses/by/4.0/` (full legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: The source work is provided under CC BY 4.0 as-is and without
  warranties of any kind, to the extent permitted by Section 5 of CC BY 4.0
  (`https://creativecommons.org/licenses/by/4.0/legalcode`).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2510_04825.lean`,
  `Papers/arxiv_2510_04825/*.lean`, and `README.md`) is an AI-generated adapted work
  translating and formalizing the mathematical definitions, theorem statements, and proofs of the
  preprint in Lean 4, with one statement discrepancy repaired as documented in
  `## Formalization Notes`. No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Included**: Every deterministic theorem, lemma, corollary, structural identity, and mathematical
  model in Sections 3, 5.1, 5.2, 5.3 (Footnote 6), 5.3.1, and 6 (`ex:tridiag`, 6.1, 6.2, 6.2.2,
  6.3), together with explicit finite-dimensional non-vacuity witnesses (`Fin 3 × Fin 2`) and a
  compiling `Fin 2 × Fin 2` counterexample for the line-933 statement discrepancy in Corollary 5.3.
- **Outside deterministic theorem scope**: Randomized sampling guarantees in expectation cited from
  external randomized-NLA literature (e.g., leverage-score concentration bounds and Gaussian oblivious
  embeddings), algorithmic complexity tables (`tab:comlexity`, `tab:complexity_newp`), and empirical
  MATLAB 2025a timing benchmarks. When an `ε`-subspace embedding property holds, the resulting
  deterministic bounds are formalized cleanly via `Matrix.IsSubspaceEmbedding`.
- **Note on Corollary 5.3 (5.6)**: A typographical discrepancy in the stated condition at
  `main.tex:933` (`p_{i*}` instead of `p_i`) is documented with a compiling `2 × 2` counterexample
  (`Papers.arxiv_2510_04825.cor_maincor_line933_counterexample_fin_two`) and formalized under the
  proof's intended condition (`main.tex:951`) in `Papers.arxiv_2510_04825.cor_maincor_global`
  (see `## Formalization Notes`).

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2510_04825`.

| Source Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §3, `(3.1)`–`(3.4)`, `alg:subapsnap`, `sec:subapsnapvsDEIM`, §5.2 snapshots, §6.2.2 delay update | [`Defs.lean`](Papers/arxiv_2510_04825/Defs.lean) | `rowSelectionMatrix`, `IsSubsamplingMatrix`, `apSnapSol`, `subApSnapSol`, `subApSnapSol_eq_of_eqOn_rows`, `subApSnapSol_mul_right_eq`, `subApSnap_residual_eq_zero_of_col_eq`, `subApSnap_interp_of_card_eq`, `subApSnapSol_one_eq_deimProj` |
| §5.1 (`lem:SLSbasics`, `(5.1)`–`(5.3)`), full sampling, embeddings, comparison remarks, §5.3.1 | [`GeneralBounds.lean`](Papers/arxiv_2510_04825/GeneralBounds.lean) | `augmentCol`, `l2CondNum`, `apSnap_residual_le`, `subApSnap_bound_via_thinPolarFactor`, `subApSnap_bound_via_augmented_polar`, `subApSnap_bound_via_delta`, `subApSnap_fullSampling_eq`, `l2CondNum_le_of_isSubspaceEmbedding`, `residual_sandwich_of_isSubspaceEmbedding` |
| §5.2 (`thm:First_bound`, `cor:maincor` `(5.5)` & repaired `(5.6)`), Footnote 6 | [`ParameterPerturbation.lean`](Papers/arxiv_2510_04825/ParameterPerturbation.lean) | `abs_minSingularValue_sub_le`, `l2_opNorm_sub_subsampled_thinPolarFactor_le`, `subApSnap_perturbation_bound_weighted`, `thm_first_bound`, `cor_maincor_closest`, `cor_maincor_global`, `cor_maincor_global_weighted_ratio` |
| §5.2 joint non-vacuity & `cor:maincor` (`main.tex:933`) counterexample | [`PerturbationWitnesses.lean`](Papers/arxiv_2510_04825/PerturbationWitnesses.lean) | `paramPerturbation_witness_fin_three`, `cor_maincor_line933_counterexample_fin_two` |
| §5.2 (`ex:tridiag`), §6.1 (2D heat PDE) | [`PdeExamples.lean`](Papers/arxiv_2510_04825/PdeExamples.lean) | `tridiagParamMatrix`, `posDef_tridiagParamMatrix_of_lt`, `heatFDMatrix`, `posDef_heatFDMatrix`, `heatFDMatrix_abs_lipschitz`, `heatFDMatrix_benchmark_100` |
| §6.2 (`eq:transfer_func`, `sec:largedelayMOR`), §6.3 (KRR) | [`MorAndKrrExamples.lean`](Papers/arxiv_2510_04825/MorAndKrrExamples.lean) | `transferFunc`, `delayPencil`, `isUnit_delayPencil_of_re_eq_zero`, `delayPencil_benchmark_1e7`, `krrMatrix`, `posDef_krrMatrix` |
| Thin polar perturbation prerequisite (`[li1995new]` Thm. 2) | `PaperLib.Analysis.Matrix.PolarPerturbation` | `Matrix.thinPolarModulus`, `Matrix.thinPolarFactor`, `Matrix.l2_opNorm_thinPolarFactor_sub_le`, `Matrix.l2_opNorm_thinPolarFactor_sub_le_three_div` |
