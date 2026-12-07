# Cryptoanalysis of a Tropical Triad Matrix Semiring Key Exchange Protocol

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Alvaro Otero Sanchez**, *"Cryptoanalysis of a tropical triad matrix semiring key exchange protocol"*, `arXiv:2503.04555v1` (`2025-03-06`).

## Formalization Notes

- **Canonical carriers**: Tropical numbers use Mathlib's `MaxTropical (WithBot Γ)` (`TropicalExt Γ`, with `TropicalInt := TropicalExt ℤ`, where tropical $-\infty$ is `0` and tropical $0$ is `1`) together with the `CommSemiring` and `Semifield` instances from `PaperLib.Algebra.Tropical.Semiring`. Circulant matrices reuse `Matrix.rowCirculant` (`PaperLib.LinearAlgebra.Matrix.CirculantSpectral`) and `Matrix.circulant` (`Mathlib.LinearAlgebra.Matrix.Circulant`).
- **Typographic normalizations**: Minor variable-letter and carrier notation slips in `Arkiv.tex`—such as `(S, +)` and `(S, ·)` in the definition of a semiring `R` (line 95), `(\overline{\mathbb{Z}}, \oplus, \odot)` for $\mathbb{T} = \mathbb{Z} \cup \{-\infty\}$ (line 124), and `X, Y ∈ \mathbb{M}_n(\mathbb{T})` when introducing the triad protocol whose underlying problem is stated over $\mathbb{M}_n(\overline{\mathbb{T}})$ (lines 338 vs. 365)—are normalized silently to their intended mathematical carriers. Statement-level notes with compiling counterexamples are documented in `## Formalization Notes`.

The notes below record minor statement and proof-display discrepancies encountered while formalizing `Arkiv.tex` (`arXiv:2503.04555v1`), together with their compiling Lean 4 witnesses and formalized statements in `namespace Papers.arxiv_2503_04555`.

1. **Codomain of the maximum cycle mean (`Arkiv.tex`, lines 167–173, `arXiv:2503.04555v1`)**
   - **Source text**: The definition at lines 167–173 introduces $\lambda(A) = \bigoplus_k \bigoplus_{i_1, \dots, i_k \in [n]} \sqrt[\otimes k]{a_{i_1 i_2} \otimes \dots \otimes a_{i_k i_1}}$ for $A \in \mathbb{M}_n(\mathbb{T})$ over $\mathbb{T} = \mathbb{Z} \cup \{-\infty\}$, before switching to $\mathbb{R}_{\max}^{n \times n}$ in the CSR theorem at line 184.
   - **Discrepancy & Lean counterexample**: Because $\sqrt[\otimes k]{x} = x / k$ divides cycle weights by $k$, the maximum cycle mean of an integer tropical matrix need not belong to $\mathbb{Z} \cup \{-\infty\}$. The theorem `cycleMeanInt_not_mem_range_witness` in `Papers/arxiv_2503_04555/TropicalCycleMean.lean` exhibits a $2 \times 2$ matrix over `TropicalInt` whose maximum cycle mean in `TropicalExt R` (for any strictly ordered field `R`, such as `ℚ` or `ℝ`) equals $\mathrm{trop}(1/2)$ and lies outside `Set.range (tropicalIntToRing (R := R))`.
   - **Formalization**: `tropRoot` and `cycleMean` are defined over `TropicalExt R` for any strictly ordered field `R`, with `cycleMeanInt` evaluating integer tropical matrices via the injective semiring homomorphism `tropicalIntToRing`.

2. **Critical-subblock check vs. full-matrix equality in Algorithm 1 (`\label{alg:TTDL}`, `Arkiv.tex`, lines 245–268, `arXiv:2503.04555v1`)**
   - **Source text**: Algorithm 1 loops $\bar{t}_1 = 0 \dots l_Z$ and $\bar{t}_2 = 0 \dots l_W$ (repeating remainder $0$ at $l_Z, l_W$ by `ttdlCore_period_left` and `ttdlCore_period_right`), checks whether $U - (S_Z^{\odot \bar{t}_1} \odot R_Z \odot M \odot C_W \odot S_W^{\odot \bar{t}_2})$ is constant on critical pairs $(i, j) \in Z \times W$, and returns $(t'_1, t'_2, \tau)$ from solving (`\ref{Eq5}`) under `\Ensure t'_1, t'_2, \tau`.
   - **Discrepancy & Lean counterexample**: Consistent with the paper's own remark at line 367 referring to Algorithm 1 as a heuristic algorithm, testing only $(i, j) \in Z \times W$ does not constrain non-critical entries outside $Z \times W$. The theorem `ttdl_heuristic_counterexample` in `Papers/arxiv_2503_04555/KeyExchange.lean` gives a concrete $2 \times 2$ unshifted instance `ttdlCounterU = ttdlCounterD₁ ^ 7 * 1 * ttdlCounterD₂ ^ 7` over `TropicalExt ℚ` with critical cycle $Z = W = [0]$ for which $(r_1, r_2, x, y, \beta, \tau) = (0, 0, 6, 8, 28, 0)$ satisfies `TtdlCandidate` (including `TtdlUniformShift` and `Eq5System`), while $(t'_1, t'_2) = (6, 8)$ disagrees with `ttdlCounterU` at entry $(1, 1)$.
   - **Formalization**: `ttdl_completeness_of_le` proves that every true shifted discrete logarithm solution with $(n - 1) l_Z \le t_1$, $(n - 1) l_W \le t_2$, and finite critical block $Z \times W$ yields an accepted `TtdlCandidate`, and `ttdl_soundness_on_critical_block` proves that every `TtdlCandidate` satisfies $U_{ij} = (\tau \odot D_1^{\odot t'_1} \odot M \odot D_2^{\odot t'_2})_{ij}$ for all $(i, j) \in Z \times W$.

3. **Row-circulant definition vs. column-circulant display in Section 5 (`Arkiv.tex`, lines 146–158 vs. lines 288–303, `arXiv:2503.04555v1`)**
   - **Source text**: The definition at lines 149–156 defines $C[c_0, c_1, \dots, c_{n-1}]$ as the row-circulant matrix with $(i, j)$-entry $c_{(j - i) \bmod n}$, whereas the multiplication proof display at lines 288–303 writes $C[a, b, c]$ as the transposed column-circulant matrix with first row $(a, c, b)$ and $(i, j)$-entry $c_{(i - j) \bmod 3}$.
   - **Discrepancy & Lean counterexample**: The theorem `triadToRowCirculant_ne_triadToColCirculant_witness` in `Papers/arxiv_2503_04555/CirculantIso.lean` shows on `TriadTropicalInt` that `triadToRowCirculant TropicalInt ⟨trop 0, trop 1, trop 2⟩ ≠ triadToColCirculant TropicalInt ⟨trop 0, trop 1, trop 2⟩`.
   - **Formalization**: Both conventions yield valid semiring isomorphisms onto $\mathrm{Circ}\,\mathbb{M}_3(S)$, formalized side-by-side as `triadEquivRowCirculant` (`Matrix.rowCirculant`) and `triadEquivColCirculant` (`Matrix.circulant`).

4. **Subsemiring vs. subring in Corollary `\label{IsomorphismMatrix}` (`Arkiv.tex`, lines 307–310, `arXiv:2503.04555v1`)**
   - **Source text**: Line 308 writes $\mathbb{M}_n(\overline{\mathbb{T}}) \cong \mathbb{M}_n(\mathrm{Circ}\,\mathbb{M}_3(\mathbb{T})) \cong J \leq_{\mathrm{Ring}} \mathbb{M}_{3n}(\mathbb{T})$ ("with $J$ subring of $\mathbb{M}_{3n}(\mathbb{T})$").
   - **Discrepancy & Lean counterexample**: Over the additively idempotent semiring $\mathbb{T}$, $\mathbb{M}_{3n}(\mathbb{T})$ lacks additive inverses: `not_exists_add_right_neg_matrix_tropicalInt` in `Papers/arxiv_2503_04555/CirculantIso.lean` proves that for every $n > 0$, there is no $B \in \mathbb{M}_{3n}(\mathbb{T})$ with $1 + B = 0$.
   - **Formalization**: Corollary `\label{IsomorphismMatrix}` is formalized as the semiring isomorphism `matrixTriadEquivBlockSubsemiring` (specialized as `matrixTriadTropicalIntEquivBlockSubsemiring`) onto the subsemiring `blockRowCirculantSubsemiring n 3 S` of `Matrix (Fin (3 * n)) (Fin (3 * n)) S`, together with `rangeS_matrixTriadTropicalIntToBlockMatrix`.

## Source & Attribution

- **Title**: *Cryptoanalysis of a tropical triad matrix semiring key exchange protocol*
- **Author(s)**: Alvaro Otero Sanchez
- **Copyright**: Copyright © 2025 Alvaro Otero Sanchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.04555 (`arXiv:2503.04555v1`, `arXiv:2503.04555v1`); arXiv math.AC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, theorem, corollary, linear system, algorithm specification, Stickel monomial reinterpretation, and cryptanalytic reduction in `Arkiv.tex` (`arXiv:2503.04555v1`) is formalized inside `namespace Papers.arxiv_2503_04555` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero open-conjecture hypotheses.

## Section-to-Module Mapping

| Source section (`Arkiv.tex`) | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`\label{sec2}`, Stickel monomial reinterpretation) | `Papers/arxiv_2503_04555/KeyExchange.lean` | `stickelEval`, `stickelPubKey`, `stickelSharedKeyA`, `stickelSharedKeyB`, `stickel_correctness`, `matrixTriadTropicalIntToBlockMatrix_pubKeyA_eq_stickel_monomial`, `matrixTriadTropicalIntToBlockMatrix_sharedKeyA_eq_stickel_monomial` |
| Section 3 (`\label{sec3}`, Semirings, right semimodules, tropical & triad semirings) | `Papers/arxiv_2503_04555/TriadSemiring.lean` | `IsAddIdempotent`, `IsRightSemimodule`, `TropicalExt`, `TropicalInt`, `tropicalIntToRing`, `Triad`, `Triad.instSemiring`, `Triad.instCommSemiring`, `Triad.instIdemCommSemiring`, `TriadTropicalInt`, `triadTropicalInt_exists_idemCommSemiring` |
| Section 3 (`\label{sec3}`, Circulant matrices) & Section 5 (`\label{sec7}`, Circulant & block-matrix isomorphisms) | `Papers/arxiv_2503_04555/CirculantIso.lean` | `rowCirculantSubsemiring`, `triadEquivRowCirculant`, `triadEquivColCirculant`, `triadTropicalIntEquivCirculant`, `blockFlattenEquiv`, `blockRowCirculantSubsemiring`, `matrixTriadEquivMatrixCirculant`, `matrixCirculantEquivBlockSubsemiring`, `matrixTriadEquivBlockSubsemiring`, `matrixTriadToBlockMatrix`, `matrixTriadTropicalIntToBlockMatrix` |
| Section 4 (Maximum cycle mean, critical cycles, Kleene star) | `Papers/arxiv_2503_04555/TropicalCycleMean.lean` | `walkWeight`, `tropRoot`, `cycleMean`, `cycleMeanInt`, `cycleMean_eq_sup_tuples`, `tropRoot_cycle_tuple_le_cycleMean`, `isGreatest_cycleMean_tuples`, `SimpleCycle`, `IsCriticalCycle`, `exists_isCriticalCycle_of_cycleMean_ne_zero`, `kleeneStar`, `kleeneStar_mul_kleeneStar_of_cycleMean_le_one` |
| Section 4 (CSR decomposition theorem) | `Papers/arxiv_2503_04555/TropicalCSR.lean` | `csrU`, `csrC`, `csrR`, `csrS`, `csrB`, `csrTweak`, `csr_decomposition_of_le`, `csr_decomposition`, `csr_decomposition_mod`, `pow_apply_eq_csrS_mul_csrR_of_mem_left_of_pred_mul_le`, `pow_apply_eq_csrC_mul_csrS_of_mem_right_of_pred_mul_le`, `csrWitness_summary` |
| Section 4 & Section 6 (Key exchange & triad two-sided DLP reduction) | `Papers/arxiv_2503_04555/KeyExchange.lean` | `IsTwoSidedDlpSol`, `IsShiftedTwoSidedDlpSol`, `ttdlCore`, `csr_shifted_twoSided_apply_of_mem`, `Eq5System`, `TtdlCandidate`, `ttdl_completeness_of_le`, `ttdl_soundness_on_critical_block`, `ttdl_heuristic_counterexample`, `pubKeyA`, `pubKeyB`, `sharedKeyA`, `sharedKeyB`, `keyExchange_correctness`, `triadTwoSidedDlp_iff_tropicalInt`, `triadTwoSidedDlp_iff_tropicalExt`, `keyExchange_attack_of_tropicalTwoSidedDlp`, `keWitness_summary` |
