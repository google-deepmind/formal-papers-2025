# On the Spectral Analysis of Power Graph of Dihedral Groups (`arXiv:2502.19914v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Basit Auyoob Mir, Fouzul Atik, and Priti Prasanna Mondal, *On the Spectral Analysis of Power Graph of Dihedral Groups* (`arXiv:2502.19914v2`).

## Formalization Notes

The following discrepancies between printed expressions in `main.tex` (`arXiv:2502.19914v2`) and the exact algebraic values for `DihedralGroup (p * q)` were identified and resolved during formalization:

1. **Cubic coefficient in Theorem 4.1 (`\label{Adj_D2pq}`, lines 234, 374, 384)**:
   - **Printed expression**: In the quintic factor of $P_{A(\mathcal{G}_{D_{2pq}})}(\lambda)$, the $\lambda^3$ coefficient is printed as $7 - pq - p - q$.
   - **Exact value**: Expanding the $5 \times 5$ quotient characteristic polynomial gives the $\lambda^3$ coefficient $7 - 3pq - p - q$ (which agrees with the paper's own Example 3.1 for $p = 2, q = 3$, where $7 - 3 \cdot 2 \cdot 3 - 2 - 3 = -16$, whereas $7 - 6 - 2 - 3 = -4$).
   - **Formalization & counterexample**: `Papers.arxiv_2502_19914.erratum_theorem4_1_counterexample` proves that the printed formula disagrees with `(dihedralPowerAdjMatrix (2 * 3) ℝ).charpoly` for the distinct primes `p = 2` and `q = 3`; `Papers.arxiv_2502_19914.charpoly_dihedralPowerAdjMatrix_pq` proves the amended identity with $7 - 3pq - p - q$.

2. **Constant term `Z` in Theorem 4.3 (lines 484, 535, 539)**:
   - **Printed expression**: In the quartic factor $\lambda^4 - (5pq - p - q - 3)\lambda^3 - X\lambda^2 - Y\lambda - Z$ of $P_{\mathcal{SL}(\mathcal{G}_{D_{2pq}})}(\lambda)$, the constant term is printed as
     $$Z_{\text{printed}} = -2p^3q^3 + 2p^3q^2 + 2p^2q^2 - 2p^2q - 2pq^2 - 4p - 4q + 8.$$
   - **Exact value**: Expanding the $5 \times 5$ signless Laplacian quotient characteristic polynomial yields the $p \leftrightarrow q$ symmetric constant term
     $$Z = -2p^3q^3 + 2p^3q^2 + 2p^2q^3 + 2p^2q^2 - 2p^2q - 2pq^2 - 4p - 4q + 8,$$
     which includes the symmetric $+2p^2q^3$ term and matches Example 3.3's constant term $-Z(2, 3) = 72$ (whereas $-Z_{\text{printed}}(2, 3) = 288$).
   - **Formalization & counterexample**: `Papers.arxiv_2502_19914.erratum_theorem4_3_counterexample` proves that the printed formula disagrees with `(dihedralPowerSignlessLapMatrix (2 * 3) ℝ).charpoly` for `p = 2` and `q = 3`; `Papers.arxiv_2502_19914.charpoly_dihedralPowerSignlessLapMatrix_pq` proves the amended identity.

3. **Typographical display-matrix slips in Section 3 (Examples 3.1–3.3) and Section 4 (Laplacian block matrix)**:
   - In Section 3, Example 3.1 (`\label{ex1}`, line 154) writes $V_4 = \{a^4\}$ instead of $V_4 = \{a^3\}$. In the $12 \times 12$ block matrices displayed in Examples 3.1, 3.2, and 3.3 (lines 156–214), the $(3, 2)$ block is printed with subscript $2 \times 1$ instead of $2 \times 2$, the $(3, 5)$ block is printed as $J_{2 \times 6}$ (or $-J_{2 \times 6}$) instead of $O_{2 \times 6}$, and Example 3.1 prints $3I_1$ instead of $O_1$ in the $(4, 4)$ block; the resulting characteristic polynomials and eigenvalues stated in Examples 3.1–3.3 are exact and proved in `Papers/arxiv_2502_19914/MainSpectra.lean`.
   - In Section 4, line 428 prints the $(5, 1)$ block of $\mathcal{L}(\mathcal{G}_{D_{2pq}})$ as $J_{pq \times 1}$ instead of $-J_{pq \times 1}$, whereas the subsequent quotient matrix $B$ (line 461) uses the exact entry $-1$.

## Source & Attribution

- **Title**: *On the Spectral Analysis of Power Graph of Dihedral Groups*
- **Author(s)**: Basit Auyoob Mir, Fouzul Atik, Priti Prasanna Mondal
- **Copyright**: Copyright © 2025 Basit Auyoob Mir, Fouzul Atik, Priti Prasanna Mondal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.19914 (`arXiv:2502.19914v2`); arXiv math.SP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, preliminary results, examples, main theorems, and formalization note repairs in `Papers/arxiv_2502_19914/` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms. Two minor polynomial coefficient discrepancies in the source preprint (`arXiv:2502.19914v2`) are amended in the main statements and accompanied by explicit counterexample theorems in `## Formalization Notes` and `Papers/arxiv_2502_19914/DihedralExamples.lean`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2502_19914.lean` | Top-level export importing all modules of the formalization. |
| `Papers/arxiv_2502_19914/DihedralPowerGraph.lean` | Power graphs `dihedralPowerGraph n` and `zmodPowerGraph n`, adjacency/degree/Laplacian/signless-Laplacian matrices, Section 2 completeness characterization (Theorem 2.1), prime-power adjacency spectrum and exact prime-power equivalence (Theorem 2.2), and block upper triangular determinant product formula (Theorem 2.4). |
| `Papers/arxiv_2502_19914/ZModPowerSpectrum.lean` | Invariant-subspace factorization and sorted Laplacian eigenvalues of `zmodPowerGraph n` for composite `n > 3`. |
| `Papers/arxiv_2502_19914/DihedralLaplacianSpectrum.lean` | Laplacian characteristic polynomial identity relating $\mathcal{G}_{D_{2n}}$ to $\mathcal{G}_{\mathbb{Z}_n}$ and sorted eigenvalue characterization for composite `n > 3` (Section 2, Theorem 2.3). |
| `Papers/arxiv_2502_19914/DihedralPQPartition.lean` | Canonical five-part equitable vertex partition $\{V_1, V_2, V_3, V_4, V_5\}$ of `DihedralGroup (p * q)` for distinct primes `p` and `q`, exact adjacency rules, vertex degrees, and simultaneous reindexing of $A$, $\mathcal{L}$, and $\mathcal{SL}$ into `Matrix.shiftedBlockEquitableMatrix`. |
| `Papers/arxiv_2502_19914/MainSpectra.lean` | Full adjacency, Laplacian, and signless Laplacian characteristic polynomials and spectra of $\mathcal{G}_{D_{2pq}}$ (Section 4, Theorems 4.1–4.3). |
| `Papers/arxiv_2502_19914/DihedralExamples.lean` | Explicit $D_{12}$ counterexamples to Romdhini et al. [2024] (Section 3, Examples 3.1–3.3) and counterexamples for the two source coefficient typos. |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2502_19914`) |
|:--- |:--- |
| Section 1 (`\mathcal{G}_{D_{2n}}`, $A$, $D$, $L$, $\mathcal{SL}$) | `dihedralPowerGraph`, `dihedralPowerAdjMatrix`, `dihedralPowerDegMatrix`, `dihedralPowerLapMatrix`, `dihedralPowerSignlessLapMatrix` |
| Section 2, Theorem 2.1 (Chakrabarty–Ghosh–Sen completeness) | `powerGraph_eq_top_iff_cyclic_primePow` |
| Section 2, Theorem 2.2 (Mehranian et al. prime-power spectrum & equivalence) | `mehranianAdjCharpoly`, `charpoly_adjMatrix_dihedralPowerGraph_of_primePow`, `charpoly_adjMatrix_dihedralPowerGraph_eq_mehranian_iff_isPrimePow` |
| Section 2, Theorem 2.3 (`\label{theo2.5}`, Chattopadhyay–Panigrahi Laplacian eigenvalues) | `charpoly_lapMatrix_dihedralPowerGraph_eq`, `eigenvalues₀_dihedralPowerLapMatrix_of_not_prime` |
| Section 2, Theorem 2.4 (`\label{upperblockmat}`, Horn–Johnson block determinant) | `det_blockUpperTriangular` |
| Section 3, Example 3.1 (`\label{ex1}`, $D_{12}$ adjacency spectrum) | `charpoly_dihedralPowerAdjMatrix_6`, `charpoly_dihedralPowerAdjMatrix_6_ne_romdhini` |
| Section 3, Example 3.2 ($D_{12}$ Laplacian spectrum) | `charpoly_dihedralPowerLapMatrix_6`, `roots_charpoly_dihedralPowerLapMatrix_6`, `charpoly_dihedralPowerLapMatrix_6_ne_romdhini` |
| Section 3, Example 3.3 ($D_{12}$ signless Laplacian spectrum) | `charpoly_dihedralPowerSignlessLapMatrix_6`, `charpoly_dihedralPowerSignlessLapMatrix_6_ne_romdhini` |
| Section 4, Theorem 4.1 (`\label{Adj_D2pq}`, adjacency spectrum of $\mathcal{G}_{D_{2pq}}$) | `dihedralPQAdjQuintic`, `charpoly_dihedralPowerAdjMatrix_pq`, `roots_charpoly_dihedralPowerAdjMatrix_pq` (repaired; see `## Formalization Notes`) |
| Section 4, Theorem 4.2 (Laplacian spectrum of $\mathcal{G}_{D_{2pq}}$) | `charpoly_dihedralPowerLapMatrix_pq`, `roots_charpoly_dihedralPowerLapMatrix_pq` |
| Section 4, Theorem 4.3 (signless Laplacian spectrum of $\mathcal{G}_{D_{2pq}}$) | `dihedralPQSignlessQuartic`, `charpoly_dihedralPowerSignlessLapMatrix_pq`, `roots_charpoly_dihedralPowerSignlessLapMatrix_pq` (repaired; see `## Formalization Notes`) |
