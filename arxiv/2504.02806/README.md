# Vertex-Based Localization of Turán's Theorem (`arXiv:2504.02806`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rajat Adak and L. Sunil Chandran, *"Vertex-Based Localization of Turán's Theorem"*, `arXiv:2504.02806` (arXiv math.CO, 2025).

## Formalization Notes

1. **Equality characterization in the Bradač–Malec–Tompkins theorem (Theorem 1.5, `arXiv:2504.02806`)**:
   - **Note**: Theorem 1.5 asserts that for a simple graph $G$ on $n$ vertices, $\sum_{e \in E(G)} \frac{k(e)}{k(e)-1} \le \frac{n^2}{2}$ with equality if and only if $G$ is a regular Turán graph ($G \cong T(n, r)$ with $r \mid n$, where the paper takes $r \ge 1$). When $r = 1$ and $n \ge 1$, the edgeless graph $T(n, 1) = \overline{K_n}$ has $r = 1 \mid n$ equal-sized classes of size $n$ and is therefore a regular Turán graph under the paper's convention, yet $E(G) = \emptyset$, so $\sum_{e \in E(G)} \frac{k(e)}{k(e)-1} = 0 < \frac{n^2}{2}$.
   - **Lean counterexample**: [`bradac_malec_tompkins_counterexample_fin2`](Papers/arxiv_2504_02806/EdgeLocalization.lean#L1221-L1229) verifies on the 2-vertex edgeless graph `(⊥ : SimpleGraph (Fin 2))` (`T(2, 1)`) that `IsRegularTuranGraph (⊥ : SimpleGraph (Fin 2))` holds while the edge-localized sum equals `0 ≠ 2 = 2^2 / 2`.
   - **Formalization repair**: [`bradac_malec_tompkins_eq_iff`](Papers/arxiv_2504_02806/EdgeLocalization.lean#L1150-L1156) and [`bradac_malec_tompkins_theorem`](Papers/arxiv_2504_02806/EdgeLocalization.lean#L1208-L1217) establish the sharp equivalence `IsRegularTuranGraph G ∧ (Fintype.card V = 0 ∨ ¬ IsEmpty G.edgeSet)` (equivalently `n = 0 ∨ r ≥ 2` in [`bradac_malec_tompkins_eq_iff_exists`](Papers/arxiv_2504_02806/EdgeLocalization.lean#L1160-L1204)). All remaining theorems in `arXiv:2504.02806` (including the main vertex-localized Turán theorem, Theorem 2.1, and the weak vertex-localized Turán theorem, Theorem 2.6) hold unconditionally as stated.

## Source & Attribution

- **Title**: *Vertex-Based Localization of Turán's Theorem*
- **Author(s)**: Rajat Adak, L. Sunil Chandran
- **Copyright**: Copyright © 2025 Rajat Adak, L. Sunil Chandran (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02806 (`arXiv:2504.02806v3`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, remark, and extremal characterization compiled in `main.tex` (`arXiv:2504.02806`) is formalized and proved in `Papers.arxiv_2504_02806` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatic pillars:

* **Canonical carriers**: Finite simple graphs are modeled on Mathlib's `SimpleGraph`, `SimpleGraph.turanGraph`, `SimpleGraph.turanNumber`, `SimpleGraph.CliqueFree`, `SimpleGraph.cliqueNum`, `SimpleGraph.pathGraph`, `SimpleGraph.sum`, and `SimpleGraph.induce`, reusing the real-valued Turán edge bounds from `PaperLib.Combinatorics.ExtremalGraphTheory.TuranStability`.
* **Statement discrepancy in Theorem 1.5**: The Bradač–Malec–Tompkins equality characterization (`bradac_malec_tompkins_theorem`) is proved with the sharp boundary condition `Fintype.card V = 0 ∨ ¬ IsEmpty G.edgeSet` (equivalently `r ≥ 2` when `n > 0`), since edgeless regular Turán graphs $T(n, 1)$ (`n ≥ 1`) have empty edge sum `0 < n^2 / 2`. See `## Formalization Notes` for the compiling `Fin 2` counterexample.

## Section-to-Module Map

| Paper section / result | Lean module (`Papers/arxiv_2504_02806/`) | Summary of formalized content |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1, Remark 1.2, Eq. (3), Theorem 1.3, Theorem 1.4) | [`TuranBounds.lean`](Papers/arxiv_2504_02806/TuranBounds.lean) | Classical, floor, and weak Turán theorems, `IsFloorTuranPair`, `IsFloorTuranGraph` (`𝒮`), `IsRegularTuranGraph`, and equipartition criteria. |
| Section 1.1 (Theorem 1.5; Remark 1.6) | [`EdgeLocalization.lean`](Papers/arxiv_2504_02806/EdgeLocalization.lean) | `edgeCliqueWeight`, Bradač–Malec–Tompkins theorem (`bradac_malec_tompkins_theorem`) and `Fin 2` boundary counterexample (Theorem 1.5), and recovery of the weak Turán bound (Remark 1.6). |
| Section 2, Fig. 1 & Section 2.2.2.2 ("The if part") (`c(v)`, `X`, `Y`) | [`VertexCliqueWeight.lean`](Papers/arxiv_2504_02806/VertexCliqueWeight.lean) | `vertexCliqueWeight`, `paragliderGraph` (`X = \overline{P_2 \cup P_3}`), `pathThreeComplGraph` (`Y = \overline{P_3}`), and sufficiency `if_extremal`. |
| Section 2.2.1 & Section 2.2.2.1 setup (Eqs. (13)–(18)) | [`LocalizedInequality.lean`](Papers/arxiv_2504_02806/LocalizedInequality.lean) | Clique-complement edge partition, inductive inequality `vertex_localized_turan_le`, and necessary extremal bounds. |
| Section 2.2.2.1 (Remark 2.2, Claim 2.3, Claim 2.4, Claim 2.5, Case 1.2 gluing) | [`ExtremalStructure.lean`](Papers/arxiv_2504_02806/ExtremalStructure.lean) | Complete-graph remark, Turán membership, connectivity, weight dichotomy, and Turán-extension gluing lemmas. |
| Section 2.2.2.1, Cases 2 & 3 (`G' ≅ X`, `G' ≅ Y`) | [`CasesTwoThree.lean`](Papers/arxiv_2504_02806/CasesTwoThree.lean) | Elimination of induced `paragliderGraph` and `pathThreeComplGraph` complements. |
| Section 2.2.2.1, Case 1 (Subcase 1.1–Subsubcase 1.2.3) | [`TuranExtensionCase.lean`](Papers/arxiv_2504_02806/TuranExtensionCase.lean) | Case analysis when `G \ V(C)` lies in `IsFloorTuranGraph`, yielding `X`, `Y`, or membership in `IsFloorTuranGraph`. |
| Section 2.3 (Theorem 2.6, Eqs. (30)–(31)) | [`WeakLocalization.lean`](Papers/arxiv_2504_02806/WeakLocalization.lean) | Unfloored vertex-localized Turán theorem characterized by `IsRegularTuranGraph` and recovery of Theorem 1.4. |
| Section 1, Section 2, & Section 2.1 (Theorem 2.1, Eq. (4)) | [`MainTheorem.lean`](Papers/arxiv_2504_02806/MainTheorem.lean) | Strict class containments, main theorem `vertex_localized_turan_theorem`, Section 2.1 recovery of Theorem 1.3, and non-vacuity checks. |
| Umbrella export | [`../arxiv_2504_02806.lean`](Papers/arxiv_2504_02806/) | Exports all submodules of `Papers.arxiv_2504_02806`. |
| Statement discrepancy notes | `## Formalization Notes` | Documents the Theorem 1.5 `r = 1` edgeless boundary discrepancy and counterexample. |
