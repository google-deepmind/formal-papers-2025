# Musical Chords by the Numbers (`arXiv:2505.13411v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthias Beck and Emily Clader, *"Musical Chords by the Numbers"* (`arXiv:2505.13411v2`, `math.HO`, September 2025).

## Overview and Scope

All mathematical definitions, structural theorems, scale characterizations, dihedral and pairwise circular interval-multiset equivalence classifications, self-contained table computations (Tables 1–7, Table 9, and the `symm harm` row of Table 8), and comparison arguments in `arXiv:2505.13411v2` (`chords.tex`) are formalized unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with all declarations inside `namespace Papers.arxiv_2505_13411`:

- **Just scales and symmetric harmonicity** (`Basic.lean`): rational just scales on $\mathbb{Z}_N$, reduced numerator-denominator products, interval symmetric harmonicity $h_n = \min(a_n b_n, a_{-n} b_{-n})$ (Definition 1), ordered triad and 4-chord spaces $T$, $T_0$, and $T_0^{(4)}$, and chord symmetric harmonicity (Definition 2).
- **Tuning systems and scale characterizations** (`Scales.lean`): proof that $2^{1/12} \notin \mathbb{Q}$ (so equal temperament cannot be realized by rational ratios), unique characterization of Kepler's just scale by the $4:5:6$ major triads, octave symmetry, and tritone product (Footnote 3), proof that the continued fraction scale approximates equal temperament within $1\%$ on every semitone step, and exact symmetric interval harmonicity tables for Scales A–E (Tables 2 and 5).
- **Symmetries and dihedral equivalence** (`Equivalence.lean`): exact cardinalities $|T| = \binom{12}{3} = 220$ and $|T_0| = \binom{11}{2} = 55$, translation-normalization fiber decomposition, invariance of symmetric harmonicity under translation, cyclic inversion (illustrated on F-major), reflection (C-major vs. C-minor), and multiset equality of circular interval distances, full $D_{12}$ equivalence on $T_0$, and classification into 12 canonical equivalence classes with orbit-size decomposition $7 \times 6 + 4 \times 3 + 1 \times 1 = 55$.
- **Triad symmetric harmonicity rankings** (`TriadTables.lean`): exact symmetric harmonicity values and standard competition rankings across the 12 triad equivalence classes for Scales A–E (Tables 3 and 6), top-4 winners $(3,7), (2,7), (2,5), (4,8)$ in Scales A, C, and D, and universal top-3 agreement $\{(2,5), (2,7), (3,7)\}$ across all five scales.
- **Comparisons with Brefeld and Stolzenburg** (`Comparison.lean`): formalization of Brefeld's consonance measure and Stolzenburg's harmonicity, proofs that neither is invariant under inversion (root position, first inversion, and second inversion of F-major) and that Stolzenburg's harmonicity is not invariant under translation (C-major `(0, 4, 7)` vs. E$\flat$-major `(3, 7, 10)`, alongside the paper's E$\flat$-minor `(3, 6, 10)` evaluation; see `## Formalization Notes`), exact class-averaged Stolzenburg rankings across Scales A–E (Table 7, including formal resolution of two printed rank transpositions; see `## Formalization Notes`), and base-normalized Stolzenburg harmonicity (Table 8 formula and sample values).
- **4-Chords (Tetrads)** (`Tetrads.lean`): cardinality $|T_0^{(4)}| = \binom{11}{3} = 165$, invariance of symmetric harmonicity under $D_{12}$ and equal multisets of pairwise circular intervals (including the Z-related pair `{0, 1, 4, 6}` and `{0, 1, 3, 7}`), agreement of Scales A, C, and D on tritone-free 4-chords, complete classification of all seven 4-chord equivalence classes with symmetric harmonicity below $10^8$ (Table 9), and evaluations on minor seventh, major sixth, major seventh, and dominant seventh chords.

In Table 8 (`tab:empirical`), the empirical human-subject ratings from Johnson-Laird, Kang, and Leong (`empirical` row, cited in Section 6) are non-mathematical experimental measurements outside the scope of formal proof. The `symm harm` comparison row (continued-fraction symmetric harmonicity rankings) is fully formalized (`continuedFractionScale_tableTriad_ranks` in `TriadTables.lean`). For the `avg harm` row (base-normalized average Stolzenburg harmonicity in the continued fraction scale), the formal definition `stolzenburgBaseNormHarmonicity` and representative evaluations (`keplerScale_baseNorm_values`, `continuedFractionScale_baseNorm_values`) are formalized in `Comparison.lean`, whereas the full 12-class `avg harm` ranking row depends on the unlisted external subset of chord voicings included in Johnson-Laird, Kang, and Leong's Experiment 1 and is therefore not formalized.

## Module Map

- [`Papers/arxiv_2505_13411/`](Papers/arxiv_2505_13411/): Lean 4 modules formalizing `arXiv:2505.13411v2`.
- [`Papers/arxiv_2505_13411/Basic.lean`](Papers/arxiv_2505_13411/Basic.lean): `JustScale`, `reducedProd`, `symmIntervalHarmonicity`, `Triad`, `NormalizedTriad`, `NormalizedTetrad`, and `chordSymmetricHarmonicity`.
- [`Papers/arxiv_2505_13411/Scales.lean`](Papers/arxiv_2505_13411/Scales.lean): equal-temperament irrationality, Kepler scale characterization, continued-fraction $1\%$ bound, and Scales A–E interval harmonicities.
- [`Papers/arxiv_2505_13411/Equivalence.lean`](Papers/arxiv_2505_13411/Equivalence.lean): $|T| = 220$, $|T_0| = 55$, translation/inversion/reflection invariance, $D_{12}$ equivalence, and the 12 canonical triad classes.
- [`Papers/arxiv_2505_13411/TriadTables.lean`](Papers/arxiv_2505_13411/TriadTables.lean): exact triad harmonicities and competition rankings across Scales A–E (Tables 3 and 6).
- [`Papers/arxiv_2505_13411/Comparison.lean`](Papers/arxiv_2505_13411/Comparison.lean): Brefeld's consonance measure, Stolzenburg's harmonicity, class-averaged Stolzenburg rankings (Table 7), and base-normalized Stolzenburg harmonicity (Table 8 formula and sample values).
- [`Papers/arxiv_2505_13411/Tetrads.lean`](Papers/arxiv_2505_13411/Tetrads.lean): 4-chord space $T_0^{(4)}$, pairwise circular interval-multiset equivalence (with $D_{12}$ and the Z-related pair `{0, 1, 4, 6}` / `{0, 1, 3, 7}`), classification of all seven classes below $10^8$ (Table 9), and seventh/sixth chord evaluations.
- `## Formalization Notes`: local repairs and source discrepancies in `arXiv:2505.13411v2` with formal counterexamples and witnesses.

## Formalization Notes

Source file: `chords.tex` (`arXiv:2505.13411v2`).

1. **Table 7, Row A (`chords.tex:634`) — Adjacent rank transposition between `(1, 6)` and `(2, 6)` in Kepler's just scale**:
   - **Compiled claim**: Row `A` prints competition rank `7` under column `(1, 6)` and competition rank `6` under column `(2, 6)` (`[5, 10, 4, 8, 7, 12, 1, 6, 3, 9, 11, 2]`).
   - **Counterexample**: Under the paper's definition of average Stolzenburg harmonicity across all 24 representatives in $T$ of each equivalence class (`chords.tex:275–284, 614–615`) and Kepler's just scale (Table 1, `chords.tex:227–238`):
     - The equivalence class of `(1, 6)` has sum of Stolzenburg harmonicities $2648$ across its $24$ triads, giving average $2648 / 24 = 331 / 3 \approx 110.333$.
     - The equivalence class of `(2, 6)` has sum of Stolzenburg harmonicities $2658$ across its $24$ triads, giving average $2658 / 24 = 443 / 4 = 110.750$.
     Since $331 / 3 < 443 / 4$, `(1, 6)` has strictly lower average harmonicity than `(2, 6)`, so their competition ranks are `6` and `7` respectively (`[5, 10, 4, 8, 6, 12, 1, 7, 3, 9, 11, 2]`).
   - **Formalization**: Proved in `Papers/arxiv_2505_13411/Comparison.lean` via `Papers.arxiv_2505_13411.avgStolzenburg_kepler_class16_lt_class26` and `Papers.arxiv_2505_13411.keplerScale_avgStolzenburg_ranks`.

2. **Table 7, Row E (`chords.tex:642`) — Adjacent rank transposition between `(1, 3)` and `(1, 6)` in the Pythagorean scale**:
   - **Compiled claim**: Row `E` prints competition rank `6` under column `(1, 3)` and competition rank `7` under column `(1, 6)` (`[5, 6, 2, 8, 7, 10, 11, 4, 12, 3, 9, 1]`).
   - **Counterexample**: Under the paper's definition of average Stolzenburg harmonicity across all 24 representatives in $T$ of each equivalence class (`chords.tex:275–284, 614–615`) and the Pythagorean scale (Table 4, `chords.tex:518–541`):
     - The equivalence class of `(1, 6)` has sum of Stolzenburg harmonicities $280058$ across its $24$ triads, giving average $280058 / 24 = 140029 / 12 \approx 11669.083$.
     - The equivalence class of `(1, 3)` has sum of Stolzenburg harmonicities $281123$ across its $24$ triads, giving average $281123 / 24 \approx 11713.458$.
     Since $140029 / 12 < 281123 / 24$, `(1, 6)` has strictly lower average harmonicity than `(1, 3)`, so `(1, 6)` holds competition rank `6` and `(1, 3)` holds competition rank `7` (`[5, 7, 2, 8, 6, 10, 11, 4, 12, 3, 9, 1]`).
   - **Formalization**: Proved in `Papers/arxiv_2505_13411/Comparison.lean` via `Papers.arxiv_2505_13411.avgStolzenburg_pythagorean_class16_lt_class13` and `Papers.arxiv_2505_13411.pythagoreanScale_avgStolzenburg_ranks`.

3. **Section 6 (`chords.tex:612–613`) — E$\flat$-major vs. E$\flat$-minor triad in translation non-invariance**:
   - **Compiled claim**: `chords.tex:612–613` writes "the translated major triad E$\flat$-G$\flat$-B$\flat$" with relative frequencies $1/1, 75/64, 40/27$ and Stolzenburg harmonicity $\operatorname{lcm}(1, 64, 27) = 1728$.
   - **Counterexample & repair**: E$\flat$-G$\flat$-B$\flat$ `(3, 6, 10)` is E$\flat$-minor (not a translate of C-major `(0, 4, 7)`). The true $+3$ translate of C-major is the E$\flat$-major triad E$\flat$-G-B$\flat$ `(3, 7, 10)`, which in Kepler's just scale has relative frequencies $1/1, 5/4, 40/27$ and Stolzenburg harmonicity $\operatorname{lcm}(1, 4, 27) = 108 \neq 4$, cleanly isolating translation non-invariance.
   - **Formalization**: Proved in `Papers/arxiv_2505_13411/Comparison.lean` via `Papers.arxiv_2505_13411.eFlatMajorTriad_is_translate_cMajor`, `Papers.arxiv_2505_13411.keplerScale_eFlatMajor_stolzenburgHarmonicity` (`= 108`), and `Papers.arxiv_2505_13411.stolzenburg_not_translation_invariant` (`4 ≠ 108`), while preserving `(3, 6, 10)` as `eFlatMinorTriad` with `keplerScale_eFlatMinor_stolzenburgHarmonicity` (`= 1728`).

## Source & Attribution

- **Title**: *Musical Chords by the Numbers*
- **Authors**: Matthias Beck, Emily Clader
- **Copyright**: Copyright (c) 2025 Matthias Beck, Emily Clader
- **Source**: `arXiv:2505.13411v2` (`math.HO`), <https://arxiv.org/abs/2505.13411>
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: The original work and this adaptation are provided as-is without warranties of any kind (see CC BY 4.0 Section 5).
- **Adaptation Notice**: This is an AI-generated Lean 4 formalization and accompanying documentation adapted from `arXiv:2505.13411v2` (`chords.tex`), translating the paper's definitions, mathematical statements, tables, and proofs into Lean 4.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors is implied.
