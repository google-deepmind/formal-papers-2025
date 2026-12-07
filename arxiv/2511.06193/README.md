# Formalization of `arXiv:2511.06193v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tim L. Alderson, *"When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's Result"* (`arXiv:2511.06193v1`, submitted 2025-11-09; `Barlotti_bounds_higher_dimensions_arXiv.tex`).

## Source & Attribution

- **Title**: *When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's Result*
- **Author(s)**: Tim L. Alderson
- **Copyright**: Copyright © 2025 Tim L. Alderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.06193 (`arXiv:2511.06193v1`); DOI: https://doi.org/10.1007/s10623-026-01807-z; *Des. Codes Cryptogr.* 94, 74 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and inline [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, equations, lemmas, and corollaries compiled in `Barlotti_bounds_higher_dimensions_arXiv.tex` are formalized inside `namespace Papers.arxiv_2511_06193` on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Axioms**: Every theorem in `Papers/arxiv_2511_06193/`—including Lemma 1 item (1) (`Papers.arxiv_2511_06193.lem_barlotti_3d_one`) via the Ball–Blokhuis–Mazzocca (1997) theorem in `PaperLib.Combinatorics.Design.ProjectiveArc.BallBlokhuisMazzocca`, Barlotti's divisibility and unique extension theorems (Lemmas 1(2) and 2), Denniston's construction (Lemma 1(3)), Lemma 3, Lemma 4, repaired Corollary 1, Caffiero–Barlotti–Thas nonexistence for `4 ≤ k`, and Corollaries 2–4—is proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Statement clarifications and errata**: See [Formalization Notes](#formalization-notes) for the index typo in Corollary 1 (`m^s(3, q)` vs `m^s(k, q)`) and the omitted `k ≥ 3` (plus `k < n` dual well-definedness) conditions in Corollary 2, together with compiling counterexamples (`counterexample_cor_one_literal_typo` over $\mathbb{F}_8$ and `counterexample_cor_long_is_projective_dim_two` over $\mathbb{F}_2$) and repaired theorems.

## Module Structure

### `Papers/arxiv_2511_06193`

- [PlanarAndLongArcs.lean](Papers/arxiv_2511_06193/PlanarAndLongArcs.lean): Quotient flat order isomorphism and incidence (`quotientSubspaceOrderIso`), Equation (1) (`eq_one_maximal_multiArc_bound`, `eq_one_maximal_arc_bound`), complete-arc existence (`exists_complete_arc_and_le_maxProjectiveArcSize`), Lemma 1 (`lem_barlotti_3d_one`, `lem_barlotti_3d_two`, `lem_barlotti_3d_three`, `lem_barlotti_3d_not_dvd`), Lemma 2 (`lem_barlotti_extension_dim_three`), Lemma 3 (`lem_long_implies_projective_and_cap`, `evalSubspace_le_finrank_of_isProjectiveMultiArc_of_gt`, `finrank_span_eq_ncard_of_subset_of_isProjectiveArc_of_gt`, `isProjectiveArc_quotient_of_gt`), and the $\mathbb{F}_3$ threshold sharpness witness (`exists_non_cap_arc_at_threshold_zmod_three`).
- [HigherDimExtension.lean](Papers/arxiv_2511_06193/HigherDimExtension.lean): Quotient-pencil tangent uniqueness and secant existence (`exists_unique_tangent_of_subset_of_isProjectiveArc`, `exists_secant_containing_subset_of_isProjectiveArc`), Caffiero–Barlotti–Thas maximal-arc nonexistence for `4 ≤ k` (`not_isMaximalProjectiveArc_of_four_le`), inductive secant-avoiding unique extension (`exists_unique_secant_avoiding_extension`), Lemma 4 (`lem_main_result`), repaired Corollary 1 (`cor_barlotti_bound_on_maxProjectiveArcSize`) and `4 ≤ k` bound (`maxProjectiveArcSize_le_near_maximal_pred_of_four_le`), the $\mathbb{F}_8$ counterexample (`counterexample_cor_one_literal_typo`), and an intended-domain `(27, 4)`-arc witness in $\mathrm{PG}(2, 8)$ (`exists_intended_domain_arc_gf8`).
- [LinearCodes.lean](Papers/arxiv_2511_06193/LinearCodes.lean): Non-degenerate `[n, k, d]_q` linear codes (`IsNondegenerateCode`, `IsLinearCodeOf`), Definition 1 projective systems and generator-matrix correspondence (`IsProjectiveCodeMultiset`, `IsProjectivePointMultiset`, `exists_generatorMatrix_isProjectiveCodeMultiset`), Equation (2) for `d^\perp` (`dualMinDist_toLinearCode_eq_sInf`), Singleton defect and `A^sMDS` codes (`singletonDefect`, `IsAMDSCode`, `IsAMDSMultiset`, `IsLengthMaximalAMDSCode`, `IsLengthMaximalAMDSMultiset`), Corollary 2 (`cor_long_is_projective_multiset`, `cor_long_is_projective_code`) and its `k = 2` counterexample (`counterexample_cor_long_is_projective_dim_two`), Corollary 3 (`cor_length_maximal_bound_code`, `cor_length_maximal_bound_multiset`), Corollary 4 (`cor_unique_extension_amds_multiset`, `cor_unique_extension_amds_code`), and a `[27, 3, 23]_8` `A^2MDS` witness (`exists_intended_domain_amds_extension_gf8`).

### Shared Infrastructure (`PaperLib.Combinatorics.Design.ProjectiveArc.*`)

- `PaperLib.Combinatorics.Design.ProjectiveArc.Basic`: Hyperplanes, `(n, r)`-arcs and multi-arcs, secant/tangent/external classification, completeness, `maxProjectiveArcSize`, quotient-pencil counting, and the universal maximal-arc bound.
- `PaperLib.Combinatorics.Design.ProjectiveArc.Quotient`: Dual-annihilator hyperplane counts, linear-equivalence transport, codimension-`2` pencil correspondence, and quotient-arc projections.
- `PaperLib.Combinatorics.Design.ProjectiveArc.PlanarIncidence`: Planar incidence, hyperplane moments, tangent uniqueness, `{0, s + 1, s + 2}` line trichotomy, and external-line moments.
- `PaperLib.Combinatorics.Design.ProjectiveArc.Barlotti`: Barlotti's (1956) divisibility `(s + 2) ∣ q` and unique extension theorems in $\mathrm{PG}(2, q)$.
- `PaperLib.Combinatorics.Design.ProjectiveArc.Denniston`: Denniston's (1969) maximal planar arcs in characteristic $2$.
- `PaperLib.Combinatorics.Design.ProjectiveArc.BallBlokhuisMazzocca`: Bose's theorem (`s = 0`), prime-field and boundary cases, the Ball–Blokhuis–Mazzocca (1997) theorem (proved under standard Lean axioms), and the power-of-two classification.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --root Papers
```

## Formalization Notes

This section records literal statement discrepancies identified during the formalization of Tim L. Alderson, *"When Arcs Extend Uniquely: A Higher-Dimensional Generalization of Barlotti's Result"* (`arXiv:2511.06193v1`, `Barlotti_bounds_higher_dimensions_arXiv.tex`).

### 1. Index Typo in Corollary 1 (`cor: Barlotti bound on m^s(k,q)`)

- **Compiled location**: `Barlotti_bounds_higher_dimensions_arXiv.tex:175–180`, Corollary 1 (TeX label `cor: Barlotti bound on m^s(k,q)`).
- **Literal source statement**:
  > If $0 < s < q - 2$, $(s + 2) \mid q$, $k \ge 3$ and $m^s(3, q) \ge (s + 1)(q + 1) + k - 3$, then $m^s(k, q) = (s + 1)(q + 1) + k - 2$.
- **Discrepancy**: The antecedent writes $m^s(3, q)$ instead of $m^s(k, q)$. Since $m^s(3, q) \le (s + 1)(q + 1) + 1$ by Equation (1), for $k = 4$ the planar threshold $m^s(3, q) \ge (s + 1)(q + 1) + 1$ can hold whenever a planar maximal arc exists (for example, by Denniston's construction in characteristic $2$), while in higher dimensions $k \ge 4$ no maximal arc of defect $0 < s < q - 2$ exists by the Caffiero–Barlotti–Thas theorem.
- **Compiling counterexample**: `Papers.arxiv_2511_06193.counterexample_cor_one_literal_typo` in `Papers/arxiv_2511_06193/HigherDimExtension.lean` (proved under standard Lean axioms) exhibits $F = \mathbb{F}_8$ (`GaloisField 2 3`, $q = 8$), $k = 4$, and $s = 2$:
  - all standing conditions hold ($k = 4 \ge 3$, $0 < 2 < 8 - 2$, $(2 + 2) \mid 8$),
  - $m^2(3, 8) = 28 \ge (2 + 1)(8 + 1) + 4 - 3 = 28$,
  - yet $m^2(4, 8) \le 27 \ne 29 = (2 + 1)(8 + 1) + 4 - 2$ (via `Papers.arxiv_2511_06193.maxProjectiveArcSize_le_near_maximal_pred_of_four_le`, since $(2 + 1)(8 + 1) + 4 - 4 = 27$).
- **Repaired formalization**: `Papers.arxiv_2511_06193.cor_barlotti_bound_on_maxProjectiveArcSize` (`Papers/arxiv_2511_06193/HigherDimExtension.lean`) proves the intended statement with `(s + 1) * (Nat.card F + 1) + k - 3 ≤ maxProjectiveArcSize F k s` in place of `maxProjectiveArcSize F 3 s`.

### 2. Omitted Dimension Hypothesis `k ≥ 3` and Dual Guard `k < n` in Corollary 2 (`cor: long is projective`)

- **Compiled location**: `Barlotti_bounds_higher_dimensions_arXiv.tex:234–239`, Corollary 2 (TeX label `cor: long is projective`).
- **Literal source statement**:
  > Let $\mathcal{G}$ be an A$^s$MDS $[n, k, d]_q$ code. If $n > s(q + 1) + k - 1$, then $d^\perp \ge k$, and in particular $\mathcal{G}$ is projective.
- **Discrepancy**:
  1. Line 234 introduces Corollary 2 as a coding-theoretic restatement of Lemma 3 (TeX label `lem: long implies projective and cap`, line 133), which explicitly assumes $k \ge 3$ (as do Corollary 3 at line 244 and Corollary 4 at line 258), but the Corollary 2 statement itself omits $k \ge 3$. Without $k \ge 3$, the conclusion that $\mathcal{G}$ is projective fails already at $k = 2$ (and at $k = 1$, e.g. the binary repetition code $[3, 1, 3]_2$).
  2. When $s = 0$ and $n = k$ (the trivial $[k, k, 1]_q$ MDS code), the length hypothesis $n > s(q + 1) + k - 1 = k - 1$ holds, yet the dual code $C^\perp = \{0\}$ has dimension $n - k = 0$ and contains no nonzero codewords, so $d^\perp$ is undefined (in Mathlib/TauCeti, `hammingMinDist` of `⊥` is `0`). Whenever $s \ge 1$ (and $q \ge 2$), $n > s(q + 1) + k - 1$ automatically implies $k < n$.
- **Compiling counterexample**: `Papers.arxiv_2511_06193.counterexample_cor_long_is_projective_dim_two` in `Papers/arxiv_2511_06193/LinearCodes.lean` (proved under standard Lean axioms) exhibits a binary $[5, 2, 3]_2$ A$^1$MDS projective system $\mathcal{G}$ in $\mathrm{PG}(1, 2)$ ($k = 2$, $q = 2$, $s = 1$, $n = 5$) satisfying $n = 5 > 1 \cdot (2 + 1) + 2 - 1 = 4$ and $d^\perp \ge 2 = k$, yet containing points of multiplicity $2$ (not projective).
- **Repaired formalization**: `Papers.arxiv_2511_06193.cor_long_is_projective_multiset` and `Papers.arxiv_2511_06193.cor_long_is_projective_code` (`Papers/arxiv_2511_06193/LinearCodes.lean`) include the intended hypothesis `hk : 3 ≤ k` from Lemma 3, establish `< k`-column linear independence and projectivity unconditionally, and guard the dual minimum distance bound `C^\perp ≠ ⊥ ∧ k ≤ d^\perp` by the well-definedness condition `k < n`.
