# Formalization of `arXiv:2506.04926`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the Extended Burrows-Wheeler Transform* (`arXiv:2506.04926v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` and no `megatheorem` axioms.

## Source & Attribution

- **Title**: *Decomposing Words for Enhanced Compression: Exploring the Number of Runs in the Extended Burrows-Wheeler Transform*
- **Author(s)**: Florian Ingels, Anaïs Denis, Bastien Cazaux
- **Copyright**: Copyright © 2025 Florian Ingels, Anaïs Denis, Bastien Cazaux (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.04926 (`arXiv:2506.04926v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all definitions, propositions, lemmas, theorems, corollaries, examples, and appendix results in the source preprint (`arXiv:2506.04926v1`, `main.tex`) under `namespace Papers.arxiv_2506_04926`:

- **Section 2 (`Defs.lean`, `EBWTInversion.lean`)**: run count $\texttt{runs}(w)$, primitivity and Lyndon–Schützenberger characterization, the $\prec_\omega$ order on words, the extended Burrows–Wheeler transform $\texttt{ebwt}(W)$ and run measure $\rho(W)$, agreement with `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` on singletons, $k$-restricted decompositions $\mathcal{D}_k(w)$, Example 1, Proposition 1 (LF-mapping and cyclic-shift inversion), and canonical eBWT inversion `invertEBWT`.
- **Section 3 (`DecompCount.lean`)**: generalized Fibonacci numbers $G_n^c$, Harris–Styles binomial-sum identity, Proposition 2 ($|\mathcal{D}_k(w)| = G_{n-(k+1)}^{k+1}$), the Section 3 root lemma ($X^c - X^{c-1} - 1$ has a complex root with $|r| > 1$), strict dominance and simplicity of the unique positive real root, Lagrange-interpolation closed form, and Theorem 1 ($|\mathcal{D}_k(w)| \sim |P(n)| r^n$).
- **Section 4 (`BestDecomp.lean`)**: Proposition 3 (removing one occurrence from a multiset), Corollaries 1–3 (deduplication, subset monotonicity, and equal-length bound), Lemma 2 (exact eBWT of $\Sigma^p$ and repaired run formula $\rho(\Sigma^p) = \sigma^p - 1$), Proposition 4 (Euclidean partition bound), and Theorem 2 ($\min_{W \in \mathcal{D}_k(w)} \rho(W) \le \sigma^{k+1} + 4k + 2$).
- **Section 5 & Appendices A–B (`AntecedentsBA.lean`)**: explicit LF/FL analysis of $(ba)^n$, Lemma 3 / Appendix B (invertibility and explicit inverse of $2S - I$ via `Matrix.rowCirculant`), cycle-length obstructions via $(2S - I)\mathbf{i} = (nI + S)\mathbf{t}$, Theorem 4 (infinitely many $n \ge 1$ with $\min_{w \in W(n)} |w| > k$), Theorem 3 (unbounded worst-to-best ratio $\max \rho / \min \rho$), and Appendix A (counterexamples and repaired modulus-$2n+1$ characterization of BWT antecedents of $(ba)^n$).

## Modules

- `Papers/arxiv_2506_04926.lean` — root re-export module (`Papers.arxiv_2506_04926`).
- `Papers/arxiv_2506_04926/Defs.lean` — core word, $\prec_\omega$, eBWT, and $k$-restricted decomposition definitions and Example 1.
- `Papers/arxiv_2506_04926/EBWTInversion.lean` — LF/FL permutations, Proposition 1, `invertEBWT`, and cycle-length uniqueness.
- `Papers/arxiv_2506_04926/DecompCount.lean` — Proposition 2, unnumbered Section 3 lemma, and Theorem 1.
- `Papers/arxiv_2506_04926/BestDecomp.lean` — Proposition 3, Corollaries 1–3, Lemma 2, Proposition 4, and Theorem 2.
- `Papers/arxiv_2506_04926/AntecedentsBA.lean` — Lemma 3 (Appendix B), Theorem 4, Theorem 3, and repaired Proposition 5 (`prop:mantaci`, Appendix A).

## Formalized Results

All declarations live in `namespace Papers.arxiv_2506_04926`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Example 1 (`exple:inverting_ebwt`, L116–118) | `example_inverting_ebwt` | `Defs.lean` |
| Proposition 1 (`prop:inverting_ebwt`, L122–127) | `prop_inverting_ebwt`, `prop_inverting_ebwt_one`, `prop_inverting_ebwt_two` | `EBWTInversion.lean` |
| Problem 1 (`problem`, L228–230) | `kRestrictedDecomps`, `minRho`, `exists_eq_minRho` | `Defs.lean` |
| Theorem 1 (`thm:cardinal`, L237–239) | `thm_cardinal` | `DecompCount.lean` |
| Theorem 2 (`thm:best`, L245–247) | `thm_best` | `BestDecomp.lean` |
| Theorem 3 (`thm:ratio`, L254–256) | `thm_ratio` | `AntecedentsBA.lean` |
| Proposition 2 (`prop:compositions_cardinal`, L284–286) | `prop_compositions_cardinal`, `unordered_kRestrictedDecomps_counterexample` | `DecompCount.lean` |
| Unnumbered Lemma (L293–295) | `exists_complex_root_norm_gt_one` | `DecompCount.lean` |
| Proposition 3 (`prop:remove_one_occurrence`, L314–320) | `prop_remove_one_occurrence` | `BestDecomp.lean` |
| Corollary 1 (`corollary:remove_duplicates`, L330–332) | `corollary_remove_duplicates` | `BestDecomp.lean` |
| Corollary 2 (`corollary:inclusion`, L337–339) | `corollary_inclusion` | `BestDecomp.lean` |
| Lemma 2 (`lemma:all_strings`, L348–350) | `lemma_all_strings_ebwt`, `lemma_all_strings_rho`, `lemma_all_strings_runs_counterexample` | `BestDecomp.lean` |
| Corollary 3 (`cor:multiset_equal_size`, L358–360) | `cor_multiset_equal_size` | `BestDecomp.lean` |
| Proposition 4 (`prop:linear_euclidean_partition`, L367–374) | `prop_linear_euclidean_partition`, `euclideanPartition_mem_kRestrictedDecomps` | `BestDecomp.lean` |
| Theorem 4 (`thm:infinite_n`, L387–389) | `thm_infinite_n`, `forall_length_gt_of_prod_dvd` | `AntecedentsBA.lean` |
| Lemma 3 (`lemma:matrix_invertible`, L517–520, Appendix B) | `lemma_matrix_invertible` | `AntecedentsBA.lean` |
| Proposition 5 (`prop:mantaci`, Appendix A, L558–560) | `prop_mantaci_repaired`, `prop_mantaci_counterexample_one`, `prop_mantaci_counterexample_four` | `AntecedentsBA.lean` |

## Upstream Reuse

This formalization directly builds on existing upstream declarations:

- **`CslibFrontier.Algorithms.Lean.BurrowsWheeler.Basic`**: `Cslib.Algorithms.Lean.BurrowsWheeler.bwtLast` (verified equal to `ebwt {w}` in `ebwt_singleton` and used directly in `prop_mantaci_repaired` and its counterexamples) and `Cslib.Algorithms.Lean.BurrowsWheeler.lfMap` (used directly in `prop_inverting_ebwt` and `lfPerm`).
- **`CslibFrontier.Foundations.Data.List.{FilterMap,Lex,SortedCount}`**: lexicographic list-order and sorted-count lemmas (`List.Pairwise.filter_key_eq`, `List.Pairwise.count_take_countP_lt_add`, `List.append_lt_append_of_lt_of_length_eq`).
- **`PaperLib.LinearAlgebra.Matrix.CirculantSpectral` & `CirculantPrimeDivisibility`**: `Matrix.rowCirculant`, `Matrix.rowCirculant_mul_comm`, `Nat.GeneratesUnitsMod`, and `Nat.generatesUnitsMod_iff_orderOf_eq_totient`.
- **`TauCeti.RingTheory.Polynomial.Roots`**: `Polynomial.nodup_roots_of_forall_derivative_eval_ne_zero`.
- **`Mathlib`**: `Lagrange.interpolate`, `Asymptotics.IsEquivalent`, `Multiset.sort`, `Function.minimalPeriod`, `ZMod.unitOfCoprime`, `Nat.totient_eq_iff_prime`, and `Matrix.inv_eq_right_inv`.

## Formalization Notes

Three minor discrepancies in the source preprint (`arXiv:2506.04926v1`, `main.tex`) were identified and resolved with formal witnesses and sharp repairs:

1. **Lemma 2 run count (`lemma:all_strings`, `main.tex:348-350`, `arXiv:2506.04926v1`)**: Section 2 (`main.tex:92`) defines $\texttt{runs}(w) = \sum_{i=1}^{n-1} \mathbf{1}_{a_i \neq a_{i+1}}$ (counting transitions between adjacent unequal characters, consistent with $\rho(W(n)) = 2n - 1$ at `main.tex:383` and $\rho(W) = |w| - 1$ at `main.tex:261`). Under this definition, $\texttt{ebwt}(\Sigma^p) = (a_1^p \cdots a_\sigma^p)^{\sigma^{p-1}}$ (`Papers.arxiv_2506_04926.lemma_all_strings_ebwt`) has $\sigma^p$ maximal constant blocks and hence $\sigma^p - 1$ adjacent transitions, rather than $\sigma^p$. For $\sigma = 2, p = 1$, `Papers.arxiv_2506_04926.lemma_all_strings_runs_counterexample` proves $\rho(\Sigma^1) = 1 \neq 2^1$. The sharp identity $\rho(\Sigma^p) = \sigma^p - 1$ is proved in `Papers.arxiv_2506_04926.lemma_all_strings_rho`; since $\sigma^p - 1 \le \sigma^p$, all downstream results (`cor_multiset_equal_size`, `prop_linear_euclidean_partition`, `thm_best`, and `thm_ratio`) hold verbatim.
2. **Appendix A modulus (Proposition 5, `prop:mantaci`, `main.tex:558-560`, `arXiv:2506.04926v1`)**: The statement in `main.tex:558-560` asserts that $(ba)^n$ admits a BWT antecedent if and only if $n + 1$ is an odd prime and $2$ generates $\mathbb{Z}_{n+1}^*$. Because $(ba)^n$ has length $2n$, the 1-indexed FL-mapping acts as multiplication by $2$ modulo $2n + 1$ rather than $n + 1$ (matching Mantaci et al., 2017, Proposition 4.3 applied to length $2n$). Both directions of the literal modulus-$n+1$ biconditional fail:
   - `Papers.arxiv_2506_04926.prop_mantaci_counterexample_one` ($n = 1$): $(ba)^1 = \texttt{bwt}(ab)$ admits a BWT antecedent even though $n + 1 = 2$ is even.
   - `Papers.arxiv_2506_04926.prop_mantaci_counterexample_four` ($n = 4$): $n + 1 = 5$ is an odd prime with primitive root $2$, yet $(ba)^4$ admits no single-word BWT antecedent because $2 \cdot 4 + 1 = 9$ is composite.
   The repaired characterization modulo $2n + 1$ is proved for all $n \ge 1$ in `Papers.arxiv_2506_04926.prop_mantaci_repaired`.
3. **Ordered vs. unordered decompositions (`main.tex:218` vs. `main.tex:272-286`, `arXiv:2506.04926v1`)**: While `main.tex:218` introduces decompositions using multiset notation $\{\!\{w_1, \dots, w_m\}\!\}$, the enumeration in Section 3 (`main.tex:272-274`) explicitly identifies each $W \in \mathcal{D}_k(w)$ with the ordered composition $(|w_1|, \dots, |w_p|)$ of factor lengths. If distinct ordered factorizations producing the same unordered multiset of factors were collapsed, Proposition 2 (`prop:compositions_cardinal`) would fail: `Papers.arxiv_2506_04926.unordered_kRestrictedDecomps_counterexample` proves that for $w = ababab$ ($n = 6$) and $k = 1$, there are $4$ distinct unordered factor multisets rather than $G_4^2 = 5$ (since $[ab, abab]$ and $[abab, ab]$ share the same multiset). Formalizing `kRestrictedDecomps` as ordered factor lists matching `main.tex:272-274` makes Proposition 2 and Theorem 1 hold verbatim while leaving $\min_{W \in \mathcal{D}_k(w)} \rho(W)$ and $\max_{W \in \mathcal{D}_k(w)} \rho(W)$ in Theorems 2 and 3 unchanged.
