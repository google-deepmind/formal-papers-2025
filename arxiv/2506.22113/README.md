# Exploring Commutative Matrix Multiplication Schemes via Flip Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Isaac Wood's *Exploring Commutative Matrix Multiplication Schemes via Flip
Graphs* (`arXiv:2506.22113v1`), proving all theoretical results unconditionally under standard Lean
axioms over arbitrary fields (including characteristic `2`).

## Source & Attribution

- **Title**: *Exploring Commutative Matrix Multiplication Schemes via Flip Graphs*
- **Author(s)**: Isaac Wood
- **Copyright**: Copyright © 2025 Isaac Wood (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22113v1 (`arXiv:2506.22113v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2506_22113` and are re-exported by
[`Papers/arxiv_2506_22113.lean`](Papers/arxiv_2506_22113/):

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2506_22113/Defs.lean`](Papers/arxiv_2506_22113/Defs.lean) | 3-tensors, matrix multiplication tensor, tensor rank, multiset schemes, non-commutative flip/reduction/plus & flip graphs (Defs 2.1, 2.3, 2.5, 2.7–2.9, 2.13–2.14); commutative quotient tensor space, commutative tensor rank, commutative schemes & adaptive flip graphs (Defs 3.2–3.3). |
| [`Papers/arxiv_2506_22113/BilinearMap.lean`](Papers/arxiv_2506_22113/BilinearMap.lean) | Bilinear isomorphism `tensorToBilinEquiv` and Strassen's rank-7 `2 × 2` scheme (Remark 2.2), algebra evaluation over associative and commutative `F`-algebras (Remark 2.6, Def 3.2), and `(l, m, n) → (l + 1, m, n)` scheme extension. |
| [`Papers/arxiv_2506_22113/NonCommFlip.lean`](Papers/arxiv_2506_22113/NonCommFlip.lean) | Connectivity of non-commutative flip graphs (Theorem 2.10) and weak/strong connectivity of adaptive flip graphs (Theorem 2.15) over every field `F` and `ZMod 2`, sharpness at `(1, 1, 1)`, and Definition 2.8 counterexamples. |
| [`Papers/arxiv_2506_22113/CommFlip.lean`](Papers/arxiv_2506_22113/CommFlip.lean) | Explicit `Sym2`-indexed basis of the commutative quotient space valid over every field `F` (including `ZMod 2`), weak/strong connectivity of the commutative adaptive flip graph (Theorem 3.5), sharpness at `(1, 1, 1)`, and Remark 3.4's four commutative flips with counterexamples. |
| [`Papers/arxiv_2506_22113/Rosowski.lean`](Papers/arxiv_2506_22113/Rosowski.lean) | Characteristic-free constructive proofs of Theorem 2.16 (Rosowski's bound) and Corollary 2.17 (transpose-improved bound) for all `m ≠ 1`, exact `m = 1` commutative rank `l * n` with `(3, 1, 3)` counterexample, and Section 4 `Ros.` table verification. |
| [`Papers/arxiv_2506_22113/Makarov.lean`](Papers/arxiv_2506_22113/Makarov.lean) | Repaired Makarov-like tensors & schemes (Definition 3.1), rank-preserving embedding into commutative schemes (Section 3.3 combination), `(l, m, n) → (l + 1, m, n)` extension, Makarov flip-graph connectivity, Definition 3.1 partition witness, and non-degenerate witnesses. |

## Paper-to-Lean Correspondence

| Paper item (`arXiv:2506.22113v1`, `main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_22113` |
| --- | --- |
| Def 2.1 (`main.tex:95-101`): $\mathcal{M}_{l,m,n}$ | `MatMulTensorSpace`, `matMulTensor`, `matMulTensor_eq_sum` |
| Rem 2.2 (`main.tex:103-120`): $\Phi$ & Strassen's scheme | `tensorToBilinEquiv`, `tensorToBilinEquiv_matMulTensor`, `strassenScheme`, `strassen_eval_eq_mul`, `tensorRank_matMulTensor_two_le` |
| Def 2.3 (`main.tex:124-126`): rank-one & $\operatorname{rk}(\mathcal{T})$ | `IsRankOne`, `tensorRank`, `tensorRank_le_iff` |
| Def 2.5 (`main.tex:132-134`): $(l,m,n)$ scheme & $T_{l,m,n}$ | `TensorScheme`, `MatMulScheme`, `TensorScheme.rank`, `standardScheme` |
| Rem 2.6 (`main.tex:136-138`): algebra evaluation | `evalMatMulTensor`, `MatMulScheme.eval_eq_mul` |
| Def 2.7 (`main.tex:142-152`): flip | `IsFlipPair`, `IsFlip`, `IsFlip.symm` |
| Def 2.8 (`main.tex:154-161`): reducible & reduction | `IsReduction`, `IsReducible`, `isReduction_of_zero_cons` (see Formalization Notes) |
| Def 2.9 (`main.tex:163-165`): $(l,m,n)$ flip graph | `flipGraph`, `matMulFlipGraph` |
| **Thm 2.10** (`main.tex:167-169`): flip graph connected | `flipGraph_connected`, `matMulFlipGraph_connected` |
| Rem 2.11 (`main.tex:173-175`): trivial `0`-reduction | `isReduction_of_zero_cons` |
| Def 2.13 (`main.tex:181-200`): plus (all 3 variants) | `IsPlusTriple`, `IsPlus`, `isPlusTriple_variant1`/`2`/`3` |
| Def 2.14 (`main.tex:204-206`): adaptive flip graph | `AdaptiveFlipStep`, `adaptiveFlipGraph`, `adaptiveMatMulFlipGraph` |
| **Thm 2.15** (`main.tex:208-211`): adaptive flip graph connected | `adaptiveMatMulFlipGraph_connected`, `adaptiveMatMulFlipGraph_zmod2_connected`, `adaptiveMatMulFlipGraph_strongly_connected`, `adaptiveMatMulFlipGraph_zmod2_strongly_connected`, `not_strongly_connected_adaptiveMatMulFlipGraph_one` |
| Sec 2 (`main.tex:233-237`): $(l-1,m,n) \to (l,m,n)$ extension | `extendMatMulScheme`, `extendMatMulScheme_rank`, `tensorRank_matMulTensor_succ_left_le` |
| **Thm 2.16** (`main.tex:241-243`): Rosowski's bound | `rosowskiBound`, `exists_commScheme_rosowskiBound`, `commTensorRank_le_rosowskiBound`, `rosowski_literal_false_at_3_1_3` |
| **Cor 2.17** (`main.tex:247-256`): transpose-improved bound | `improvedRosowskiBound`, `commSchemeTranspose`, `commTensorRank_transpose`, `exists_commScheme_improvedRosowskiBound`, `commTensorRank_le_improvedRosowskiBound`, `rosowski_comm_algebra_mul` |
| Def 3.1 (`main.tex:284-298`): Makarov-like tensor $\mathcal{V}_{l,m,n}$ & scheme | `MakarovLeftSpace`, `MakarovRightSpace`, `MakarovTensorSpace`, `makarovTensor`, `MakarovScheme`, `standardMakarovScheme`, `commTensorRank_le_makarovTensorRank`, `extendMakarovScheme`, `adaptiveMakarovFlipGraph_strongly_connected` (see Formalization Notes) |
| Def 3.2 (`main.tex:308-314`): quotient space $U$, $\mathcal{M}'_{l,m,n}$, $\operatorname{rk}'$ | `CommTensorSpace`, `CommMatMulTensorSpace`, `commMatMulTensor`, `IsCommRankOne`, `commTensorRank`, `CommTensorScheme`, `CommMatMulScheme`, `evalCommTensor`, `CommMatMulScheme.eval_eq_mul` |
| Def 3.3 (`main.tex:318-321`): commutative adaptive flip graph | `IsCommFlipPair`, `IsCommFlip`, `IsCommReduction`, `IsCommPlusTriple`, `IsCommPlus`, `CommAdaptiveFlipStep`, `commAdaptiveFlipGraph`, `commAdaptiveMatMulFlipGraph` |
| Rem 3.4 (`main.tex:323-331`): four commutative flips | `commFlip_four_ways`, `remark34_item3_literal_false_zmod2`, `remark34_item2_literal_false_rat` |
| **Thm 3.5** (`main.tex:334-336`): commutative adaptive flip graph connected | `commAdaptiveMatMulFlipGraph_connected`, `commAdaptiveMatMulFlipGraph_zmod2_connected`, `commAdaptiveMatMulFlipGraph_strongly_connected`, `commAdaptiveMatMulFlipGraph_zmod2_strongly_connected`, `not_strongly_connected_commAdaptiveMatMulFlipGraph_one` |
| Sec 3.3 (`main.tex:346-349`): combination map | `makarovToCommMap`, `makarovToCommMap_makarovTensor`, `makarovSchemeToComm`, `makarovSchemeToComm_rank` |
| Sec 4 (`main.tex:355-398`): `Ros.` benchmark table | `section4_rosowski_table_matches` |

## Formalization Notes

Following the paper's mathematical intent while keeping every formal statement sound over arbitrary
fields `F`, we record five points where the literal LaTeX formulas in `arXiv:2506.22113v1` require a
precise hypothesis or algebraic correction, each backed by a compiling counterexample theorem under
standard Lean axioms:

1. **Definition 2.8 (`main.tex:154-161`, `arXiv:2506.22113v1`) — scalar proportionality in reductions.**
   The literal text requires $a_i = \alpha_i a$ for all $i \in I$ and $b_t = \sum_{i \in I \setminus \{t\}} \beta_i b_i$, and replaces the terms indexed by $I$ with $a_i \otimes b_i \otimes (c_i + \alpha_i \beta_i c_t)$. Expanding the sum yields coefficient $\alpha_i^2 \beta_i$ rather than $\alpha_t \beta_i$ on $a \otimes b_i \otimes c_t$, which does not preserve the tensor sum over $\mathbb{F}_2$ (when $\alpha_1 = 0, \alpha_2 = 1$) or over $\mathbb{Q}$ with nonzero scalars ($\alpha_1 = 2, \alpha_2 = 1$). We verify these counterexamples in `literal_reduction_fails_sum_zmod2` and `literal_reduction_fails_sum_rat` (`NonCommFlip.lean`) and formalize the sum-preserving relation $a_t = \alpha_i a_i$ for $i \in I \setminus \{t\}$ in `IsReduction` and `IsCommReduction` (`Defs.lean`).

2. **Theorem 2.16 (`main.tex:241-243`) and Corollary 2.17 (`main.tex:247-256`, `arXiv:2506.22113v1`) — the `m = 1` boundary case.**
   Both formulas hold for all $l, n \ge 1$ and $m \neq 1$ (proved constructively over every field `F` in `exists_commScheme_rosowskiBound` and `exists_commScheme_improvedRosowskiBound`), but they do not hold at $m = 1$: `commTensorRank_matMulTensor_m_eq_one` proves $\operatorname{rk}'(\mathcal{M}'_{l,1,n}) = l n$ over every field `F`, and `rosowski_literal_false_at_3_1_3` (`Rosowski.lean`) proves that at $(3, 1, 3)$ both formulas evaluate to $7$ while the commutative rank is $9$. (In addition, the prose summary in `main.tex:56` writes `+ n - 1` where Theorem 2.16 at `main.tex:242` has the correct `+ l - 1`.)

3. **Definition 3.1 (`main.tex:284-298`, `arXiv:2506.22113v1`) — parity partition and dimensions of $V'_1, V'_2$.**
   The literal generating sets in `main.tex:285-291` assign $\{a_{ij} : j\text{ even}\} \cup \{b_{jk} : j\text{ even}\}$ to $V'_1$ and $\{a_{ij} : j\text{ odd}\} \cup \{b_{jk} : j\text{ odd}\}$ to $V'_2$ (with stated dimensions $l \times \lfloor m/2\rfloor$ and $\lfloor m/2\rfloor \times n$), under which neither the odd-$j$ summands $a_{ij} \otimes b_{jk} \otimes c_{ki}$ nor the even-$j$ summands $b_{jk} \otimes a_{ij} \otimes c_{ki}$ of $\mathcal{V}_{l,m,n}$ lie in $V'_1 \otimes V'_2 \otimes V'_3$. This mismatch is witnessed in `literal_def31_partition_inconsistent` (`Makarov.lean`). We formalize the intended complementary partition matching $\mathcal{V}_{l,m,n}$ and Makarov's $3 \times 3$ split (`main.tex:269-279`): $V'_1$ spanned by $\{a_{ij} : j\text{ odd}\} \cup \{b_{jk} : j\text{ even}\}$ (dimension $l\lceil m/2\rceil + \lfloor m/2\rfloor n$) and $V'_2$ spanned by $\{a_{ij} : j\text{ even}\} \cup \{b_{jk} : j\text{ odd}\}$ (dimension $l\lfloor m/2\rfloor + \lceil m/2\rceil n$).

4. **Theorems 2.15 (`main.tex:208-211`) and 3.5 (`main.tex:334-336`, `arXiv:2506.22113v1`) — directed vs. undirected connectivity at $(1, 1, 1)$.**
   Both theorems hold for underlying undirected (weak) connectivity for all $l, m, n \in \mathbb{N}$ over every field `F` (`adaptiveMatMulFlipGraph_connected`, `commAdaptiveMatMulFlipGraph_connected`), and hold for directed strong connectivity over every field `F` whenever $1 \le l, 1 \le m, 1 \le n$ and $2 \le l m n$ (`adaptiveMatMulFlipGraph_strongly_connected`, `commAdaptiveMatMulFlipGraph_strongly_connected`). Directed strong connectivity fails sharply at $(1, 1, 1)$, where the standard rank-1 scheme has zero outgoing directed edges (`not_strongly_connected_adaptiveMatMulFlipGraph_one`, `not_strongly_connected_commAdaptiveMatMulFlipGraph_one`).

5. **Remark 3.4 (`main.tex:323-331`, `arXiv:2506.22113v1`) — sign and factor slips in items 2 and 3.**
   Item 2 writes $a_2 \otimes (b_1 \mp b_2) \otimes c$ (which fails over $\mathbb{Q}$ when the sign is reversed; witnessed in `remark34_item2_literal_false_rat`) instead of $a_2 \otimes (b_2 \mp b_1) \otimes c$, and item 3 writes $a_1 \otimes (b_1 \pm a_2) \otimes c + (a_2 \mp b_1) \otimes b_2 \otimes c$ (which fails even over $\mathbb{F}_2$; witnessed in `remark34_item3_literal_false_zmod2`) instead of $a_1 \otimes (b_1 \pm a_2) \otimes c + a_2 \otimes (b_2 \mp a_1) \otimes c$. All four corrected commutative flips are proved in `commFlip_four_ways` (`CommFlip.lean`).

*Implementation note:* Throughout the paper, schemes are modeled as multisets of rank-one tensors (`TensorScheme`, `CommTensorScheme`), faithfully capturing repeated summands during flip-graph traversals as in Kauers–Moosbauer (2023) and Arai et al. (2024). The experimental benchmark table in Section 4 (`main.tex:355-398`) reports empirical computer-search timings and best ranks found in randomized runs (`M`, `C`, `M-C`); all 40 theoretical `Ros.` entries are formally verified against `improvedRosowskiBound` in `section4_rosowski_table_matches`.
