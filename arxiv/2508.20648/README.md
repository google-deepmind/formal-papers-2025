# Neighborly Boxes and Strings with Jokers; Constructions and Asymptotics (`arXiv:2508.20648v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Neighborly boxes and strings with jokers; constructions and asymptotics* (`arXiv:2508.20648v1`) by Jarosław Grytczuk, Andrzej P. Kisielewicz, and Krzysztof Przesławski.

Every compiled mathematical definition, lemma, proposition, theorem, and corollary in `Boxes_n_d-s,d__28.08.tex` is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero megatheorems, and zero `sorry`s.

## Source & Attribution

- **Title**: *Neighborly boxes and strings with jokers; constructions and asymptotics*
- **Author(s)**: Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski
- **Copyright**: Copyright © 2025 Jarosław Grytczuk, Andrzej P. Kisielewicz, Krzysztof Przesławski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.20648 (`arXiv:2508.20648v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `NeighborlyBox.NeighborlyLimitConjecture` (`PaperLib.Combinatorics.NeighborlyBox.Conjectures`, Conjecture 1) and `NeighborlyBox.NeighborlyPascalConjecture` (`PaperLib.Combinatorics.NeighborlyBox.Conjectures`, Conjecture 2, passed explicitly to `Papers.arxiv_2508_20648.pascal_implies_le_sum_choose`, `Papers.arxiv_2508_20648.pascal_implies_poly_bound`, and `Papers.arxiv_2508_20648.pascal_implies_limsup_inv_factorial`).

## Scope & Mathematical Highlights

- **Namespace & target**: All project declarations live in `namespace Papers.arxiv_2508_20648`, imported via `Papers/arxiv_2508_20648.lean`.
- **Canonical shared carriers**: Reuses `ClosedCuboid`, `IsKNeighborlyBox`, `neighborlyBoxNumber`, `TernarySymbol`, `TernaryWord`, `ternaryDist`, `IsKNeighborlyCode`, `neighborlyCodeNumber`, and the box-to-code equivalence `neighborlyBoxNumber_eq_neighborlyCodeNumber` from `PaperLib.Combinatorics.NeighborlyBox.Basic`; `NeighborlyLimitConjecture`, `NeighborlyPascalConjecture`, and `limsup_neighborlyBoxNumber_div_pow_le_of_pascal` from `PaperLib.Combinatorics.NeighborlyBox.Conjectures`; `neighborlyBoxNumber_one` and `tendsto_neighborlyBoxNumber_one_div` from `PaperLib.Combinatorics.NeighborlyBox.GrahamPollak`; Kleitman's isodiametric bound `Finset.card_le_kleitmanBallBound_of_hammingDist_le` from `PaperLib.Combinatorics.SetFamily.KleitmanDiameter`; and the central binomial bound `Nat.two_mul_choose_lt_four_pow_div_sqrt_pi_mul` from `PaperLib.Combinatorics.Enumerative.CentralBinomial`.
- **Section 1 & Conjectures**: Exact cases $n(d, d) = 2^d$, $n(1, d) = d + 1$, and $n(d - 1, d) = 3 \cdot 2^{d - 2}$; boundary identities $n(0, d) = 1$ and $n(k, d) = 2^d$ ($k > d$); `NeighborlyLimitConjecture` (with $\gamma_1 = 1$); and `NeighborlyPascalConjecture` implying $n(k, d) \le \sum_{j=0}^k \binom{d}{j}$ (`pascal_implies_le_sum_choose`), $n(k, d) \le d^k / k! + O(d^{k-1})$ (`pascal_implies_poly_bound`), and $\limsup_{d \to \infty} n(k, d) / d^k \le 1/k!$ (`pascal_implies_limsup_inv_factorial`, noting that deducing equality with $\gamma_k = 1/k!$ in the paper's discussion additionally uses the cited Alon–Grytczuk–Kisielewicz–Przesławski lower bound $(1 - o(1)) d^k / k!$).
- **Section 2 (Theorem 1)**: Explicit ternary block-code construction $\mathcal{C} = \bigcup_{\varepsilon \in I^s} (B_\varepsilon \times \ast^\varepsilon)$ for $1 \le s$, $2s \le d$, $d$ even (`cylA_definesPartition`, `sliceX_definesPartition`, `blockB_definesPartition`, `binInner_le_of_mem_blockB`, `setAntipode_blockB`, `binPairDiam_blockB_le`, `isKNeighborlyCode_jokerCode`, `card_jokerCode`, and `neighborlyBoxNumber_sub_ge`).
- **Section 3 (Upper Bounds & Theorem 2)**: Unconditional Lean proof of the cited Cheng–Wang–Xu–Yip (`arXiv:2301.06485v1`, Corollary 1.6) bounds (`neighborlyBoxNumber_le_of_even`, `neighborlyBoxNumber_le_of_odd`) and the corollary $n(k, d) \le \frac{1}{2}(2^d + 2^k)$ via subcube antipodal packing and Kleitman's theorem; general-parity $C_\alpha \cup C_\omega$ lower bound (`extremalLowerCode`, `add_two_pow_mul_sum_choose_le_neighborlyBoxNumber`) and universal central binomial bound (`choose_half_lt_two_pow_div_sqrt`) covering both even and odd $d, s$; quantitative error `asympErr s d = o(2^d)` (`asympErr_isLittleO`); and Theorem 2 (`neighborlyBoxNumber_sub_asymptotics`, `tendsto_neighborlyBoxNumber_sub_div_two_pow`).
- **Exact small evaluations and non-vacuity bounds**: `neighborlyBoxNumber_two_four` ($n(2, 4) = 9$), `neighborlyBoxNumber_four_six` ($n(4, 6) = 37$), `neighborlyBoxNumber_three_four` ($n(3, 4) = 12$), and `neighborlyBoxNumber_three_five_bounds` ($5 \le n(3, 5) \le 18$).

## Module Map & Source Correspondence

| Module | Source section / labels | Key declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2508_20648.lean` | Root module | Exports `Defs`, `Construction`, `UpperBound`, `Asymptotics` |
| `Papers/arxiv_2508_20648/Defs.lean` | Section 1, Subsection 1.1, Section 2 notation | `conjecture_limit_iff`, `limit_conjecture_one_gamma`, `conjecture_pascal_iff`, `BinaryWord`, `exampleWordU_ne_exampleWordV_and_ternaryDist_eq_zero`, `binAntipode`, `setAntipode`, `binWeight`, `binInner`, `suffixWord`, `pairDiam`, `DefinesPartition`, `cylA`, `sliceX`, `blockB`, `starPower`, `appendCodeWord`, `blockC`, `jokerCode` |
| `Papers/arxiv_2508_20648/Construction.lean` | Section 2: Lemma 1, Corollary 1, Lemmas 2–5, Theorem 1 | `cylA_definesPartition`, `sliceX_definesPartition`, `blockB_definesPartition`, `binInner_le_of_mem_blockB`, `setAntipode_blockB`, `binPairDiam_blockB_le`, `blockC_pairwiseDisjoint`, `isKNeighborlyCode_jokerCode`, `card_jokerCode`, `neighborlyBoxNumber_sub_ge` |
| `Papers/arxiv_2508_20648/UpperBound.lean` | Section 1 ($n(d - 1, d)$), Section 3 (Cheng–Wang–Xu–Yip Corollary 1.6 and corollary) | `jokerCount`, `ternarySubcube`, `disjoint_ternarySubcube_setAntipode`, `antipodal_packing_ineq`, `card_jokerSlice_zero_le_kleitmanBallBound`, `neighborlyBoxNumber_le_kleitman`, `neighborlyBoxNumber_le_of_even`, `neighborlyBoxNumber_le_of_odd`, `neighborlyBoxNumber_le_two_pow_add_div_two`, `neighborlyBoxNumber_pred_eq`, `neighborlyBoxNumber_sub_le` |
| `Papers/arxiv_2508_20648/Asymptotics.lean` | Section 1 (exact cases, Pascal corollaries), Section 3 & Theorem 2 | `lowSlice`, `highSlice`, `extremalLowerCode`, `isKNeighborlyCode_extremalLowerCode`, `add_two_pow_mul_sum_choose_le_neighborlyBoxNumber`, `choose_half_lt_two_pow_div_sqrt`, `asympErr_isLittleO`, `neighborlyBoxNumber_sub_ge_explicit`, `neighborlyBoxNumber_sub_bounds_explicit`, `neighborlyBoxNumber_sub_asymptotics`, `tendsto_neighborlyBoxNumber_sub_div_two_pow`, `neighborlyBoxNumber_self_eq`, `neighborlyBoxNumber_one_eq`, `pascal_implies_le_sum_choose`, `pascal_implies_poly_bound`, `pascal_implies_limsup_inv_factorial`, `neighborlyBoxNumber_two_four`, `neighborlyBoxNumber_four_six`, `neighborlyBoxNumber_three_four`, `neighborlyBoxNumber_three_five_bounds` |

## Formalization Notes

None. Every compiled theorem, lemma, proposition, corollary, and bound in `arXiv:2508.20648v1` (`Boxes_n_d-s,d__28.08.tex`) is verified as stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
