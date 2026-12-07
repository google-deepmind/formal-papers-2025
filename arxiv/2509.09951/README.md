# Formalization of *Several new classes of optimal $p$-ary cyclic codes* (`arXiv:2509.09951v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Several new classes of optimal $p$-ary cyclic codes* by Mengen Fang, Lanqiang Li, Fuyin Tian, and Li Liu (`arXiv:2509.09951v1`), built on `Mathlib` and `PaperLib` (`InformationTheory.Coding.*`, `NumberTheory.Cyclotomic.Coset`, `Data.Nat.PowGcd`) strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All compiled definitions, preliminary lemmas (`Lemmas 2.1–2.6`), base two-zero code properties (`Lemmas 3.1–3.2`), $p$-ary cyclic code constructions (`Subsections 3.1–3.3`, `Examples 3.5, 3.8, 3.9, 3.12, 3.13`, `Remarks 1–4`), and quinary cyclic code characterizations and constructions (`Eq. (4.2)`, `Lemma 4.1`, `Theorem 4.2`, `Subsections 4.1–4.4`, `Remark 5`) are formalized and proved with zero `sorry`s, with the exception that the unproved necessity (`"only if"`) direction of **Theorem 3.11** is mathematically false (`Papers.arxiv_2509_09951.not_theorem_3_11_well_defined_iff`, `Papers.arxiv_2509_09951.not_theorem_3_11_well_defined_m_gt_two_iff`, `Papers.arxiv_2509_09951.not_theorem_3_11_literal_iff`); Theorem 3.11 is formalized in its valid sufficiency (`"if"`) direction (`Papers.arxiv_2509_09951.theorem_3_11_optimal_code_sufficient`) together with explicit counterexamples at $m = 1$ and $m = 3$ and a standing-hypothesis non-vacuity witness (`Papers.arxiv_2509_09951.theorem_3_11_standing_nonvacuity`). See [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Several new classes of optimal p-ary cyclic codes*
- **Author(s)**: Mengen Fang, Lanqiang Li, Fuyin Tian, Li Liu
- **Copyright**: Copyright © 2025 Mengen Fang, Lanqiang Li, Fuyin Tian, Li Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.09951 (`arXiv:2509.09951v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Theorem 3.11 (`"only if"` / necessity direction, `Fang_Mengen.tex:317–321`, `arXiv:2509.09951v1`)**: The compiled statement asserts that for an odd prime $p \ge 5$, a positive integer $m$, $t = \frac{r(p^m - 1)}{4} - 1$ with $r \in \{1, 3\}$, and $s = \frac{p^m + 1}{2}$, the cyclic code $\mathcal{C}_p(0, s, t)$ achieves optimal parameters $[p^m - 1, p^m - 2m - 2, 4]$ *if and only if* either $(p \equiv 1 \pmod{4} \text{ and } 4 \mid m)$ or $(p \equiv 3 \pmod{4} \text{ and } 8 \mid m)$. While the sufficiency (`"if"`) direction holds (`Papers.arxiv_2509_09951.theorem_3_11_optimal_code_sufficient`, with standing-hypothesis non-vacuity witness `Papers.arxiv_2509_09951.theorem_3_11_standing_nonvacuity`), the necessity (`"only if"`) direction is false even under $4 \mid (p^m - 1)$, $2 \le t \le p^m - 2$, and $m > 2$: concrete counterexamples occur at $(p, m, r) = (5, 1, 3)$ (`Papers.arxiv_2509_09951.theorem_3_11_only_if_counterexample_p5_m1`), $(p, m, r) = (13, 1, 1)$ (`Papers.arxiv_2509_09951.theorem_3_11_only_if_counterexample_p13_m1`), and $(p, m, r) = (5, 3, 1)$ (`Papers.arxiv_2509_09951.theorem_3_11_only_if_counterexample_p5_m3`), yielding the universal negations `Papers.arxiv_2509_09951.not_theorem_3_11_literal_iff`, `Papers.arxiv_2509_09951.not_theorem_3_11_well_defined_iff`, and `Papers.arxiv_2509_09951.not_theorem_3_11_well_defined_m_gt_two_iff`. No downstream results are omitted or not formalized (zero claims depend on the `"only if"` direction of Theorem 3.11; the compiled proof in `Fang_Mengen.tex` proves only the sufficiency direction, and every subsequent remark, example, and Section 4 result is formalized in full).
2. **Example 3.9 field subscript (`Fang_Mengen.tex:305`, `arXiv:2509.09951v1`)**: For $p = 7$, $m = 4$, $r = 2$, $s = 1201$, and $t = 2351$, the compiled text prints $\mathcal{C}_5(0, 1201, 2351)$ in place of $\mathcal{C}_7(0, 1201, 2351)$ (`Papers.arxiv_2509_09951.example_3_9_printed_subscript_ne`). The repaired $7$-ary code over `ZMod 7` is formalized in `Papers.arxiv_2509_09951.example_3_9_minpolys` and `Papers.arxiv_2509_09951.example_3_9_code`.
3. **Minor proof-level repairs (`Fang_Mengen.tex`, Sections 3.2 and 4)**:
   - *Theorem 3.7, Case (ii)* (`Fang_Mengen.tex:295`): from $1 + d_2 + d_3 = 0$, the identity reads $d_2^2 - d_3^2 - 1 = 2d_3$ (printed as $-2d_3$), yielding $d_2 z^2 + 2z - d_2 = 0$ rather than $d_2 z^2 - 2z - d_2 = 0$; `ParyClass12.lean` uses the corrected quadratic identity.
   - *Lemma 4.1* (`Fang_Mengen.tex:439`): in the odd-$m$ case, $5^l \cdot \frac{5^m - 1}{2} + 5^l - t \equiv 1 \cdot 2 + 0 \equiv 2 \not\equiv 0 \pmod{4}$ (printed as $\equiv 0 \pmod{4}$ before noting non-divisibility by $4$); `QuinaryBase.lean` proves the exact congruence.
   - *Lemmas 4.6 and 4.8* (`Fang_Mengen.tex:582, 647`): for odd $m$ and $1 \le l \le m - 1$, $\gcd(5^l - 1, 5^m - 1) = 5^{\gcd(l, m)} - 1 \le 5^{(m-1)/2} - 1$ (equality holds when $m = 3, l = 1$, printed as strict $<$); `QuinaryClass34.lean` uses the sharp $\le$ bound, which still gives $\gcd(t, 5^m - 1)\gcd(5^l - 1, 5^m - 1) < 5^m - 1$.
   - *Section 4 polynomial-factorization proofs* (`Theorems 4.3, 4.5, 4.7, 4.9`, `Fang_Mengen.tex:516, 568, 599, 604, 615, 623, 632, 662, 681, 689`): typographical slips in intermediate factorizations (missing opening parenthesis before $b^{10} + 4b^9 + \cdots$, omitted leading scalars $3$ or $4 = -1$ over $\mathbb{F}_5$, $2x^2$ vs. $2x$, $5^{\frac{m+1}{2}+4}$ vs. $5^{\frac{m+1}{2}}+4$, $4f_2^4 g_1^2$ vs. $4f_1^2 g_1^2$, sign slip $x^t - (x+3)^t + 3$, $(x+1)^3$ vs. $(x+3)^3$, $\mathbb{F}_5$ vs. $\mathbb{F}_{5^m}$, and omitted $x^3$ factor in $f_2(x)$) are repaired in `QuinaryClass12.lean` and `QuinaryClass34.lean`.

## Module Map

- [Defs.lean](Papers/arxiv_2509_09951/Defs.lean):
  - `IsDistanceOptimal`, `isDistanceOptimal_iff`, `hammingMinDist_le_four_of_finrank_eq`, `optimal_of_hammingMinDist_eq_four` — distance optimality over `TauCeti.LinearCode` and the sphere-packing/Singleton upper bound $d \le 4$ for $[p^m - 1, p^m - 2m - 2, d]$ codes (`Section 1`, `Theorem 3.4`/`3.11` optimality criteria).
  - `zeroSetGenPoly`, `cyclicCodeOfZeroSet`, `finrank_cyclicCodeOfZeroSet`, `finrank_cyclicCodeOfZeroSet_three`, `mem_cyclicCodeOfZeroSet_iff`, `exists_weight_two_cyclicCodeOfZeroSet_iff`, `exists_weight_three_cyclicCodeOfZeroSet_iff` — cyclic codes of prescribed zero sets via `TauCeti.cyclicCodeOfGenPoly` and `ZMod.cyclotomicCoset`.
  - `quarticChar`, `quarticChar_sq`, `pow_add_one_div_two_eq_quadraticChar_mul` — quartic character $\eta$ (`Subsection 3.3`) and quadratic character $\mu$ bridges (`Section 2`).
- [Preliminaries.lean](Papers/arxiv_2509_09951/Preliminaries.lean):
  - `lemma_2_1_gcd_pow_sub_one`, `lemma_2_1_gcd_pow_sub_one_pow_add_one_of_odd`, `lemma_2_1_gcd_pow_sub_one_pow_add_one_of_even` — `Lemma 2.1` (power GCD identities).
  - `lemma_2_2_card_cyclotomicCoset_of_lt`, `lemma_2_2_card_cyclotomicCoset_of_not_dvd` — `Lemma 2.2` (cyclotomic coset size criteria).
  - `lemma_2_3_natDegree_factor_eq`, `lemma_2_3_card_normalizedFactors_map` — `Lemma 2.3` (Lidl–Niederreiter splitting theorem over $\mathbb{F}_{q^b}$).
  - `lemma_2_4_irreducible_map_iff`, `aeval_ne_zero_of_not_natDegree_dvd` — `Lemma 2.4` (irreducibility preservation when $\gcd(r, l) = 1$).
  - `lemma_2_5_root_quadratic_pow_sq`, `lemma_2_5_root_quadratic_pow_sq_over` — `Lemma 2.5` (roots of quadratics lie in $\mathbb{F}_{p^2}$ / $\mathbb{F}_{q^2}$).
  - `lemma_2_6_pow_sub_one_div_two_eq_one`, `lemma_2_6_pow_sub_one_div_four_eq_one` — `Lemma 2.6` (subfield half- and quarter-power identities).
- [BaseCode.lean](Papers/arxiv_2509_09951/BaseCode.lean):
  - `lemma_3_1_card_coset_s` — `Lemma 3.1` ($|C_s| = m$ for $s = (p^m + 1)/2$).
  - `lemma_3_2_base_code_minDist` — `Lemma 3.2` ($\mathcal{C}_p(0, s)$ has parameters $[p^m - 1, p^m - m - 2, d]$ with $d \ge 3$ if $p^m \equiv 1 \pmod 4$ and $d = 2$ if $p^m \equiv 3 \pmod 4$).
  - `wlog_quadraticChar_three`, `optimal_three_zero_of_no_weight_three`, `cyclicCode_equiv_mul_unit` — shared quadratic-character symmetry reduction, three-zero optimality wrapper, and unit-multiplier cyclic-code equivalence (`Remarks 4–5`).
- [PolyCert.lean](Papers/arxiv_2509_09951/PolyCert.lean):
  - `polyOfList`, `monic_and_natDegree_polyOfList`, `irreducible_polyOfList`, `adjoinRoot_isPrimitiveRoot_of_cert`, `minpoly_adjoinRoot_pow_of_cert` — computable little-endian polynomial arithmetic and Rabin irreducibility / `AdjoinRoot` primitive-root certificates.
- [ParyClass12.lean](Papers/arxiv_2509_09951/ParyClass12.lean):
  - `lemma_3_3_coset_t`, `theorem_3_4_optimal_code`, `remark_1_p_eq_five_special_case` — `Subsection 3.1` (Class 1: $t = (p^m - 1)/2 + p^r + 1$).
  - `lemma_3_6_coset_t`, `theorem_3_7_optimal_code`, `remark_2_equivalent_to_p_pow_sub_two` — `Subsection 3.2` (Class 2: $(p^m - 2)t \equiv p^r \pmod{p^m - 1}$).
- [ParyClass3.lean](Papers/arxiv_2509_09951/ParyClass3.lean):
  - `lemma_3_10_coset_t`, `theorem_3_11_optimal_code_sufficient`, `theorem_3_11_only_if_counterexample_p5_m1`, `theorem_3_11_only_if_counterexample_p13_m1`, `theorem_3_11_only_if_counterexample_p5_m3`, `not_theorem_3_11_well_defined_iff`, `not_theorem_3_11_well_defined_m_gt_two_iff`, `not_theorem_3_11_literal_iff`, `theorem_3_11_standing_nonvacuity`, `remark_3_distinct_cosets`, `remark_3_distinct_codes`, `remark_4_s_inv_and_equivalence`, `remark_4_code_equiv_one` — `Subsection 3.3` (Class 3: $t = r(p^m - 1)/4 - 1$).
- [Examples.lean](Papers/arxiv_2509_09951/Examples.lean):
  - `example_3_5_minpolys`, `example_3_5_code` (`[2400, 2391, 4]` over $\mathbb{F}_7$).
  - `example_3_8_minpolys`, `example_3_8_code` (`[624, 615, 4]` over $\mathbb{F}_5$).
  - `example_3_9_minpolys`, `example_3_9_code` (`[2400, 2391, 4]` over $\mathbb{F}_7$).
  - `example_3_12_minpolys`, `example_3_12_code` (`[624, 615, 4]` over $\mathbb{F}_5$).
  - `example_3_13_minpolys`, `example_3_13_code` (`[624, 615, 4]` over $\mathbb{F}_5$).
- [QuinaryBase.lean](Papers/arxiv_2509_09951/QuinaryBase.lean):
  - `charP_five_of_card_five_pow`, `five_pow_mod_four`, `quadraticChar_neg_one_of_card_five_pow`, `quadraticChar_two_eq`, `quadraticChar_neg_two_eq`, `aeval_pow_five_pow` — `Section 4` finite-field arithmetic and Eq. `(4.2)`.
  - `lemma_4_1_not_mem_coset_s` — `Lemma 4.1`.
  - `theorem_4_2_quinary_optimal_iff` — `Theorem 4.2` (unconditional proof of the C1–C3 equivalence of Fan–Zeng `[20, Theorem 1]`).
- [QuinaryClass12.lean](Papers/arxiv_2509_09951/QuinaryClass12.lean):
  - `coprime_seven_five_pow_sub_one_of_odd`, `theorem_4_3_optimal_code` — `Subsection 4.1` (Quinary Class 1: $7t \equiv -2 \cdot 5^r \pmod{5^m - 1}$).
  - `lemma_4_4_coset_t`, `theorem_4_5_optimal_code` — `Subsection 4.2` (Quinary Class 2: $t = 5^{m-1} - 3$).
- [QuinaryClass34.lean](Papers/arxiv_2509_09951/QuinaryClass34.lean):
  - `lemma_4_6_coset_t`, `theorem_4_7_optimal_code` — `Subsection 4.3` (Quinary Class 3: $t = 5^{(m+1)/2} - 5^{(m-1)/2} + 1$).
  - `lemma_4_8_coset_t`, `theorem_4_9_optimal_code` — `Subsection 4.4` (Quinary Class 4: $t = 5^{(m+1)/2} - 3$).
  - `remark_5_quinary_s_inv_and_equivalence` — `Remark 5` (quinary code equivalence to $\mathcal{C}_5(0, 1, t s^{-1})$).

## Non-Theorem Expository Material

The following prose/summary parts of `Fang_Mengen.tex` carry no separate formal theorem obligations beyond the formalized statements above:
- **Section 1** (`Introduction`): historical motivation and literature survey (`[2], [3], [5], [6], [8], [11], [13], [15], [16], [18], [20], [21], [22]`).
- **Tables 1–5** (`Remarks 4–5`): comparative tables summarizing the constructed $[p^m - 1, p^m - 2m - 2, 4]$ and $[5^m - 1, 5^m - 2m - 2, 4]$ codes against previously known families from `[6], [10], [20]`; the mathematical equivalence properties stated in Remarks 4 and 5 are formalized in `remark_4_s_inv_and_equivalence`, `remark_4_code_equiv_one`, and `remark_5_quinary_s_inv_and_equivalence`.
- **Section 5, Acknowledgments, Data availability**: prose conclusions, grant acknowledgments, and bibliography.
