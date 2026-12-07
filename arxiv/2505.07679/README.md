# Formalization of `arXiv:2505.07679v2`: *On the Sumset of Sets of Size $k$*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All statements across Sections 2 and 3 of `arXiv:2505.07679v2` are formalized directly under standard Lean axioms. For convenience, the main missing-interval theorems and endpoint attainment results are stated for `1 ≤ h` (strictly generalizing the paper's standing convention `h > 1`, with the integer-interval version valid for all `h : ℕ`), and Lemma 2.3 (`Papers.arxiv_2505_07679.pos_iff_neg_lt_zero`) omits the redundant `g ≠ 0` hypothesis.

## Source & Attribution

- **Title**: *On the Sumset of Sets of Size $k$*
- **Author**: Vincent Schinina
- **Copyright**: Copyright © 2025 Vincent Schinina (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2505.07679v2 (formalized version: `arXiv:2505.07679v2`, dated July 1, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 files (`Papers/arxiv_2505_07679.lean` and `Papers/arxiv_2505_07679/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the arXiv preprint above, translating its mathematical definitions, theorem statements, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope & Foundations

This directory contains a complete, unconditional formalization of `arXiv:2505.07679v2` in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`):

- **Zero external axioms or conditional hypotheses**: No megatheorems, custom axioms, `sorry`s, or unproven conjecture assumptions are used. Both external results cited in the paper — Levi's theorem (1942/1943) that every torsion-free additive abelian group admits a translation-invariant linear order (`Papers.arxiv_2505_07679.exists_linearOrder_of_isAddTorsionFree`) and Nathanson's formula `|hA| = hk - h + 1` for `k`-term arithmetic progressions (`Papers.arxiv_2505_07679.IsArithProg.card_nsmul_eq`) — are proved unconditionally under standard Lean axioms.
- **Main results formalized**: For every torsion-free additive abelian group $G$, every $h \ge 1$ (generalizing the paper's standing convention $h > 1$), and every $k \ge 4$, the set of $h$-fold sumset sizes $\mathcal{R}_G(h, k) = \{\lvert hA \rvert \mid A \subseteq G,\; \lvert A \rvert = k\}$ satisfies the dichotomy $m = hk - h + 1 \lor m \ge hk$ for all $m \in \mathcal{R}_G(h, k)$, so $\mathcal{R}_G(h, k) \cap [hk - h + 2, hk - 1] = \varnothing$ (valid unconditionally over $\mathbb{Z}$-intervals for all $h \in \mathbb{N}$). Moreover, whenever $G$ contains a nonzero element $a \neq 0$, both surrounding values $hk - h + 1$ (for $k \ge 1$) and $hk$ (via $A = \{0, a, 2a, \dots, (k - 2)a, ka\}$ for $k \ge 3$) belong to $\mathcal{R}_G(h, k)$, showing the missing interval cannot be enlarged.

## Module Overview

| Module | Scope |
|:--- |:--- |
| [`Papers/arxiv_2505_07679.lean`](Papers/arxiv_2505_07679/) | Top-level paper umbrella re-exporting all submodules |
| [`OrderedGroupSumsets.lean`](Papers/arxiv_2505_07679/OrderedGroupSumsets.lean) | Section 1 definitions and APIs (`sumsetSizes`, `trivialSumset`, `nontrivialSumset`, `IsArithProg`), Nathanson's arithmetic progression sumset formula, Section 2 ordered abelian group lemmas (items 2.1–2.9), and Section 3 Lemmas 3.1–3.2 |
| [`MissingInterval.lean`](Papers/arxiv_2505_07679/MissingInterval.lean) | Section 2 Theorem 2.10 (self-contained Zorn-lemma proof of Levi's orderability theorem), Section 3 Theorems 3.3–3.7, Corollary 3.8, endpoint attainment, and rank-2 (`ℤ × ℤ`), torsion (`ZMod 11`), and $k = 2$ sharpness witnesses |

## Source-to-Lean Correspondence (`main.tex`)

All public declarations live in `namespace Papers.arxiv_2505_07679`.

| Source Item (`main.tex`) | Mathematical Content | Lean Declarations |
|:--- |:--- |:--- |
| Section 1, `\thlabel{torsion-free}` (L126–L128) | Torsion-free additive group characterization ($g \neq 0 \implies hg \neq 0$ for $h \ge 1$) | `Papers.arxiv_2505_07679.isAddTorsionFree_iff_forall_nsmul_ne_zero` (`OrderedGroupSumsets.lean`) |
| Section 1, `\thlabel{sumset}` (L130–L135) | $h$-fold sumset $hA$ via `h`-tuples and nonnegative integer coefficients summing to $h$ | `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_tuple`, `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_coeff_sum`, `Papers.arxiv_2505_07679.mem_nsmul_iff_exists_finsum_coeff` (`OrderedGroupSumsets.lean`) |
| Section 1, Notation $\mathcal{R}_G(h, k)$ (L138–L140) | Set of $h$-fold sumset sizes of $k$-element subsets of $G$ | `Papers.arxiv_2505_07679.sumsetSizes`, `Papers.arxiv_2505_07679.mem_sumsetSizes_iff`, `Papers.arxiv_2505_07679.mem_sumsetSizes_iff_finset`, `Papers.arxiv_2505_07679.mem_sumsetSizes_iff_set` (`OrderedGroupSumsets.lean`) |
| Section 1, `\thlabel{trivial element}` (L142–L151) | Trivial and nontrivial elements of $hA$, with $\lvert \text{trivial}(hA) \rvert = hk - h + 1$ | `Papers.arxiv_2505_07679.trivialSumset`, `Papers.arxiv_2505_07679.nontrivialSumset`, `Papers.arxiv_2505_07679.mem_trivialSumset_iff_orderEmbOfFin`, `Papers.arxiv_2505_07679.card_trivialSumset`, `Papers.arxiv_2505_07679.card_nsmul_eq_add_card_nontrivialSumset` (`OrderedGroupSumsets.lean`) |
| Intro / Section 3 (L53, L337, L433, L443) | $k$-term arithmetic progressions and $\lvert hA \rvert = hk - h + 1$ | `Papers.arxiv_2505_07679.IsArithProg`, `Papers.arxiv_2505_07679.IsArithProg.exists_pos_step`, `Papers.arxiv_2505_07679.IsArithProg.card_nsmul_eq` (`OrderedGroupSumsets.lean`) |
| Section 2, Lemma 2.1 `\thlabel{a<b and c<d implies a+c<b+d}` (L159–L166) | $a \preceq b$ and $c \prec d$ imply $a + c \prec b + d$ | `Papers.arxiv_2505_07679.add_lt_add_of_le_of_lt_ordered` (`OrderedGroupSumsets.lean`) |
| Section 2, Lemma 2.2 `\thlabel{a<b iff a+c=b}` (L168–L177) | $a \prec b \iff \exists! c \in G^+,\; a + c = b$ | `Papers.arxiv_2505_07679.lt_iff_existsUnique_pos_add_eq` (`OrderedGroupSumsets.lean`) |
| Section 2, Lemma 2.3 `\thlabel{g>0 iff -g<0}` (L179–L186) | $g \in G^+ \iff -g \in G^-$ | `Papers.arxiv_2505_07679.pos_iff_neg_lt_zero` (`OrderedGroupSumsets.lean`) |
| Section 2, Lemma 2.4 `\thlabel{0<g implies 0<hg}` (L188–L193) | $g \in G^+$ and $h \ge 1$ imply $hg \in G^+$ | `Papers.arxiv_2505_07679.nsmul_pos_of_pos` (`OrderedGroupSumsets.lean`) |
| Section 2, Lemma 2.5 `\thlabel{g<0 implies hg<0}` (L195–L200) | $g \in G^-$ and $h \ge 1$ imply $hg \in G^-$ | `Papers.arxiv_2505_07679.nsmul_neg_of_neg` (`OrderedGroupSumsets.lean`) |
| Section 2, Lemma 2.6 `\thlabel{ha>0 iff h>0}` (L202–L209) | For $a \in G^+$ and $h \in \mathbb{Z}$, $ha \in G^+ \iff h > 0$ | `Papers.arxiv_2505_07679.zsmul_pos_iff_pos` (`OrderedGroupSumsets.lean`) |
| Section 2, Theorem 2.7 `\thlabel{ordered implies torsion-free}` (L211–L216) | Every ordered additive abelian group is torsion-free | `Papers.arxiv_2505_07679.isAddTorsionFree_of_ordered`, `Papers.arxiv_2505_07679.nsmul_ne_zero_of_ordered` (`OrderedGroupSumsets.lean`) |
| Section 2, Corollary 2.8 `\thlabel{hg=0 implies h=0}` (L218–L223) | For $g \neq 0$ and $h \in \mathbb{Z}$, $hg = 0 \implies h = 0$ | `Papers.arxiv_2505_07679.eq_zero_of_zsmul_eq_zero` (`OrderedGroupSumsets.lean`) |
| Section 2, Lemma 2.9 `\thlabel{h<=i iff ha<=ia}` (L225–L232) | Order-embedding equivalences $h \le i \iff ha \preceq ia$, $h < i \iff ha \prec ia$, $h = i \iff ha = ia$ for $a \in G^+$ | `Papers.arxiv_2505_07679.le_iff_zsmul_le_of_pos`, `Papers.arxiv_2505_07679.lt_iff_zsmul_lt_of_pos`, `Papers.arxiv_2505_07679.eq_iff_zsmul_eq_of_pos` (`OrderedGroupSumsets.lean`) |
| Section 2, Theorem 2.10 `\thlabel{torsion-free abelian implies ordered}` (L234–L239) | Every torsion-free additive abelian group admits a linear group order | `Papers.arxiv_2505_07679.exists_linearOrder_of_isAddTorsionFree` (`MissingInterval.lean`) |
| Section 3, Lemma 3.1 `\thlabel{sumset size is translation invariant}` (L246–L267) | Translation identity $h(A + b) = hA + hb$ and $\lvert h(A + b) \rvert = \lvert hA \rvert$ | `Papers.arxiv_2505_07679.nsmul_image_add_right`, `Papers.arxiv_2505_07679.card_nsmul_image_add_right`, `Papers.arxiv_2505_07679.ncard_nsmul_image_add_right` (`OrderedGroupSumsets.lean`) |
| Section 3, Lemma 3.2 `\thlabel{nontrivial in hB implies nontrivial in hA}` (L269–L282) | $hB \subseteq hA$ and preservation of nontrivial elements for order prefixes $B \subseteq A$ | `Papers.arxiv_2505_07679.nontrivialSumset_subset_of_forall_le`, `Papers.arxiv_2505_07679.nsmul_and_nontrivialSumset_subset_prefix` (`OrderedGroupSumsets.lean`) |
| Section 3, Theorem 3.3 `\thlabel{1}` (L284–L307) | At least $h - 1$ nontrivial elements in $hA$ when $c \neq db$ for all $d \ge 1$ | `Papers.arxiv_2505_07679.sub_one_le_card_nontrivialSumset_of_forall_ne_nsmul` (`MissingInterval.lean`) |
| Section 3, Theorem 3.4 `\thlabel{2}` (L309–L334) | At least $h - 1$ nontrivial elements in $hA$ when $c = db$ with $d > 1$ | `Papers.arxiv_2505_07679.sub_one_le_card_nontrivialSumset_of_eq_nsmul` (`MissingInterval.lean`) |
| Section 3, Theorem 3.5 `\thlabel{existence of h-1 nontrivial elements in hB}` (L336–L408) | For $b_{k-2} = b_{k-3}$, either $A$ is a $k$-term arithmetic progression or $hB$ has $\ge h - 1$ nontrivial elements | `Papers.arxiv_2505_07679.isArithProg_or_sub_one_le_card_nontrivialSumset` (`MissingInterval.lean`) |
| Section 3, Theorem 3.6 (L411–L441) | For torsion-free abelian $G$ and $k \ge 4$, $\mathcal{R}_G(h, k) \cap [hk - h + 2, hk - 1] = \varnothing$ | `Papers.arxiv_2505_07679.eq_or_mul_le_of_mem_sumsetSizes`, `Papers.arxiv_2505_07679.sumsetSizes_inter_Icc_eq_empty`, `Papers.arxiv_2505_07679.sumsetSizes_inter_int_Icc_eq_empty` (`MissingInterval.lean`) |
| Section 3, Remark (L443) | Left endpoint $hk - h + 1 \in \mathcal{R}_G(h, k)$ for nontrivial torsion-free abelian $G$ | `Papers.arxiv_2505_07679.mul_sub_add_one_mem_sumsetSizes` (`MissingInterval.lean`) |
| Section 3, Theorem 3.7 `\thlabel{A exists with |hA|=hk}` (L445–L471) | For $A = \{0, a, 2a, \dots, (k-2)a, ka\}$ ($k \ge 3$, $a \neq 0$), $hA = ([0, hk] \setminus \{hk - 1\})a$ and $\lvert hA \rvert = hk$ | `Papers.arxiv_2505_07679.nsmul_almostArithProg_eq`, `Papers.arxiv_2505_07679.card_almostArithProg`, `Papers.arxiv_2505_07679.card_nsmul_almostArithProg` (`MissingInterval.lean`) |
| Section 3, Corollary 3.8 (L472–L477) | Right endpoint $hk \in \mathcal{R}_G(h, k)$ for nontrivial torsion-free abelian $G$ and $k \ge 3$ | `Papers.arxiv_2505_07679.mul_mem_sumsetSizes` (`MissingInterval.lean`) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2505_07679
lake exe module-system PaperLib Papers
```
