# Distinct Distances and Rainbow Sets over Finite Fields (`arXiv:2510.10869`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Nataly Brukhim, Ariel Bruner, and Orit E. Raz, *"A note on the distinct distances problem over finite fields"*, [`arXiv:2510.10869`](https://arxiv.org/abs/2510.10869) (`v1`).

## Formalization Notes

Formalization notes recording literal mathematical discrepancies and edge-case conventions encountered while formalizing Nataly Brukhim, Ariel Bruner, and Orit E. Raz, *"A note on the distinct distances problem over finite fields"* (`arXiv:2510.10869`), together with compiling counterexamples and amended theorems in `Papers/arxiv_2510_10869/`.

---

### 1. Zero distance in $\Delta(S)$ for simplex codes and concatenated codes (`2-many_distances.tex:27`, `2-many_distances.tex:53`)

- **Compiled source**: `1-intro.tex:12` defines $\Delta(S) = \{d_H(x, y) : x, y \in S\}$ (including $x = y$, so $0 \in \Delta(S)$ whenever $S$ is nonempty). At `2-many_distances.tex:27`, the paper writes $|\Delta(S_q(m))| = 1$, and at `2-many_distances.tex:53` (proof of Theorem 3) it writes $|\Delta(S)| = |\Delta(\mathbb{F}_2^k)| = k$.
- **Note**: Because $0 = d_H(x, x) \in \Delta(S)$, the nonzero constant-weight property of $S_q(m)$ yields $\Delta(S_q(m)) = \{0, q^{m-1}\}$ of cardinality $2$ (for $m \ge 1$), and the concatenated $k$-fold simplex code $S$ for $n \ge k \ge 1$ determines distances $\{t \cdot q^{m-1} : 0 \le t \le k\}$ of cardinality $k + 1$ rather than $k$. (Separately, `2-many_distances.tex:50` writes $q^{r-1}$ in place of $q^{m-1}$.)
- **Machine-checked counterexamples & repairs** ([SimplexCodes.lean](Papers/arxiv_2510_10869/SimplexCodes.lean)):
  - `simplexCode_card_hammingDistSet_two_ne_one`: verifies `(Finset.hammingDistSet (simplexCodeFin (ZMod 2) 2)).card = 2` (and `≠ 1`), with `card_hammingDistSet_simplexCodeFin` proving cardinality `2` for all $m \ge 1$ and finite fields $F$.
  - `concatSimplexCode_card_hammingDistSet_eq_succ`: verifies `(Finset.hammingDistSet (concatSimplexCode (ZMod 2) 2 6)).card = 3` (and `≠ 2`), with `card_hammingDistSet_concatSimplexCode_eq` proving cardinality `k + 1` for all $n \ge k \ge 1$.

### 2. Diagonal pairs $F = F'$ in the Ray–Chaudhuri–Wilson statement (`2-many_distances.tex:74-80`)

- **Compiled source**: Theorem 8 (`2-many_distances.tex:74-80`) defines $\Delta(\mathcal{F}) = \{|F \cap F'| \mid F, F' \in \mathcal{F}\}$, sets $d := |\Delta(\mathcal{F})|$, and states $|\mathcal{F}| \le \binom{n}{d}$.
- **Note**: Because $F = F'$ is not excluded, $|F \cap F| = r \in \Delta(\mathcal{F})$ whenever $\mathcal{F}$ is nonempty, while the Ray–Chaudhuri–Wilson theorem requires intersecting sizes $L = \{|F \cap F'| : F, F' \in \mathcal{F},\ F \neq F'\} \subseteq \{0, \dots, r - 1\}$ of distinct pairs. Even with diagonal intersections included in $d$, $\binom{n}{d}$ fails for $n = 4$, $r = 2$, and $\mathcal{F} = \binom{[4]}{2}$: $|\mathcal{F}| = 6$, whereas $\Delta(\mathcal{F}) = \{0, 1, 2\}$ has $d = 3$ and $\binom{4}{3} = 4 < 6$.
- **Machine-checked counterexample & repair** ([ManyDistances.lean](Papers/arxiv_2510_10869/ManyDistances.lean)):
  - `not_thm_frankl_wilson_literal`: provides a counterexample to the literal universal statement using `n = 4`, `r = 2`, and `(Finset.univ : Finset (Fin 4)).powersetCard 2`.
  - `ray_chaudhuri_wilson_repaired`: proves the sharp bound `#ℱ ≤ n.choose (ℱ.offDiag.image fun p ↦ #(p.1 ∩ p.2)).card` excluding diagonal pairs `F = F'`.

### 3. Sphere intersection-distance formula typo (`2-many_distances.tex:92`)

- **Compiled source**: In the proof of Lemma 7 (`2-many_distances.tex:92`), for binary vectors $y_1, y_2 \in \mathbb{F}_2^n$ of Hamming weight $r$ and supports $F_{y_1}, F_{y_2} \subseteq [n]$, the text writes $d_H(y_1, y_2) = 2(n - |F_{y_1} \cap F_{y_2}|)$.
- **Note**: For disjoint weight-$1$ vectors $y_1 = (1, 0, 0, 0)$ and $y_2 = (0, 1, 0, 0)$ in $\mathbb{F}_2^4$ ($n = 4$, $r = 1$), $d_H(y_1, y_2) = 2$, whereas $2(4 - |F_{y_1} \cap F_{y_2}|) = 2(4 - 0) = 8 \neq 2$. The exact relation has $r$ in place of $n$: $d_H(y_1, y_2) = 2(r - |F_{y_1} \cap F_{y_2}|)$.
- **Machine-checked counterexample & repair** ([ManyDistances.lean](Papers/arxiv_2510_10869/ManyDistances.lean)):
  - `not_binary_sphere_dist_formula_literal`: provides a counterexample to the literal formula at `n = 4`, `r = 1`.
  - `hammingDist_eq_two_mul_sub_card_inter`: proves `hammingDist y₁ y₂ = 2 * (r - #(supportFin y₁ ∩ supportFin y₂))` for all weight-`r` vectors `y₁, y₂ : Fin n → ZMod 2`.

### 4. Off-by-one distance in Claim 9 and $|\Delta(A)|$ (`3-rainbow.tex:25-30`, `3-rainbow.tex:52`)

- **Compiled source**: Claim 9 (`3-rainbow.tex:25-30`) states that for $1 \le i_1 < i_2 \le n + 1$, the constructed vectors $a_1, \dots, a_{n+1} \in [n+1]^n$ satisfy $\mathrm{dist}_H(a_{i_1}, a_{i_2}) = i_2$; line `3-rainbow.tex:52` then concludes $|\Delta(A)| = n$.
- **Note**: Vectors in $[n+1]^n$ have length $n$, so no pair of vectors can have Hamming distance $n + 1$ (violating the literal claim at $i_2 = n + 1$). Moreover, in `3-rainbow.tex:38-42` ($1$-based coordinates $1 \le j \le n$), at $j = i_2 \le n$ we have $(a_{i_2})_{i_2} = i_2 - i_2 = 0 = (a_{i_1})_{i_2}$, so $a_{i_1}$ and $a_{i_2}$ differ precisely on $1 \le j < i_2$, yielding $\mathrm{dist}_H(a_{i_1}, a_{i_2}) = i_2 - 1$ (equivalently `i₂.val` in $0$-based indexing `Fin (n + 1)`). Consequently, with $0 \in \Delta(A)$ included, $\Delta(A) = \{0, 1, \dots, n\}$ has cardinality $n + 1$ rather than $n$ (so at $n = 2$, $|\Delta(A_2)| = 3 \neq 2$).
- **Machine-checked counterexamples & repairs** ([Rainbow.lean](Papers/arxiv_2510_10869/Rainbow.lean)):
  - `not_clm_An_literal` and `not_clm_An_literal_two`: prove that for every $n \ge 1$, no family `a : Fin (n + 1) → Fin n → Fin (n + 1)` can satisfy `hammingDist (a i₁) (a i₂) = i₂.val + 1` for all `i₁ < i₂`.
  - `hammingDist_aVec`: proves `hammingDist (aVec n i₁) (aVec n i₂) = i₂.val` for all `i₁ < i₂`.
  - `aSet_card_hammingDistSet_succ_ne`: verifies `(Finset.hammingDistSet (aSet 2)).card = 3 ≠ 2` and `hammingDistSet_aSet` proves `Finset.hammingDistSet (aSet n) = Finset.Icc 0 n`.

### 5. Non-degeneracy and small-$n$ edge cases in Theorem 2 and Lemma 7 (`1-intro.tex:29-34`, `2-many_distances.tex:64-71`, `2-many_distances.tex:120-158`)

- **Note**: In `lem_binary_large_set_many_distances` (Lemma 7) and `thm_large_set_many_distances` (Theorem 2), explicit guards `S.Nonempty` and `1 ≤ n` ensure the logarithms $\log |S|$ and $\log(2nq)$ are well-defined. For the boundary case $q = 2$ and $n \in \{1, 2\}$ (where $n(q - 1) \le 2$ does not satisfy the $n > 2$ hypothesis of Lemma 7), `thm_large_set_many_distances` handles the bound directly using $|S| \le 2^n \le 4 \le 2nq$ and $|\Delta(S)| \ge 1$.

## Source & Attribution

- **Title**: *A note on the distinct distances problem over finite fields*
- **Author(s)**: Nataly Brukhim, Ariel Bruner, Orit E. Raz
- **Copyright**: Copyright © 2025 Nataly Brukhim, Ariel Bruner, Orit E. Raz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10869 (`arXiv:2510.10869v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**: Every construction, lemma, and theorem of `arXiv:2510.10869` (`Intro.lean`, `SimplexCodes.lean`, `ManyDistances.lean`, and `Rainbow.lean`, including the Section 1 restatements `xu_ge_2020`, `xu_ge_2020_primePow`, and `xu_ge_2020_posDist` of Xu and Ge (2020) via `Finset.xu_ge_hammingDistSet`) is proved completely without `sorry` and strictly under standard Lean axioms.
- **Source statement repairs**: Literal off-by-one and indexing discrepancies discovered during formalization are documented with machine-checked counterexamples and amended theorems in `## Formalization Notes`.

## Module Map

All formal declarations reside inside `namespace Papers.arxiv_2510_10869`.

| Module | Source Section | Key Declarations | Axiom Footprint |
|:--- |:--- |:--- |:--- |
| [Intro.lean](Papers/arxiv_2510_10869/Intro.lean) | Section 1 (`1-intro.tex`) | `xu_ge_2020`, `xu_ge_2020_primePow`, `xu_ge_2020_posDist`, `card_hammingDistSet_ge_choose_two_maxRainbowCard`, `card_hammingPosDistSet_ge_choose_two_maxRainbowCard`, `intro_domain_witness` | Standard Lean axioms |
| [SimplexCodes.lean](Papers/arxiv_2510_10869/SimplexCodes.lean) | Section 2 (`2-many_distances.tex:2-58`) | `hammingPosDistSet_linearCode_eq_weights`, `simplexCodeFin`, `card_simplexCodeFin`, `hammingNorm_eq_of_mem_simplexCodeFin`, `concatSimplexCode`, `thm_exist_few_distances`, `thm_exist_few_distances_primePow`, `binarySimplexEmb` | Standard Lean axioms |
| [ManyDistances.lean](Papers/arxiv_2510_10869/ManyDistances.lean) | Section 3 (`1-intro.tex:29-34`, `2-many_distances.tex:61-158`) | `not_thm_frankl_wilson_literal`, `ray_chaudhuri_wilson_repaired`, `not_binary_sphere_dist_formula_literal`, `hammingDist_eq_two_mul_sub_card_inter`, `lem_binary_large_set_many_distances`, `thm_large_set_many_distances`, `thm_large_set_many_distances_fintype`, `many_distances_domain_witness` | Standard Lean axioms |
| [Rainbow.lean](Papers/arxiv_2510_10869/Rainbow.lean) | Section 4 (`1-intro.tex:65-80`, `3-rainbow.tex:1-176`) | `aVec`, `aSet`, `not_clm_An_literal`, `hammingDist_aVec`, `maxRainbowCard_aSet`, `gapSet`, `thm_gap`, `thm_erdos1941problem`, `thm_existence_huge_rainbow`, `coordLe`, `permChain`, `lem_pigeonhole`, `thm_komlos1975linear`, `thm_large_set_large_rainbow`, `rainbow_domain_witness` | Standard Lean axioms |
| [../arxiv_2510_10869.lean](Papers/arxiv_2510_10869/) | Root export | Public re-export of `Intro`, `SimplexCodes`, `ManyDistances`, `Rainbow` | Standard Lean axioms |

## Upstream Infrastructure Reused

- `PaperLib.InformationTheory.Coding.ProjectiveHamming`: `TauCeti.simplexCode`, `TauCeti.projectiveEvalLinearMap`, `TauCeti.hammingNorm_projectiveEvalLinearMap`, `Projectivization.card_of_finrank`.
- `PaperLib.Combinatorics.HammingDistance.Basic`: `Finset.hammingDistSet`, `Finset.hammingPosDistSet`, `Finset.IsRainbow`, `Finset.maxRainbowCard`, `Finset.zeroPadEmb`, `Finset.maxRainbowCard_choose_two_le_card_hammingDistSet`.
- `PaperLib.Combinatorics.HammingDistance.XuGe`: `Finset.xu_ge_hammingDistSet`, `Finset.xu_ge_hammingPosDistSet` (used solely in `Intro.lean`).
- `PaperLib.Combinatorics.SetFamily.LinearAlgebra`: `Finset.card_le_choose_of_sized_isIntersectingOf` (Ray–Chaudhuri–Wilson uniform $L$-intersecting theorem).
- `PaperLib.Combinatorics.Additive.SidonExtraction`: `Finset.erdos_turan_sidon_asymptotic`, `Finset.exists_subset_isAddSidon_card_ge`, `Finset.komlos_sulyok_szemeredi_sidon`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_10869
lake exe axioms --module Papers.arxiv_2510_10869
```
