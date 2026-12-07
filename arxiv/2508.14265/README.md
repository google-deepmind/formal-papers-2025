# Almost Maiorana–McFarland Bent Functions (`arXiv:2508.14265v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 formalization of Sadmir Kudin,
Enes Pasalic, Alexandr Polujan, Fengrong Zhang, and Haixia Zhao,
*"Almost Maiorana-McFarland Bent Functions"* (`arXiv:2508.14265v1`, DOI:
`10.1109/tit.2025.3614379`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero extra axioms.

## Formalization Notes

The notes below record mathematical and notational discrepancies identified while formalizing
Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang, and Haixia Zhao,
*"Almost Maiorana-McFarland Bent Functions"* (`arXiv:2508.14265v1`, DOI:
`10.1109/tit.2025.3614379`, compiled source
`Proper_GMMclass_REVISION_V6_no_color.tex`). Each substantive
discrepancy below is accompanied by a compiling counterexample on canonical carriers and a
repaired formal theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Coordinate-Generator Swap in Theorem 4.10 and Section 4.3 Lift (L952–966, L973–975)

- **Source location**: Theorem 4.10 (L952–966) and
  Section 4.3 (L973–975), relative to the four-concatenation definition in Section 2 (L380–381).
- **Note**: Section 2 (L380–381) defines the four-concatenation
  $f = f_1 \parallel f_2 \parallel f_3 \parallel f_4$ on $\mathbb{F}_2^{n+2}$ in big-endian
  order:
  $$f(x, 0, 0) = f_1(x),\quad f(x, 0, 1) = f_2(x),\quad f(x, 1, 0) = f_3(x),\quad f(x, 1, 1) = f_4(x).$$
  Under this indexing, adding $(a, 0, 1)$ swaps slices $(1 \leftrightarrow 2, 3 \leftrightarrow 4)$,
  whereas adding $(a, 1, 0)$ swaps slices $(1 \leftrightarrow 3, 2 \leftrightarrow 4)$.
  1. In Theorem 4.10, items (b) and (c) (L956–959) swap $(a, 1, 0)$ and $(a, 0, 1)$, and item (e)
     (L962–964) pairs $(a, 0, 1), (b, 1, 0)$ with the equations in which $a$ swaps
     $(1 \leftrightarrow 3, 2 \leftrightarrow 4)$ and $b$ swaps
     $(1 \leftrightarrow 2, 3 \leftrightarrow 4)$.
  2. Following Theorem 4.10(c), Section 4.3 (L973–975) writes
     $W = \langle \mathbb{F}_2^{m-1} \times \{0_{m+3}\}, (0_{2m+1}, 1) \rangle$ and defines the
     coordinate swap $B$ exchanging coordinate $x_m$ (index $m - 1$) with the final coordinate
     $y_{m+1}$ (index $2m + 1$). Under the big-endian indexing of L380–381, the generator that
     pairs $f_1 = f_3 = q$ and $f_2 = f_4 + 1 = g$ is $(0_{2m}, 1, 0)$ (index $2m$), so the
     corresponding swap into strict $\mathcal{GMM}_{m+2}$ exchanges index $m - 1$ with index $2m$.
  (Note: Corollary 3.12 at L672–692 and Theorem 4.8 at L938–939 quantify over $a, b$ without
  naming the lifted generators in $\mathbb{F}_2^{n+2}$, so both hold verbatim.)
- **Compiling counterexamples**:
  - `Papers.arxiv_2508_14265.erratum_thm49_literal_item_b_false` (`FourConcatMSubspaces.lean`):
    on $\mathbb{F}_2^2$, exhibits $f_1, f_2, f_3, f_4$, $V$, and $a = 0$ satisfying
    $D_v f_1 + D_v f_2^a = D_v f_3 + D_v f_4^a = 0$ for all $v \in V$, where adjoining $(0, 0, 1)$
    gives an $\mathcal{M}$-subspace while adjoining $(0, 1, 0)$ does not.
  - `Papers.arxiv_2508_14265.erratum_thm49_literal_item_e_false` (`FourConcatMSubspaces.lean`):
    on $\mathbb{F}_2^2$, exhibits $f_1, f_2, f_3, f_4$, $V$, and $a \ne b$ satisfying the L963–964
    equations, where adjoining $(a, 1, 0), (b, 0, 1)$ gives an $\mathcal{M}$-subspace while
    adjoining $(a, 0, 1), (b, 1, 0)$ does not.
  - `Papers.arxiv_2508_14265.erratum_sec43_literal_B_not_mem_gmmClass`
    (`SamePartitionConcat.lean`): at $m = 3$ with a $(P_1)$ permutation on $\mathbb{F}_2^3$, shows
    that precomposing $f = q \parallel g \parallel q \parallel (g + 1)$ with the literal swap of
    indices $2$ and $7$ fails to admit the canonical $3$-dimensional $\mathcal{M}$-subspace and
    therefore does not lie in strict $\mathcal{GMM}_5$.
- **Amended theorems**:
  - `Papers.arxiv_2508_14265.isMSubspace_fourConcat_of_finrank_eq_add_two_iff` and
    `Papers.arxiv_2508_14265.isMSubspace_evenFourConcat_of_finrank_eq_add_two_iff`
    (`FourConcatMSubspaces.lean`) align the generators $(a, 0, 1)$ and $(a, 1, 0)$ with big-endian
    four-concatenation.
  - `Papers.arxiv_2508_14265.isBentZMod2_and_mem_gmmClass_and_not_mem_mmCompletedClass_of_hasPropP1`
    (`SamePartitionConcat.lean`) swaps indices $m - 1$ and $2m$, landing in strict
    $\mathcal{GMM}_{m+2} \setminus \mathcal{M}^\#$ for all $m \ge 2$ (and inhabited for all
    $m \ge 3$ via Nyberg's inverse permutation).

---

### 2. Omitted $m \ge 2$ Hypothesis in Theorem 5.2 and Theorem 4.9 (L942–946, L1017–1023)

- **Source location**: Theorem 4.9 (L942–946; note that prose at
  L927 mentions $m \ge 3$, which is not repeated in the theorem statement) and Theorem 5.2
  (L1017–1023).
- **Note**: At $m = 1$, $\mathbb{F}_2^1$ contains no pair of linearly independent vectors,
  so $\pi = \mathrm{id} : \mathbb{F}_2^1 \to \mathbb{F}_2^1$ is a permutation that satisfies
  property $(P_1)$ vacuously. However:
  1. In Theorem 5.2, $1 \in \mathbb{F}_2^1$ is a nonzero linear structure of $\mathrm{id}$, and
     $f(x, y) = xy$ admits $\{0_1\} \times \mathbb{F}_2^1 \ne \mathbb{F}_2^1 \times \{0_1\}$ as a
     second $1$-dimensional $\mathcal{M}$-subspace.
  2. In Theorem 4.9, $A(x_1, y_1) = (y_1, x_1)$ fixes the $0$-dimensional subspace
     $\{0_2\} \le \mathbb{F}_2^1 \times \{0_1\}$ while not fixing $\mathbb{F}_2^1 \times \{0_1\}$,
     yet $g = q \circ A = q$, so $q \parallel g \parallel q \parallel (g + 1)$ belongs to
     $\mathcal{M}^\#$ on $\mathbb{F}_2^4$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2508_14265.erratum_thm52_m_eq_one_false` (`UniqueMSubspace.lean`, backed by
    `BooleanFunction.hasPropP1_id_fin_one_and_exists_ne_canonicalEqualMSubspace`).
  - `Papers.arxiv_2508_14265.erratum_thm48_m_eq_one_false` (`SamePartitionConcat.lean`).
- **Amended theorems**: Adding the explicit hypothesis $2 \le m$ (vacuous at $m = 2$ by
  `BooleanFunction.not_hasPropP1_of_bijective_fin_two` and jointly inhabited for all $m \ge 3$ via
  `BooleanFunction.exists_bijective_hasPropP1`) yields
  `Papers.arxiv_2508_14265.unique_mSubspace_and_noLinearStructures_of_hasPropP1`
  (`UniqueMSubspace.lean`) and
  `Papers.arxiv_2508_14265.evenFourConcat_not_mem_mmCompletedClass_of_hasPropP1`
  (`SamePartitionConcat.lean`).

---

### 3. Intermediate Uniqueness Claim and Hypothesis (c) Quantifier in Theorem 5.7 (L1101–1157)

- **Source location**: Theorem 5.7 (L1101–1157).
- **Discrepancies**:
  1. **Hypothesis (c) quantifier (L1108)**: The statement writes
     $\sigma_1(y) \ne \sigma_2(y + u)$, $\sigma_1(y) \ne \sigma_3(y + u)$,
     $\sigma_2(y) \ne \sigma_3(y + u)$ for any $u \in \mathbb{F}_2^m$ without quantifying $y$.
     Interpreting this pointwise for all $y$ would contradict bijectivity of $\sigma_1 + \sigma_2$
     at $u = 0$ (since $0$ lies in the range of $\sigma_1 + \sigma_2$). The proof at L1120–1128
     uses function inequality: for every $u \in \mathbb{F}_2^m$, $\sigma_1 \ne \sigma_2^u$,
     $\sigma_1 \ne \sigma_3^u$, and $\sigma_2 \ne \sigma_3^u$.
  2. **Intermediate uniqueness of $\mathbb{F}_2^m \times \{0_{m+2}\}$ (L1112, L1119–1156)**:
     Under hypotheses (a), (b), and (c) (with function inequality), the proof at L1120–1155
     correctly rules out every $(m + 1)$-dimensional $\mathcal{M}$-subspace of $f$, so
     $\dim W \le m$ for every $\mathcal{M}$-subspace $W$ of $f$ and **when $f$ is bent,
     $f \notin \mathcal{M}^\#$ holds unconditionally**. However, the proof does not rule out a
     second $m$-dimensional $\mathcal{M}$-subspace of $f$ arising from a common
     $(m - 1)$-dimensional $\mathcal{M}$-subspace $V'$ of $f_1, \dots, f_4$ via a one-bit
     extension (items (b)–(d) of Theorem 4.10, plus the $0$-dimensional item (e) when $m = 2$).
- **Compiling counterexample**:
  - `Papers.arxiv_2508_14265.erratum_thm56_uniqueness_false_m_eq_three`
    (`UniqueMSubspace.lean`): at $m = 3$, taking $\sigma_1(y) = y^6$ on $\mathbb{F}_{2^3}$,
    $\sigma_2(y_1, y_2, y_3) = (0, y_2, y_3)$ ($\deg(\sigma_2) = 1$, $\sigma_1 + \sigma_2$
    bijective), $\sigma_3 = \sigma_1 + (1, 0, 0)$, $\sigma_4 = \sigma_1 + \sigma_2 + \sigma_3$, and
    $h = 0$ satisfies $4$-to-$1$ regularity and hypotheses (a), (b), and (c), yet admits a second
    $3$-dimensional $\mathcal{M}$-subspace
    $\langle (\{0\} \times \mathbb{F}_2^2 \times \{0_3\}) \times \{(0, 0)\}, (0_6, 1, 0) \rangle \ne \mathbb{F}_2^3 \times \{0_5\}$.
- **Amended theorems and bent witness**:
  - `Papers.arxiv_2508_14265.thm56_finrank_le_and_not_mem_mmCompletedClass` proves the
    unconditional valid core ($\dim W \le m$ for all $\mathcal{M}$-subspaces $W$ of $f$, and
    $f \notin \mathcal{M}^\#$ whenever $f$ is bent).
  - `Papers.arxiv_2508_14265.thm56_unique_maximal_mSubspace_iff` states and proves the exact
    necessary and sufficient condition (for $m \ge 2$) under which
    $\mathbb{F}_2^m \times \{0_{m+2}\}$ is the unique $m$-dimensional $\mathcal{M}$-subspace of
    $f$.
  - `Papers.arxiv_2508_14265.exists_bent_thm56_unique_mSubspace_m_eq_four` constructs an
    explicit $m = 4$ bent witness on $\mathbb{F}_2^{10}$ jointly satisfying $2$-flat partition,
    bentness, hypotheses (a), (b), and (c), uniqueness of the $4$-dimensional $\mathcal{M}$-subspace
    $\mathbb{F}_2^4 \times \{0_6\}$, and $f \notin \mathcal{M}^\#$.

---

### 4. Minor Slip in Example 3.7 and Typographical Notes

- **Example 3.7 (L577)**: The prose at L577 briefly states that
  $f(x, y) = x \cdot \phi(y)$ (i.e. $h = 0$) is a bent function before introducing
  $f_h(x, y) = x \cdot \phi(y) + h(y)$ at L578. By Corollary 3.3 ($\operatorname{wt}(h) \ge 2^{m-1}$),
  $h = 0$ never gives a bent function (`not_isBentZMod2_ex37Phi_zero` in `ProperPartitions.lean`).
  At the same time, for every $h \in \mathcal{B}_5$ (including $h = 0$ and all $2^{24}$ bent
  choices of $h$), $f_h(x, y) = x \cdot \phi(y) + h(y)$ admits the unique $3$-dimensional
  $\mathcal{M}$-subspace $\mathbb{F}_2^3 \times \{0_5\}$ (`unique_mSubspace_ex37Phi`), so every
  bent $f_h$ lies in $\mathcal{GMM}_5 \setminus \mathcal{M}^\#$
  (`mem_gmmClass_diff_mmCompletedClass_of_isBentZMod2_ex37Phi`, with explicit bent witness
  `ex37_mem_gmmClass_diff_mmCompletedClass`).
- **Minor typographical slips in domain notation** (silently normalized to the intended types):
  - L608 (Theorem 3.10): writes $h_i : \mathbb{F}_2^m \to \mathbb{F}_2$ instead of
    $h_i : \mathbb{F}_2^{m+1} \to \mathbb{F}_2$ (used at L609).
  - L1028 (Theorem 5.3): writes $y \in \mathbb{F}_2^{m-k}$ instead of $y \in \mathbb{F}_2^{m+k}$
    in the final clause.
  - L1102 (Theorem 5.7): writes $y' = (y, y_{m+1}, y_{m+1})$ instead of
    $y' = (y, y_{m+1}, y_{m+2})$, and $f_i \in \mathcal{B}_m$ instead of
    $f_i \in \mathcal{B}_{2m}$.

## Source & Attribution

- **Title**: *Almost Maiorana-McFarland Bent Functions*
- **Author(s)**: Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang, Haixia Zhao
- **Copyright**: Copyright © 2025 Sadmir Kudin, Enes Pasalic, Alexandr Polujan, Fengrong Zhang, Haixia Zhao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.14265v1 (`arXiv:2508.14265v1`); DOI: https://doi.org/10.1109/tit.2025.3614379; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

Compiled source file: `Proper_GMMclass_REVISION_V6_no_color.tex` (`arXiv:2508.14265v1`).

## Scope

- **Discrepancies**: Three substantive source discrepancies (big-endian coordinate-generator swap
  in Theorem 4.10 and the Section 4.3 lift, the omitted $m \ge 2$ hypothesis in Theorems 4.9 and
  5.2, and the intermediate uniqueness claim plus hypothesis (c) quantifier in Theorem 5.7) and
  minor typographical notes (including $h = 0$ in Example 3.7) are documented in
  `## Formalization Notes`, each backed by a compiling counterexample and a repaired
  theorem.
- **Computational surveys**: Section 4.2's empirical Mathematica/Magma enumeration counts
  ($4\,960$ decompositions, $3\,785$ proper ones, $588$ EA-inequivalent classes, and $> 2^{78}$
  bent functions via automorphism-group orders) are computer-search reports; we formalize the
  underlying mathematical framework (the disjointness-graph clique characterization, the greedy
  three-point flat step, and the explicit $8$-variable bent function outside $\mathcal{M}^\#$).

## Supporting `PaperLib` Modules

The formalization builds directly on canonical `Mathlib` (`ZMod 2`, `Submodule`, `AffineSubspace`,
`SimpleGraph`, `GaloisField`, `Pi.Lex`, `hammingNorm`) and `PaperLib` Boolean-function leaves:

- `PaperLib/Combinatorics/BooleanFunction/DirectionalDerivative.lean`: Walsh–Hadamard
  transforms, bentness and duals, regular-fiber and balancedness criteria, first/second
  directional derivatives, linear structures, algebraic degree, and EA-equivalence.
- `PaperLib/Combinatorics/BooleanFunction/FourConcatenation.lean`: big-endian vectorial and
  Boolean four-concatenation $f_1 \parallel f_2 \parallel f_3 \parallel f_4$, slice directional
  derivatives, and the dual-sum bentness characterization.
- `PaperLib/Combinatorics/BooleanFunction/MaioranaMcFarland.lean`: $\mathcal{M}$-subspaces,
  $\mathcal{M}$, $\mathcal{M}^\#$, $\mathcal{GMM}_{m+k}$, $\mathcal{GMM}_{m+k}^\#$, Carlet's
  and Dillon's criteria, properties $(P_1)$ and $(P_1^*)$, and Nyberg's inverse permutation on
  $\mathbb{F}_{2^m}$ ($m \ge 3$).

## Module Layout & Source Correspondence

All paper declarations live in `namespace Papers.arxiv_2508_14265` and are re-exported by
`Papers/arxiv_2508_14265.lean`.

| Module | Paper Sections & Results | Key Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Section 2: Lemma 2.1, Defs 2.2–2.3, Rem 2.4, Props 2.5–2.6 (incl. Logachev iff); shared $\mathcal{GMM}_{m+1}$ & $2$-flat carriers | `dillon_mem_mmCompletedClass_iff`, `isBentZMod2_evenMMForm_iff_regular_and_fiber_walsh`, `carlet_mem_gmmCompletedClass_iff`, `almostMMForm`, `IsTwoFlatPartition`, `IsProperTwoFlatPartition`, `IsTrivialTwoFlatPartition` |
| `AlmostBentCharacterization.lean` | Section 3.1: Thm 3.1, $4$-to-$1$ permutation extension, Cor 3.3, Thm 3.4, Rem 3.5, Cor 3.6, Rem 3.9 | `isBentZMod2_almostMMForm_iff`, `exists_bijective_extension_of_isRegularFiber_four`, `hammingNorm_bounds_of_isBentZMod2_almostMMForm`, `bentDualZMod2_almostMMForm`, `card_isOddWeightSelector`, `card_bent_almostMMForm_eq`, `walshHadamardInt_almostMMForm_mem_five_values` |
| `FourConcatMSubspaces.lean` | Thm 4.10 (repaired + Note 1 disproofs), Cor 3.12, Thm 4.8 | `isMSubspace_fourConcat_of_finrank_eq_add_two_iff`, `erratum_thm49_literal_item_b_false`, `erratum_thm49_literal_item_e_false`, `evenFourConcat_not_mem_mmCompletedClass_iff`, `evenFourConcat_ghg_add_one_mem_mmCompletedClass_iff` |
| `ProperPartitions.lean` | Sections 4.1–4.2 & Ex 3.7, Rem 3.8, Ex 4.3: Prop 4.1, Cor 4.4, Ex 4.5, Rem 4.6, Ex 4.7, clique & greedy flat, L920 bent witness | `almostMMForm_mem_mmCompletedClass_of_isNonProperTwoFlatPartition`, `exists_three_mSubspaces_of_isTrivialTwoFlatPartition`, `ex45_mem_mmCompletedClass`, `isProperTwoFlatPartition_prodOneFlatPartition`, `twoFlatDisjointGraph`, `ex37_mem_gmmClass_diff_mmCompletedClass`, `ex48_mem_gmmClass_diff_mmCompletedClass` |
| `SamePartitionConcat.lean` | Sections 3.2 & 4.3: Thm 3.10, Rem 3.11, Thm 3.13, Thm 4.9 + $\mathcal{GMM}_{m+2}$ lift + Formalization notes 1b/2, Cor 3.14, Ex 3.15 | `isBentZMod2_evenFourConcat_almostMMForm_iff`, `isBentZMod2_evenFourConcat_almostMMForm_iff_fiberMatrix`, `exists_bent_evenFourConcat_mem_mmCompletedClass_of_gmmClass`, `evenFourConcat_not_mem_mmCompletedClass_of_hasPropP1`, `exists_evenFourConcat_mem_mmCompletedClass_slice_not_mem`, `isBentZMod2_and_mem_mmCompletedClass_evenFourConcat_ex315` |
| `UniqueMSubspace.lean` | Sections 5.1–5.2: Eq. (5.1), Def 5.1, Thms 5.2–5.3, Rems 5.4–5.5, Ex 5.6, Thm 5.7 + Note 3 & bent $m = 4$ witness | `unique_mSubspace_and_noLinearStructures_of_hasPropP1`, `unique_maximal_mSubspace_evenMMForm_iff`, `hasPropP1Star_vecFourConcat_two_perm`, `unique_maximal_mSubspace_ex55Phi`, `thm56_finrank_le_and_not_mem_mmCompletedClass`, `erratum_thm56_uniqueness_false_m_eq_three`, `thm56_unique_maximal_mSubspace_iff`, `exists_bent_thm56_unique_mSubspace_m_eq_four` |
| `CoordinateProjection.lean` | Section 5.3: Thm 5.8, Cor 5.9, Ex 5.10, Prop 5.11, Ex 5.12, Rem 5.13 | `isRegularFiber_and_hasPropP1Star_of_balanced_of_iInf_constDerivSubspace`, `hasPropP1Star_coordProj_of_bijective`, `not_isBentZMod2_almostMMForm_ex59Phi`, `almostMMForm_mem_mmClass_iff`, `almostMMForm_ex511_mem_mmClass`, `exists_bent_and_forall_mem_mmCompletedClass_of_affineEquiv` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2508_14265
lake exe axioms --module Papers.arxiv_2508_14265
```
