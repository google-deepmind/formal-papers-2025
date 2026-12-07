# Dice periodic groups (`arXiv:2504.00838`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Victor Petrogradsky, *Dice periodic groups* (`arXiv:2504.00838`),
proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Formalization Notes

Notes on minor statement and proof discrepancies observed while formalizing Victor Petrogradsky,
*Dice periodic groups* (`arXiv:2504.00838`, compiled source
`dice-3.tex`, lines 1–794). None of the numbered theorems, lemmas,
or corollaries (`Lemma 1`–`Corollary 8`) requires weakening; all numbered results hold as stated.

### 1. Remark 2, item 3 (`dice-3.tex`, line 728, `arXiv:2504.00838`)

- **Source text**: "If we want to have a lucky dice roll at step $i$, then case
  $H_{i+1} := \mathbf{C}_2^2$ is not acceptable."
- **Observation**: This holds whenever $N_{i+2} \ge 2$ (for example in constant-rank constructions
  or whenever rank-$1$ cubes such as $H_{i+2} = \mathbf{C}_2$ are excluded in a $2$-group), because
  $\mathbf{C}_2^2 \setminus \{1\}$ contains only one element outside the two coordinate axes, so any
  set $Y_{i+1}$ of size $N_{i+2} \ge 2$ must intersect at least one axis and condition **DD** fails.
  However, without restricting $N_{i+2}$, taking $N_{i+2} = 1$ (for instance $H_0 = \mathbf{C}_3^2$,
  $H_1 = \mathbf{C}_2^2$, $H_2 = \mathbf{C}_3$) with $Y_0 = \{(1,0), (0,1)\}$ and
  $Y_1 = \{(1,1)\}$ yields a valid dice roll satisfying **DDmin** (and hence **D**) at step $0$.
- **Lean formalization**:
  - Qualified impossibility (`N_{i+2} ≥ 2`): `Papers.arxiv_2504_00838.not_isLuckyDD_of_c2Sq_of_two_le_N`
    in `Papers/arxiv_2504_00838/Dice/PeriodicSelfSimilar.lean`.
  - Compiling counterexample (`N_2 = 1`): `Papers.arxiv_2504_00838.c2SqLuckyCounterexample` and
    `Papers.arxiv_2504_00838.c2SqLuckyCounterexample_spec` in
    `Papers/arxiv_2504_00838/Dice/PeriodicSelfSimilar.lean`.

### 2. Condition **DDmax-1** (`dice-3.tex`, lines 574–575, `arXiv:2504.00838`)

- **Source text**: "We require that all $(p_i - 1)$-dimensional faces of the next cube $H_{i+1}$
  passing through $1_{i+1}$ have no points of $Y_{i+1}$."
- **Observation**: Since $d_i \le \min(p_i - 1, N_{i+1})$, requiring all $(p_i - 1)$-dimensional
  coordinate faces of $H_{i+1}$ to avoid $Y_{i+1}$ is equivalent to requiring all coordinate faces
  of dimension $\le p_i - 1$ to avoid $Y_{i+1}$ whenever $p_i - 1 \le N_{i+1}$ (proved in
  `isLuckyDDMax1_iff_card_eq` in `Dice/Defs.lean`). If $p_i - 1 > N_{i+1}$, then $H_{i+1}$ contains
  no $(p_i - 1)$-dimensional coordinate faces at all, so quantifying strictly over faces of exact
  dimension $p_i - 1$ would hold vacuously and would not imply **DDmax**. Formulating
  `IsLuckyDDMax1` over coordinate faces of dimension $\le p_i - 1$ matches the intended meaning on
  $p_i - 1 \le N_{i+1}$ and preserves the full implication chain
  `IsLuckyDDMax1 → IsLuckyDDMax → IsLuckyDD → IsLuckyD` unconditionally.

### 3. Proof Display Notes in Theorem 7 (`dice-3.tex`, lines 618 and 661, `arXiv:2504.00838`)

The statement of Theorem 7 is unaffected; two minor typographical adjustments are made
in its formalized proof (`Papers/arxiv_2504_00838/Dice/Periodicity.lean`):

- **Syllable exponent bound (eq. (22), line 618)**: The proof writes
  $g = h v_{\gamma_1}^{n_1} \cdots v_{\gamma_m}^{n_m}$ with $1 \le n_j < p_1$. When the prime set
  $P$ contains more than one prime, the directed element $w_1$ has order dividing
  $q = \prod_{p \in P} p$ (eq. (19), line 529) rather than $p_1$ (for instance, in
  `multiPrime23DiceRoll` one has $p_1 = 2$ while $3 \mid \mathrm{ord}(w_1)$, verified in
  `multiPrime23DiceGroup_infinite_selfSimilar_periodic`). Using integer exponents $n_j \in \mathbb{Z}$
  with $v_{\gamma_j}^{n_j} \ne 1$ makes the reduced presentation and the entire induction exact
  (matching line 706, which already concludes $g^q = 1$).
- **Conjugation sign (line 661)**: To shift an $h$-coset $\alpha\langle h\rangle$ to $\langle h\rangle$,
  conjugating by $\alpha^{-1}$ (rather than $\alpha$, which coincides with $\alpha^{-1}$ when
  $p_1 = 2$) yields $\tilde g := g^{\alpha^{-1}}$ whose syllable indices lie in $\langle h\rangle$
  for every prime $p_1$.

## Source & Attribution

- **Title**: *Dice periodic groups*
- **Author(s)**: Victor Petrogradsky
- **Copyright**: Copyright © 2025 Victor Petrogradsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00838 (`arXiv:2504.00838v1`); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC-BY-4.0`) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) for the Lean 4 formalization code and documentation (matching `formalization.yaml`).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Compiled source**: `dice-3.tex` (lines 1–794, up to
  `\end{document}`). All 8 numbered theorems, lemmas, and corollaries, together with the concrete
  constructions and obstructions in Remark 2, are formalized unconditionally under standard Lean
  axioms.
- **Indexing convention**: Spherically homogeneous tree levels are $0$-indexed in Lean (`i : ℕ`
  corresponds to level $i + 1$ in the source paper, so `R.group = R.groupAt 0` corresponds to
  $G = G_1$).
- **Figure 1 (`cube.mps`)**: The external MetaPost figure `cube.mps` was not included in the
  arXiv source archive; however, the identification of the cube vertices $X = \{0,\dots,7\}$ with
  $H = \langle a, b, c \rangle \cong \mathbf{C}_2^3$ is explicitly specified in `dice-3.tex`
  (line 302: $\{h_0,\dots,h_7\} = \{1,a,b,ab,c,ac,bc,abc\}$ with ${}^h 0 = k$), which uniquely
  determines the action of $a, b, c$ and the directed automorphism $w$.
- **Reusable tree-automorphism foundations**: Automorphisms of regular rooted trees use
  `TreeAut` (`PaperLib.GroupTheory.GroupAction.RootedTree.Basic`) and `TreeAut.IsSelfSimilar`
  (`PaperLib.GroupTheory.GroupAction.RootedTree.SelfSimilar`); automorphisms of spherically
  homogeneous rooted trees are formalized in
  `PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous`
  (`TreeAut.SphericalTreeAut`).

## Statement Correspondence

All paper declarations live inside `namespace Papers.arxiv_2504_00838` and are re-exported from
`Papers/arxiv_2504_00838.lean`.

| Paper item (`dice-3.tex`) | Lean module | Main Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2 setup: $H \cong \mathbf{C}_2^3$, $\bar H \cong \mathbf{C}_2^2$, $w$, $G = \langle w,a,b,c \rangle$, self-similarity, $w_k$ (L214–309) | `Tetrahedron/Defs.lean` | `cubeGroupH_mulEquiv`, `kleinSubgroup_mulEquiv`, `tetraW`, `tetraGroup`, `isSelfSimilar_tetraGroup`, `wConj`, `restrictLetter_wConj` |
| Lemma 1 (L257–274): $A = \langle a, w \rangle \cong \mathbf{D}_8$ and presentation | `Tetrahedron/Subgroups.lean` | `subgroupAW_mulEquiv`, `subgroupAW_card`, `existsUnique_dihedral4Hom` |
| Lemma 2 (L275–290): $B = \langle a, b, w \rangle \cong \mathbf{C}_2^2 \rightthreetimes \mathbf{D}_8^2$ | `Tetrahedron/Subgroups.lean` | `dihedralFlip`, `subgroupBAction`, `subgroupB_mulEquiv`, `subgroupB_card` |
| Corollary 3 (L294–296): proper subsets of $\{w,a,b,c\}$ generate finite $2$-groups | `Tetrahedron/Subgroups.lean` | `proper_subset_generators_finite_isPGroup_two` |
| Lemma 4 (L310–315): $w_k, w_s$ commute for different tetrahedrons | `Tetrahedron/Subgroups.lean` | `commute_wConj_of_not_sameTetra` |
| Lemma 5 (L317–337): $\langle w_k, w_s \rangle$ is a finite $2$-group of exponent $4$ | `Tetrahedron/Subgroups.lean` | `wPairSubgroup_finite_isPGroup_two`, `wPairSubgroup_pow_four` |
| Theorem 6 (L339–410): $G$ is an infinite $2$-group | `Tetrahedron/Periodicity.lean` | `isPGroup_two_tetraGroup`, `infinite_tetraGroup`, `tetraGroup_infinite_isPGroup_two` |
| Subsection 3.1 (L427–500): spherically homogeneous trees, sections, wreath isomorphism | `PaperLib/.../SphericallyHomogeneous.lean` | `TreeAut.SphericalTreeAut`, `TreeAut.SphericalTreeAut.wreathMulEquiv`, `TreeAut.SphericalTreeAut.blockHom` |
| Subsections 3.2–3.3 (L501–586): dice groups $G_i, G$, orders (19), lucky roll hierarchy **D**–**DDmin** | `Dice/Defs.lean` | `DiceRoll`, `DiceRoll.directedAut`, `DiceRoll.group`, `DiceRoll.directedAut_pow_prod_primes`, `IsLuckyD`, `IsLuckyDD`, `IsLuckyDDMax`, `IsLuckyDDMax1`, `IsLuckyDDMin` |
| Theorem 7 (L592–707): dice groups with infinitely many lucky rolls are periodic with $P$-prime-product orders (and infinite, finitely generated) | `Dice/Periodicity.lean` | `diceGroup_periodic`, `diceGroupAt_periodic`, `diceGroup_periodic_of_isLuckyDDMin`, `diceGroup_infinite`, `diceGroup_fg` |
| Corollary 8 (L709–715): periodic dice construction with a lucky roll in the period is self-similar and periodic | `Dice/PeriodicSelfSimilar.lean`, `Dice/Corollaries.lean` | `DiceRoll.isSelfSimilar_periodic_diceGroup`, `periodic_diceGroup_selfSimilar_and_periodic`, `periodic_diceGroup_selfSimilar_and_periodic_of_lt` |
| Remark 2 (L717–732) & Section 2–3 bridge: concrete witnesses and $\mathbf{C}_2$ / $\mathbf{C}_2^2$ boundary analysis | `Dice/PeriodicSelfSimilar.lean`, `Dice/Corollaries.lean` | `tetraDiceGroup_mulEquiv_tetraGroup`, `c3SqDiceGroup_infinite_selfSimilar_pGroup_three`, `oscillatingC3DiceGroup_infinite_selfSimilar_pGroup_three`, `multiPrime23DiceGroup_infinite_selfSimilar_periodic`, `not_isLuckyD_of_p_eq_two_of_N_eq_one`, `not_isLuckyDD_of_c2Sq_of_two_le_N`, `c2SqLuckyCounterexample_spec` |

See `## Formalization Notes` for formalization notes on minor discrepancies observed in
Remark 2, condition **DDmax-1**, and the proof display of Theorem 7.
