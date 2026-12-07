# On Algebras of Conjugacy Classes of Symmetric Groups with Respect to Young Subgroups (`arXiv:2509.07148v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to the compiled LaTeX source `hurwitz.tex` of
Yury A. Neretin, *On algebras of conjugacy classes of symmetric groups with respect to Young
subgroups*, `arXiv:2509.07148v1` (2025). Notably, the two missing multinomial factors in Section 8
cancel in the Section 9 ratio, so the **Main Theorem** (Section 9, `hurwitz.tex:716-728`) holds
**verbatim** as printed in the paper.

---

### 1. Section 8, Eq. (2) (`hurwitz.tex:679-682`): Order of $Y$ vs. $N!$ in Class Cardinality

#### Source statement (`arXiv:2509.07148v1`, `hurwitz.tex:676-682`)

For a neck mess $\theta$ with $m_j$ beads of each color $\gimel_j$ ($N = \sum m_j$) and the
corresponding $Y(\{m_j\})$-conjugacy class $\Gamma[\theta] \subseteq S_N$, Eq. (2)
writes:
$$\#\Gamma[\theta] = \frac{N!}{\#\mathrm{Aut}(\theta)}.$$

#### Mathematical discrepancy and repair

Because $\Gamma[\theta]$ is a conjugation orbit of the **Young subgroup** $Y(\{m_j\}) =
\prod_{j=1}^\psi S_{m_j}$ (of order $\prod_{j=1}^\psi m_j!$) rather than of the full symmetric
group $S_N$ (of order $N!$), and the stabilizer $Z_Y(g)$ of any $g \in \Gamma[\theta]$ inside $Y$
is canonically isomorphic to $\mathrm{Aut}(\theta)$
(`youngCentralizerMulEquivNeckMessAut`), the orbit-stabilizer theorem gives
$$\#\Gamma[\theta] = \frac{\#Y(\{m_j\})}{\#\mathrm{Aut}(\theta)}
  = \frac{\prod_{j=1}^\psi m_j!}{\#\mathrm{Aut}(\theta)}.$$
The printed numerator $N!$ agrees with $\prod_{j=1}^\psi m_j!$ only when a single color is
nonempty ($\psi = 1$, i.e., $Y = S_N$).

#### Concrete counterexample ($N = 2, m_0 = m_1 = 1$)

Take $\Omega = \{0, 1\}$ with two distinct colors $\mathrm{color} = \mathrm{id}: \mathrm{Fin}\,2
\to \mathrm{Fin}\,2$ ($m_0 = 1, m_1 = 1, N = 2$), so $Y = S_1 \times S_1 = \{1\}$ has order
$1! \cdot 1! = 1$. Let $\theta$ be the neck mess of the identity permutation $1 \in S_2$ (two
1-bead necklaces of distinct colors $0$ and $1$). Then $\#\mathrm{Aut}(\theta) = 1$ and
$\Gamma[\theta] = \{1\}$ has cardinality $1$, whereas $N! / \#\mathrm{Aut}(\theta) = 2! / 1 = 2
\neq 1$.

- **Amended theorems**: `Papers.arxiv_2509_07148.card_youngConjugacyClassOfNeckMess_mul_autCard`
  and `Papers.arxiv_2509_07148.card_youngConjugacyClassOfNeckMess_eq_div`
  (`CycleCorrespondence.lean`).
- **Formalized counterexample**: `Papers.arxiv_2509_07148.counterexample_unamended_eq2`
  (`ColoredHurwitz.lean`).

---

### 2. Section 8, Observation 4 (`hurwitz.tex:690-700`): Color-Preserving vs. Arbitrary Chamber Labelings

#### Source statement (`arXiv:2509.07148v1`, `hurwitz.tex:660-700`)

Lines 660–666 define $\widehat{\mathbf{Kop}}_{\{m_j\}}[\lambda,\mu,\nu]$ as the set of colored
surfaces in $\mathbf{Kop}_{\{m_j\}}[\lambda,\mu,\nu]$ whose chambers are labeled by $1, 2, \dots,
N$ (giving Eq. (1) with prefactor $N!$). Observation 4
then states a canonical bijection between $\widehat{\mathbf{Kop}}_{\{m_j\}}[\lambda,\mu,\nu]$ and
the set of triples $(u, v, w) \in \Gamma[\lambda] \times \Gamma[\mu] \times \Gamma[\nu]$ such that
$w = v u$.

#### Mathematical discrepancy and repair

For a permutation $u \in S_N$ on the fixed colored set $(\Omega, \mathrm{color})$ (where $\Omega =
\bigsqcup_j \Omega_j$ has fixed color fibers $\Omega_j$ of sizes $m_j$), membership $u \in
\Gamma[\lambda]$ requires each cycle of $u$ on $\Omega$ — read in the **fixed coloring of
$\Omega$** — to realize the necklace colors of $\lambda$. Under Observation 2, an arbitrary
bijection from the $N$ chambers of a colored surface $\mathcal{H}^\circ$ onto $\Omega =
\{1,\dots,N\}$ need not send $\gimel_j$-colored chambers to $\Omega_j$: there are $N!$ arbitrary
bijections per trivial-automorphism surface, versus $\#Y = \prod_j m_j!$ **color-preserving**
bijections sending $\gimel_j$-colored chambers onto $\Omega_j$. Consequently:

1. **Arbitrary $\{1,\dots,N\}$ chamber labelings** (`ArbLabeledColoredSurfaceWithProfile` in
   `ArbitraryLabelings.lean`) satisfy Eq. (1) verbatim with factor $N!$
   (`eq1_card_arbLabeledSurfaceWithProfile`), and are in bijection with quadruples $(u, v, w,
   \mathrm{col}')$ where $\mathrm{col}' : \{1,\dots,N\} \to \{1,\dots,\psi\}$ ranges over all
   $\binom{N}{m_1,\dots,m_\psi} = N! / \#Y$ colorings of $\{1,\dots,N\}$ with multiplicities $m_j$.
2. **Color-preserving chamber labelings** onto $(\Omega, \mathrm{color})$
   (`ColorLabeledSurfaceWithProfile` in `ColoredSurfaces.lean`) are in canonical bijection with
   $\{(u, v, w) \in \Gamma[\lambda] \times \Gamma[\mu] \times \Gamma[\nu] : w = v u\}$
   (`observation4_colorLabeled_equiv_triples`) and satisfy the orbit-stabilizer sum with prefactor
   $\#Y = \prod_j m_j!$ (`card_colorLabeledSurfaceWithProfile_eq_sum`).
3. Because both $\#\widehat{\mathbf{Kop}}$ and $\#\Gamma[\nu]$ acquire the same factor $\#Y / N!$ when passing from
   arbitrary labelings to color-preserving labelings (`card_arbLabeled_mul_youngSubgroup`), their
   ratio in Section 9 is unchanged, so the **Main Theorem** (`main_theorem_youngClassSum_mul`)
   holds verbatim as stated.

#### Concrete counterexample ($N = 2, m_0 = m_1 = 1, \lambda = \mu = \nu = [1]$)

With $\Omega = \mathrm{Fin}\,2$, $\mathrm{color} = \mathrm{id}$ ($m_0 = m_1 = 1$), and $\theta$ the
neck mess of $1 \in S_2$, we have $\Gamma[\theta] = \{1\}$, so the triple set $\{(u, v, w) \in
\Gamma[\theta]^3: w = v u\} = \{(1, 1, 1)\}$ has cardinality $1$ (matching
`ColorLabeledSurfaceWithProfile`, which has cardinality $1$). By contrast, the unique unlabeled
colored surface in $\mathbf{Kop}_{(1,1)}[\theta,\theta,\theta]$ (two disconnected sphere pillows,
one of chamber color $0$ and one of chamber color $1$, with trivial automorphism group) admits $2!
= 2$ distinct arbitrary $\{1, 2\}$-labelings (`ArbLabeledColoredSurfaceWithProfile` has cardinality
$2$), so no bijection exists between them.

- **Amended bijection & Eq. (1) counterpart**:
  `Papers.arxiv_2509_07148.observation4_colorLabeled_equiv_triples` and
  `Papers.arxiv_2509_07148.card_colorLabeledSurfaceWithProfile_eq_sum` (`ColoredSurfaces.lean`),
  paired with verbatim Eq. (1) in
  `Papers.arxiv_2509_07148.eq1_card_arbLabeledSurfaceWithProfile` (`ArbitraryLabelings.lean`).
- **Formalized counterexample**: `Papers.arxiv_2509_07148.counterexample_unamended_obs4`
  (`ColoredHurwitz.lean`).

---

### 3. Minor Typographical Notes (Non-Semantic)

The following minor typographical slips in `hurwitz.tex` (`arXiv:2509.07148v1`) do not affect the
mathematical statements when read in context and are recorded here for completeness:

- **Section 3 (`hurwitz.tex:437, 440`)**: in the wreath-product display for $\mathrm{Aut}(P)$, the
  second factor prints $\bigl(\mathrm{Aut}(r_1)\bigr)^{\alpha_2} \rtimes S_{\alpha_2}$ instead of
  $\bigl(\mathrm{Aut}(r_2)\bigr)^{\alpha_2} \rtimes S_{\alpha_2}$, and line 440 prints "acts on
  $\bigl(\mathrm{Aut}(r_1)\bigr)^{\alpha_2}$" instead of $\bigl(\mathrm{Aut}(r_l)\bigr)^{\alpha_l}$.
  Formalized with the indexed factor `TauCeti.WreathProduct (Necklace.Aut (r l)) (Fin (α l))` in
  `NeckMess.autOfBlocksMulEquiv`.
- **Section 7 & Figure 4 (`hurwitz.tex:564-573, 607-628`, `checker.6`, `checker.7`,
  `vertex.1`–`vertex.3`)**: in `Fig. 3.a` (`checker.6`), a chamber has `(+)` above `farUV`
  (`nearIR` top-left, `midIR` top-right) and `(-)` below `farUV` (`nearIR` bottom-left, `midIR`
  bottom-right). Gluing `checker.6` chambers by Section 6 (`hurwitz.tex:564-573`, `checker.7`:
  `u` sends `nearIR` `(+)` to `(-)`, `v` sends `midIR` `(-)` to `(+)`) gives the combinatorial
  two-step triangle-adjacency products `nearIRAdj ∘ farUVAdj` on `(-)` = `u`, `midIRAdj ∘ farUVAdj`
  on `(+)` = `v`, `midIRAdj ∘ nearIRAdj` on `(+)` = `v * u`, and `nearIRAdj ∘ midIRAdj` on `(-)` =
  `u * v`. In the induced planar surface orientation of `checker.6` (matching
  `TauCeti.PermutationTriple.ofTwo u v`), these correspond to counterclockwise `u` around
  `nearIR-farUV`, **counterclockwise** `v` around `midIR-farUV`, and **clockwise** `v * u` on
  `(+)`-triangles around `nearIR-midIR`, whereas Section 7 prose (`hurwitz.tex:612-624`) labels the
  latter two clockwise and counterclockwise; in Figure 4, `vertex.2` keeps the `checker.6` chamber
  orientation (`(+)` clockwise of each `farUV` ray) while drawing clockwise `v`-arrows crossing
  `midIR` from `(+)` to `(-)` (opposite to `hurwitz.tex:570-573` and `checker.7`), and `vertex.3`
  reflects chamber orientation (`(+)` counterclockwise of each `farUV` ray) and draws `midIR` with
  `[0 2.5]` dots so that `v * u` appears counterclockwise. All downstream arguments in Sections
  8–9 depend solely on the combinatorial two-step cycle permutations `u`, `v`, `v * u`, and `u * v`,
  verified in `observation3_cycles` (`CheckerSurfaces.lean`).
- **Section 8, Eq. (1) (`hurwitz.tex:672`) and Section 9 proof (`hurwitz.tex:732`)**:
  Eq. (1) writes $\frac{1}{\mathrm{Aut}(\mathcal{H}^\circ)}$ omitting `#` before
  $\mathrm{Aut}$ (present in the Main Theorem at line 726), and line 732 writes $\#\mathbf{Kop}$ in
  place of $\#\widehat{\mathbf{Kop}}$ in the numerator of the intermediate proof display.

## Source & Attribution

- **Title**: *On algebras of conjugacy classes of symmetric groups with respect to Young subgroups*
- **Author(s)**: Yury A. Neretin
- **Copyright**: Copyright © 2025 Yury A. Neretin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.07148 (`arXiv:2509.07148v1`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Yury A. Neretin's paper *On algebras of
conjugacy classes of symmetric groups with respect to Young subgroups* (`arXiv:2509.07148v1`,
submitted 2025-09-08, updated 2025-09-10), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture
hypotheses.

Given a finite set $\Omega = \bigsqcup_{j=1}^\psi \Omega_j$ of cardinality $N = \sum_{j=1}^\psi m_j$
partitioned into color fibers of sizes $m_j = \#\Omega_j$, let $Y = \prod_{j=1}^\psi S_{m_j} \le
S_N$ be the Young subgroup of color-preserving permutations. Conjugation by $Y$ partitions $S_N$
into $Y$-conjugacy classes $S_N /\!/ Y$, and the subspace $\mathbb{C}[S_N /\!/ Y] \le
\mathbb{C}[S_N]$ of functions constant on $Y$-conjugacy classes forms a subalgebra (equal to the
centralizer of $Y$ in $\mathbb{C}[S_N]$, specializing to the center $Z(\mathbb{C}[S_N])$ when all
elements share a single color, and non-commutative in general). Neretin gives a combinatorial
surface-gluing formula for the structure constants of $\mathbb{C}[S_N /\!/ Y]$ in the basis of
$Y$-conjugacy class sums $\gamma(\theta) = \sum_{p \in \Gamma[\theta]} p$, generalizing Hurwitz's
classical geometric interpretation of the center of $\mathbb{C}[S_N]$ via *checker triangulated
surfaces* with colored quadrilateral chambers.

In Section 8 of `arXiv:2509.07148v1`, two intermediate displays (Eq. (2) and Observation 4) print
$N!$ / arbitrary $\{1,\dots,N\}$ labelings where
$\#Y = \prod_{j=1}^\psi m_j!$ / color-preserving chamber labelings are needed; because both
missing multinomial factors $N! / \prod m_j!$ cancel in the Section 9 ratio, the **Main Theorem**
holds verbatim as printed in the paper. Both the repaired intermediate statements and explicit
counterexamples at $N = 2, m_1 = m_2 = 1$ are formalized alongside the verbatim Eq. (1)
and the verbatim Main Theorem; see `## Formalization Notes`.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2509_07148` and are re-exported by
`Papers/arxiv_2509_07148.lean`:

| Module | Sections | Key Declarations |
|:--- |:--- |:--- |
| `YoungSubgroup.lean` | Sec. 2, Sec. 4 | `colorMult`, `ColorModel`, `youngSubgroup` (via `TauCeti.fiberSubgroup`), `youngSubgroupMulEquiv`, `card_youngSubgroup`, `YoungConj`, `YoungConjClasses`, `youngCentralizer`, `youngConjugacyClass`, `card_youngConjugacyClass_eq_div`, `IsYoungClassFunction` |
| `Necklaces.lean` | Sec. 3 | `Necklace`, `Necklace.Iso`, `Necklace.Aut`, `Necklace.isCyclic_aut`, `Necklace.card_aut_dvd_length`, `NeckMess`, `NeckMess.Iso`, `NeckMess.Aut`, `NeckMess.autOfBlocksMulEquiv` (via `TauCeti.WreathProduct`), `NeckMess.card_aut_ofBlocks`, `NeckMessClass`, `NeckMessClassWithMult` |
| `Figure1.lean` | Fig. 1 (`necklace.1`–`5`) | `fig1Necklace1`–`fig1Necklace5`, `fig1NeckMess`, `fig1Necklace3_ne_fig1Necklace4`, `fig1Iso34`, `fig1BlockRep_pairwise`, `autFig1Necklace1MulEquiv`–`autFig1Necklace5MulEquiv`, `autFig1NeckMessMulEquiv`, `card_aut_fig1NeckMess` |
| `CheckerSurfaces.lean` | Sec. 5–7, Figs. 2–4 | `EdgeColor`, `TriangleSign`, `VertexColor`, `CheckerSurface`, `CheckerSurface.eulerChar`, `toPermutationTriple`, `toBipartiteRibbonGraph`, `UnlabeledCheckerSurface`, `ChamberLabeledSurface`, `LabeledCheckerSurface`, `permPairEquivLabeledCheckerSurface` (Observation 2), `observation3_cycles` (Observation 3) |
| `CycleCorrespondence.lean` | Sec. 4, Sec. 8 | `permNeckMess`, `youngCentralizerMulEquivNeckMessAut`, `card_youngCentralizer_eq_autCard`, `permNeckMessClass`, `observation1_youngConjClasses_equiv` (Observation 1), `youngConjugacyClassOfNeckMess`, `card_youngConjugacyClassOfNeckMess_eq_div` (repaired Eq. (2)) |
| `ColoredSurfaces.lean` | Sec. 8 | `ColoredCheckerSurface`, `UnlabeledColoredSurface`, `ColoredSurfaceWithProfile`, `ColorLabeledSurface`, `ColorLabeledSurfaceQuot`, `ColorLabeledSurfaceWithProfile`, `observation4_colorLabeled_equiv_triples` (repaired Observation 4), `card_colorLabeledSurfaceWithProfile_eq_sum` (repaired Eq. (1)) |
| `ArbitraryLabelings.lean` | Sec. 8 | `ArbLabeledColoredSurface`, `ArbLabeledColoredSurfaceQuot`, `ArbLabeledColoredSurfaceWithProfile`, `eq1_card_arbLabeledSurfaceWithProfile` (verbatim Eq. (1)), `card_arbLabeled_mul_youngSubgroup` |
| `ColoredHurwitz.lean` | Sec. 1, Sec. 4, Sec. 9 | `youngClassSubalgebra`, `youngClassSubalgebra_eq_center`, `youngClassSum`, `youngClassSumBasis`, `coloredHurwitzNumber`, `main_theorem_youngClassSumOfNeckMess_mul`, `main_theorem_youngClassSum_mul`, `main_theorem_youngClassSumAlg_mul` (**Main Theorem**), `n3_youngSubgroup_proper`, `n3_main_theorem_instance`, `n3_youngClassSubalgebra_noncomm`, `counterexample_unamended_eq2`, `counterexample_unamended_obs4` |

## Source-to-Lean Correspondence

| Paper Item (`hurwitz.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Sec. 2: Young subgroup $Y = \prod_{j=1}^\psi S_{m_j}$, $\#Y = \prod m_j!$ | `youngSubgroup`, `youngSubgroupMulEquiv`, `card_youngSubgroup` |
| Figure 1 (`necklace.1`–`5`): five necklaces, `3) ≅ 4)`, cyclic $\mathrm{Aut}$, neck-mess $\mathrm{Aut} \cong \mathbb{Z}_2 \times (S_2 \ltimes (\mathbb{Z}_3)^2)$ | `fig1Necklace1`–`fig1Necklace5`, `fig1NeckMess`, `fig1Iso34`, `autFig1Necklace1MulEquiv`–`autFig1Necklace5MulEquiv`, `autFig1NeckMessMulEquiv` |
| Sec. 3: Necklace automorphisms cyclic of order dividing length | `Necklace.isCyclic_aut`, `Necklace.card_aut_dvd_length` |
| Sec. 3: Wreath-product decomposition of $\mathrm{Aut}(P)$ | `NeckMess.autOfBlocksMulEquiv`, `NeckMess.card_aut_ofBlocks` |
| Sec. 4: Algebra $\mathbb{C}[S_N /\!/ Y] \le \mathbb{C}[S_N]$ & center case $\psi = 1$ | `youngClassSubalgebra`, `youngClassSubalgebra_eq_center`, `youngClassSumBasis` |
| Sec. 4, Observation 1 | `observation1_youngConjClasses_equiv` |
| Sec. 5: Checker triangulated surfaces $\mathbf{Kop}_N$ & dessins d'enfants | `CheckerSurface`, `UnlabeledCheckerSurface`, `CheckerSurface.toBipartiteRibbonGraph` |
| Sec. 6, Observation 2: $S_N \times S_N \simeq \widehat{\mathbf{Kop}}_N$ | `permPairEquivLabeledCheckerSurface` |
| Sec. 7, Observation 3 | `obs3_nearIRFarUV_cycle`, `obs3_midIRFarUV_cycle`, `obs3_nearIRMidIR_plus_cycle`, `obs3_nearIRMidIR_minus_cycle`, `observation3_cycles` |
| Sec. 8, Eq. (1) (arbitrary $\{1,\dots,N\}$ labelings & color-preserving form) | `eq1_card_arbLabeledSurfaceWithProfile`, `card_colorLabeledSurfaceWithProfile_eq_sum` |
| Sec. 8, Eq. (2) (repaired with $\#Y = \prod m_j!$) | `card_youngConjugacyClassOfNeckMess_mul_autCard`, `card_youngConjugacyClassOfNeckMess_eq_div` |
| Sec. 8, Observation 4 (color-preserving labelings) | `observation4_colorLabeled_equiv_triples` |
| Sec. 9, **Main Theorem**: $\gamma[\mu]\cdot\gamma[\lambda] = \sum_{\nu} c_{\mu\lambda}^\nu \cdot \gamma[\nu]$ | `coloredHurwitzNumber`, `main_theorem_youngClassSumOfNeckMess_mul`, `main_theorem_youngClassSum_mul`, `main_theorem_youngClassSumAlg_mul` |
