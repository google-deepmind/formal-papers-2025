# Order Supergraphs and Cyclic Separability of Finite Groups (`arXiv:2501.12307v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ramesh Prasad Panda and Papi Ray, *"Characterizing finite groups whose order
supergraphs satisfy a connectivity condition"* (`arXiv:2501.12307v2`, compiled source `main.tex`,
lines 1–593). Every theorem, corollary, proof argument, structural diagram decomposition
(Figures 1–5), and benchmark witness in Section 2 of the compiled paper (`main.tex`, lines 102–397)
is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s and zero external or custom axioms. Theorem 2.5 is formalized in
its sharply repaired form (`isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff`), alongside
compiling genuine-carrier counterexamples (`NilpotentCounterexamples.lean`) showing why the
literal condition (v) fails in the finite nilpotent setting; see
[Formalization Notes](#formalization-notes). Section 1 consists of historical background and
definitions of cyclic vertex cutsets and order supergraphs without numbered theorems.

## Source & Attribution

- **Title**: *Characterizing finite groups whose order supergraphs satisfy a connectivity condition*
- **Author(s)**: Ramesh Prasad Panda, Papi Ray
- **Copyright**: Copyright © 2025 Ramesh Prasad Panda, Papi Ray (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.12307 (`arXiv:2501.12307v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2501_12307/DihedralDicyclic.lean` — Theorems 2.1 (`DihedralGroup n`, `n ≥ 3`) and
  2.2 (`QuaternionGroup n`, `n ≥ 2`), odd-divisor and `24 ∣ n` cyclic cutsets, universal-vertex
  and four-clique-chain obstructions (Figure 1), and non-vacuity witnesses (`n ∈ {3, 4, 5, 6, 9,
  12, 24}` and `n ∈ {2, 3, 6}`).
- `Papers/arxiv_2501_12307/PrimePowerAndSymmetric.lean` — Theorem 2.3 (finite EPPO groups, Figures
  2–3), Corollary 2.4 (finite EPO groups), Theorem 2.6 (`Equiv.Perm (Fin n)`), Theorem 2.7
  (`alternatingGroup (Fin n)`), and concrete domain witnesses (`A_4`, `D_6`, `D_{10}`).
- `Papers/arxiv_2501_12307/Nilpotent.lean` — Repaired Theorem 2.5 for finite nilpotent groups
  (`Group.IsNilpotent`), covering Sylow normality, coprime commutation, `p`-group exponents, all
  seven sufficiency conditions, and structural non-separability obstructions (Figures 4–5).
- `Papers/arxiv_2501_12307/NilpotentCounterexamples.lean` — `LiteralThm25Condition`, abelian and
  non-abelian counterexamples `(C_4 × C_2) × C_3` and `Q_8 × C_3`, contrast witness `D_8 × C_3`
  (with `|X_4| = 2`, `|X_2| = 5`, `|X_6| = 10`), cyclic order-`4` subgroup threshold equivalences,
  three-prime witness `C_{30}`, and proof-step counterexamples (`C_{25} × C_2`, `C_9 × C_2`, `S_4`).

## Shared Canonical Carriers

All definitions and theorems live inside `namespace Papers.arxiv_2501_12307` and are stated on
canonical shared types and predicates from `Mathlib`, `TauCeti`, and `PaperLib`:

- Graph cyclic separability: `SimpleGraph.IsCyclicVertexCutset`,
  `SimpleGraph.IsCyclicallySeparable`, `SimpleGraph.cyclicVertexConnectivity`, and clique/universal/
  chain criteria from `PaperLib.Combinatorics.SimpleGraph.CyclicConnectivity`.
- Order supergraphs & prime-order classes: `Group.orderSupergraph`, `Group.IsEPPO`, `Group.IsEPO`,
  and `Group.pElementSet` from `PaperLib.GroupTheory.PowerGraph.OrderSupergraph`.
- Group families: `DihedralGroup`, `QuaternionGroup`, `Equiv.Perm`, `alternatingGroup`,
  `Group.IsNilpotent`, `Sylow`, and `Monoid.exponent` from `Mathlib`,
  `TauCeti.GroupTheory.SpecificGroups.{Dihedral,Quaternion}.Basic`, and
  `PaperLib.GroupTheory.SpecificGroups.{Dihedral,Quaternion}`.

## Result Correspondence (`main.tex`)

| Paper item | Source location | Lean declaration (`Papers.arxiv_2501_12307.*`) | Status |
| :--- | :--- | :--- | :--- |
| Definition of `c\kappa`, cyclic cutset | `main.tex:57,77` | `SimpleGraph.IsCyclicVertexCutset`, `SimpleGraph.IsCyclicallySeparable`, `SimpleGraph.cyclicVertexConnectivity` | Canonical PaperLib definitions |
| Definition of `\mathcal{S}(G)` | `main.tex:57,75` | `Group.orderSupergraph` | Canonical PaperLib definition |
| Theorem 2.1 (`D_{2n}`, Fig. 1) | `main.tex:108–165` | `isCyclicallySeparable_orderSupergraph_dihedralGroup_iff` | Proved unconditionally under standard Lean axioms |
| Theorem 2.2 (`Q_{4n}`) | `main.tex:169–177` | `isCyclicallySeparable_orderSupergraph_quaternionGroup_iff` | Proved unconditionally under standard Lean axioms |
| Theorem 2.3 (EPPO groups, Figs. 2–3) | `main.tex:183–262` | `isCyclicallySeparable_orderSupergraph_of_isEPPO_iff` | Proved unconditionally under standard Lean axioms |
| Corollary 2.4 (`EPO` groups) | `main.tex:265–272` | `isCyclicallySeparable_orderSupergraph_of_isEPO_iff` | Proved unconditionally under standard Lean axioms |
| Theorem 2.5 (Nilpotent groups, Figs. 4–5) | `main.tex:277–375` | `isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff` | Repaired condition (v) proved; see Formalization Notes |
| Theorem 2.6 (Symmetric groups `S_n`) | `main.tex:379–386` | `isCyclicallySeparable_orderSupergraph_perm_iff` | Proved unconditionally; cycle-count note below |
| Theorem 2.7 (`A_n`) | `main.tex:388–397` | `isCyclicallySeparable_orderSupergraph_alternatingGroup_iff` | Proved unconditionally under standard Lean axioms |

## Formalization Notes

Each statement or proof-step discrepancy below refers to the compiled preprint
`main.tex` (`arXiv:2501.12307v2`, lines 1–593) and is verified
against the paper's standing finite-group assumptions via a compiling Lean 4 witness in
`Papers/arxiv_2501_12307/NilpotentCounterexamples.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Theorem 2.5 condition (v) and Subcase 2 (`main.tex`, lines 284, 299, 339, 349–375, `arXiv:2501.12307v2`)

- **Compiled text**: Condition (v) of Theorem 2.5 (`main.tex`, line 284) states that a finite
  nilpotent `{2, 3}`-group $G$ satisfies the connectivity criterion when *"$G$ has a Sylow
  $2$-subgroup which is of exponent at least $4$ and not normal, and a Sylow $3$-subgroup"*. The
  sufficiency argument (`main.tex`, line 299) takes two elements $a, b$ of order $4$ from different
  Sylow $2$-subgroups, while the converse Case 2 / Subcase 2 (`main.tex`, lines 339, 349, 373)
  assumes the Sylow $2$-subgroup is normal of exponent $4$ and asserts that the induced subgraphs on
  orders $2, 3, 4, 6$ are cliques of cardinalities $|X_2| = 1$, $|X_3| = 2$, $|X_4| = 2$, and
  $|X_6| = 2$.
- **Observation under standing assumptions**:
  1. Every Sylow subgroup of a finite nilpotent group is normal, so the literal condition (v)
     (`LiteralThm25Condition`) cannot hold for a finite nilpotent group. Consequently, the literal
     disjunction is insufficient as stated: both the abelian group $C_4 \times C_2 \times C_3$ and
     the non-abelian group $Q_8 \times C_3$ (each of order $24$ with Sylow $2$-exponent $4$ and
     Sylow $3$-order $3$) have cyclically separable order supergraphs yet fail
     `LiteralThm25Condition`.
  2. Weakening condition (v) merely by omitting *"and not normal"* would make the condition too
     broad, since $D_8 \times C_3$ is a finite nilpotent group of order $24$ with Sylow
     $2$-exponent $4$ whose order supergraph is not cyclically separable.
  3. Furthermore, even when a finite nilpotent $\{2, 3\}$-group has $|P_3| = 3$, $\exp(P_2) = 4$,
     and a unique cyclic subgroup of order $4$, the sets $X_2$ and $X_6$ need not have size $1$ and
     $2$: for $D_8 \times C_3$, $|X_4| = 2$ whereas $|X_2| = 5$ and $|X_6| = 10$ (though
     non-separability still follows from the four-clique chain $X_4 - X_2 - X_6 - X_3$ because
     only $|X_4| \le 2$ and $|X_3| \le 2$ are needed).
- **Lean counterexamples and contrast witnesses** (`NilpotentCounterexamples.lean`):
  - `Papers.arxiv_2501_12307.not_literalThm25_iff_zmod_four_prod_two_prod_three`
    (`(Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) × Multiplicative (ZMod 3)`, $|X_4| = 4$).
  - `Papers.arxiv_2501_12307.not_literalThm25_iff_quaternionTwo_prod_zmodThree`
    (`QuaternionGroup 2 × Multiplicative (ZMod 3)`, $|X_4| = 6$).
  - `Papers.arxiv_2501_12307.not_isCyclicallySeparable_dihedralFour_prod_zmodThree`,
    `Papers.arxiv_2501_12307.sylow_two_exponent_four_dihedralFour_prod_zmodThree`, and
    `Papers.arxiv_2501_12307.encard_order_slices_dihedralFour_prod_zmodThree`
    (`DihedralGroup 4 × Multiplicative (ZMod 3)`, $|X_4| = 2$, $|X_2| = 5$, $|X_6| = 10$).
- **Sharp repair** (`Nilpotent.lean`, `NilpotentCounterexamples.lean`):
  Replace condition (v) with: a Sylow $2$-subgroup $P$ of $G$ contains at least two distinct
  cyclic subgroups of order $4$ (equivalently $|X_4| \ge 3$, or $|X_4| \ge 4$) and $G$ has a
  nontrivial Sylow $3$-subgroup. This repaired equivalence is proved in
  `Papers.arxiv_2501_12307.isCyclicallySeparable_orderSupergraph_of_isNilpotent_iff`, with the
  equivalences to $|X_4| \ge 4$, $|X_4| \ge 3$, and $|X_4| = 2$ (at $\exp P = 4$) proved in
  `two_cyclic_four_subgroups_iff_four_le_encard_orderOf_four`,
  `two_cyclic_four_subgroups_iff_three_le_encard_orderOf_four`, and
  `existsUnique_cyclic_four_subgroup_iff_encard_orderOf_four_eq_two`.

### 2. Theorem 2.5 proof, case (ii): $a^2 b$ vs. $a^p b$ (`main.tex`, line 295, `arXiv:2501.12307v2`)

- **Compiled text**: For a prime $p \ge 5$, an element $a$ of order $p^2$, and an element $b$ of
  order $q \in \{2, 3\}$, the proof states *"Then the order of $a^2 b$ is $pq$"*.
- **Observation**: Because $\gcd(2, p^2) = 1$, $\mathrm{ord}(a^2) = p^2$, so $\mathrm{ord}(a^2 b) =
  p^2 q \ne pq$, and $\mathrm{ord}(a) = p^2$ divides $\mathrm{ord}(a^2 b)$. The intended element
  of order $pq$ (incomparable in order with $a$) is $a^p b$.
- **Lean witness**: `Papers.arxiv_2501_12307.orderOf_a_sq_mul_b_zmod25_prod_zmod2`
  (`Multiplicative (ZMod 25) × Multiplicative (ZMod 2)`, showing $\mathrm{ord}(a^2 b) = 50 \ne 10$
  whereas $\mathrm{ord}(a^5 b) = 10$). The general proof in `Nilpotent.lean` uses $a^p b$.

### 3. Theorem 2.5 proof, case (vii): $a^2 b$ vs. $a^3 b$ (`main.tex`, line 303, `arXiv:2501.12307v2`)

- **Compiled text**: For an element $a$ of order $9$ and an element $b$ of order $2$, the proof
  states *"So $a^2 b$ is of order $6$"*.
- **Observation**: Because $\gcd(2, 9) = 1$, $\mathrm{ord}(a^2 b) = 18 \ne 6$, and $a$ is adjacent
  to $a^2 b$ in $\mathcal{S}(G)$. The intended element of order $6$ non-adjacent to $a$ is $a^3 b$.
- **Lean witness**: `Papers.arxiv_2501_12307.orderOf_a_sq_mul_b_zmod9_prod_zmod2`
  (`Multiplicative (ZMod 9) × Multiplicative (ZMod 2)`, showing $\mathrm{ord}(a^2 b) = 18$ with
  `Adj a (a ^ 2 * b)`, whereas $\mathrm{ord}(a^3 b) = 6$ and `¬ Adj a (a ^ 3 * b)`). The general
  proof in `Nilpotent.lean` uses $a^3 b$.

### 4. Theorem 2.6 proof: count of $n$-cycles in $S_n$ (`main.tex`, line 385, `arXiv:2501.12307v2`)

- **Compiled text**: For $n \ge 4$, the proof evaluates the number of $n$-cycles in $S_n$ as
  *"$\frac{n!}{n \cdot 1!} = n - 1 \ge 3$"*.
- **Observation**: The value of $\frac{n!}{n \cdot 1!}$ is $(n - 1)!$, which equals $n - 1$ only
  for $n = 1, 2, 3$. Since $(n - 1)! \ge n - 1 \ge 3$ for all $n \ge 4$, the lower bound $\ge 3$ and
  Theorem 2.6 itself hold.
- **Lean witness**: `Papers.arxiv_2501_12307.encard_four_cycles_perm_fin_four`
  (`Equiv.Perm (Fin 4)`, showing the set of $4$-cycles has cardinality $6 = 4! / (4 \cdot 1!) \ne
  4 - 1 = 3$).
