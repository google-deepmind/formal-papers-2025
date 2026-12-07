# Row Impartial Terminus (`arXiv:2509.03390v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the staged TeX source `main.tex` of
Eric Gottlieb, Dawood Khatana, Matjaž Krnc, Peter Muršič, and Ismael Qureshi,
*"Row Impartial Terminus"*, `arXiv:2509.03390v1` (`arXiv:2509.03390v1`, submitted 2025-09-03).

---

### 1. Forcedness in Corollary `cor:cpair` and Figure `fig:conwaygurvich`

- **Source location**: `main.tex`, Corollary `cor:cpair` (lines 379–382) and Figure `fig:conwaygurvich` (lines 383–405, especially lines 395–396), using Definition `D.DTP`(1) (line 173).
- **Source statement**: Corollary `cor:cpair` states *"In particular, $\rit{}$ is forced and miserable, but not pet"*, and Figure `fig:conwaygurvich` places both $\rit{}$ and $2\text{-}\rit{}$ inside the `forced` region (and $2\text{-}\rit{}$ inside `pet` $\cap$ `forced`).
- **Note**: By Definition `D.DTP`(1), an impartial game is *forced* if every move from a $(0, 1)$-position leads to a $(1, 0)$-position and every move from a $(1, 0)$-position leads to a $(0, 1)$-position. In `RIT` (and already in `2-RIT`), reducing the second row from $\br{2, 2}$ or $\br{2, 1}$ yields $\br{2}$, whose Conway pair is $(2, 2) \notin \{(0, 1), (1, 0)\}$:
  - $\br{2, 2}$ has $\rem(\br{2, 2}) = (0)$, hence Conway pair $(0, 1)$, and has the legal even-row move $\br{2, 2} \to_{\rit{}} \br{2}$ with $\rem(\br{2}) = (2)$ and Conway pair $(2, 2) \neq (1, 0)$.
  - $\br{2, 1}$ has $\rem(\br{2, 1}) = (1)$, hence Conway pair $(1, 0)$, and has the legal even-row move $\br{2, 1} \to_{\rit{}} \br{2}$ with Conway pair $(2, 2) \neq (0, 1)$.
- **Formalized counterexamples and positive repair** (`Papers/arxiv_2509_03390/ConwayClassification.lean`):
  - `ritDigraph_adj_22_2`, `ritDigraph_conwayPair_22`, `ritDigraph_conwayPair_2`, `ritDigraph_not_isForced` (`¬ ritDigraph.IsForced ...`).
  - `ritDigraph_adj_21_2`, `ritDigraph_conwayPair_21` (verifying the second violation $(1, 0) \to (2, 2)$).
  - `kRitDigraph_not_isForced_of_two_le` (`∀ k ≥ 2, ¬ (kRitDigraph k).IsForced ...`).
  - Positive results preserved: forcedness holds for `1-RIT` (`kRitDigraph_one_isForced`) and along every odd-row `RIT` move (`ritOddMove_isForced`), `2-RIT` is pet, miserable, and tame (`kRitDigraph_two_isPet`, `kRitDigraph_two_isMiserable`, `kRitDigraph_two_isTame`), and both `RIT` and `k-RIT` are miserable and tame (`ritDigraph_isMiserable`, `ritDigraph_isTame`, `kRitDigraph_isMiserable`, `kRitDigraph_isTame`), while `RIT` and `k-RIT` for `k ≥ 3` are not pet (`ritDigraph_not_isPet`, `kRitDigraph_not_isPet_of_three_le`).

---

### 2. Trailing-zero remnant length in `lem:oddtonim` and `lem:two-move-rem`

- **Source location**: `main.tex`, definition of $\rem(\lambda)$ (lines 278–281), Lemma `lem:oddtonim` (lines 282–309, including Eq. `(3-1)` at line 300), and Lemma `lem:two-move-rem` (lines 310–324).
- **Source statement**: Multi-heap $\nim{}$ (`ex:NIM`, lines 160–161) is defined on tuples of fixed length $k$, so each move preserves the number of heaps. Meanwhile, $\rem(\lambda)$ has length $\lceil r/2 \rceil$, where $r$ is the number of positive parts of $\lambda$. Lemma `lem:oddtonim` asserts literally that any odd-row move $\lambda \to \bar\lambda$ gives $\rem(\lambda) \to_{\nim{}} \rem(\bar\lambda)$ and conversely every Nim move $\rem(\lambda) \to p$ gives $\bar\lambda$ with $\rem(\bar\lambda) = p$; Lemma `lem:two-move-rem` asserts literally that an even-row move $\lambda \to \overline{\lambda}$ admits an odd-row move $\overline{\lambda} \to \tilde{\lambda}$ with $\rem(\tilde{\lambda}) = \rem(\lambda)$.
- **Note**:
  1. In `lem:oddtonim`, when $\lambda$ has an odd number of positive rows $r = 2m + 1$ and an odd-row move empties the final row ($\bar\lambda_{2m+1} = 0$), $\bar\lambda$ has only $2m$ positive rows, so $\rem(\bar\lambda)$ has length $m$ while $\rem(\lambda)$ has length $m + 1$. Thus $\rem(\bar\lambda)$ is one coordinate shorter than $\rem(\lambda)$ and is not a fixed-length $\nim{}$ option of $\rem(\lambda)$; the actual $\nim{}$ option is $\rem(\bar\lambda) \mathbin{\Vert} [0]$ (`remAtLen ((lam.colLen 0 + 1) / 2) μ`). On $\lambda = \br{1}$ and $\bar\lambda = \br{}$, $\rem(\br{1}) = (1)$ and $\rem(\br{}) = ()$, whereas $(1) \to_{\nim{}} (0)$.
  2. In `lem:two-move-rem`, when $\lambda$ has an even number of positive rows $r = 2m + 2$ with $\lambda_{2m+1} = \lambda_{2m+2}$ and an even-row move reduces row $2m + 2$ to $0$, the mirror odd-row move $\tilde{\lambda}$ reduces row $2m + 1$ to $0$, leaving $2m$ positive rows so that $\rem(\tilde{\lambda}) \mathbin{\Vert} [0] = \rem(\lambda)$ rather than $\rem(\tilde{\lambda}) = \rem(\lambda)$. On $\lambda = \br{1, 1} \to \overline{\lambda} = \br{1} \to \tilde{\lambda} = \br{}$, $\rem(\br{1, 1}) = (0)$ while $\rem(\br{}) = ()$.
  3. Typographical note in Eq. `(3-1)` (line 300): the final coordinate of $\tau$ is written $\lambda_{2\lceil r/2\rceil-1}, \lambda_{2\lceil r/2\rceil}$ rather than $\lambda_{2\lceil r/2\rceil-1} - \lambda_{2\lceil r/2\rceil}$.
- **Formalized counterexamples and resolution** (`Papers/arxiv_2509_03390/CoreRemnant.lean`):
  - Counterexamples: `oddtonim_trailingZero_counterexample` (`ofRows ![1] → ⊥`) and `two_move_rem_trailingZero_counterexample` (`ofRows ![1, 1] → ofRows ![1] → ⊥`).
  - Exact formulations: `remAtLen_adj_of_ritOddMove`, `exists_unique_ritOddMove_of_nim_adj`, `remOddEquiv`, `exists_ritOddMove_rem_eq_of_nim_adj` (guarded by `Even (lam.colLen 0) ∨ p.getLast? ≠ some 0`), `exists_ritOddMove_remAtLen_eq_of_ritEvenMove`, and `exists_ritOddMove_rem_eq_of_ritEvenMove`.
  - Trailing-zero invariance (`nimDigraph_{grundy,misereGrundy,conwayPair}_append_zero`, `_remAtLen`) bridges `remAtLen` back to `rem` unconditionally (`exists_ritOddMove_{grundy,misereGrundy,conwayPair}_rem_eq_of_ritEvenMove`), so `thm:grit=grem`, `cor:howtoplay`, `thm:misere-grit=grem`, and the Conway-pair equality of `cor:cpair` all hold without modification.

---

### 3. Omitted non-terminal core case in the proof of `thm:misere-grit=grem`

- **Source location**: `main.tex`, Theorem `thm:misere-grit=grem` (lines 369–378).
- **Observation**: The statement $g^-_{\rit{}}(\lambda) = g^-_{\nim{}}(\rem(\lambda))$ is true for all $\lambda$, and is proved in `ConwayClassification.lean` (`ritDigraph_misereGrundy`). However, line 377 states that the inductive step is *"exactly the same as the one from the proof of Theorem 3.3, modulo replacing $\sg$ with $\sg^-$"*. When $\lambda \neq \br{}$ satisfies $\lambda = \core(\lambda)$ (so $\rem(\lambda) = (0, \dots, 0)$ is nonempty and consists solely of zeros), $\rem(\lambda)$ is a **terminal sink** in $\nim{}$ (giving $g^-_{\nim{}}(\rem(\lambda)) = 1$ with no options), whereas $\lambda$ is **non-terminal** in $\rit{}$ and admits no odd-row moves. Showing $g^-_{\rit{}}(\lambda) = 1$ therefore requires additionally exhibiting an even-row move $\lambda \to_{\rit{}} \mu$ whose misère Grundy value is $0$, accomplished by removing $1$ box from the last row of $\lambda$ so that $\rem(\mu) = (0, \dots, 0, 1)$ (`exists_ritEvenMove_rem_singleton_one_of_isSink_rem` in `Papers/arxiv_2509_03390/ConwayClassification.lean`).

## Source & Attribution

- **Title**: *Row Impartial Terminus*
- **Author(s)**: Eric Gottlieb, Dawood Khatana, Matjaž Krnc, Peter Muršič, Ismael Qureshi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2509.03390 (`arXiv:2509.03390v1`, submitted 2025-09-03; arXiv math.CO (2025))
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable mathematical definitions, lemmas, theorems, corollaries, figures, and illustrative examples in `main.tex` (`arXiv:2509.03390v1`, Sections 2–5 and Figures 1–3) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

All paper declarations live inside `namespace Papers.arxiv_2509_03390` and build on the canonical `YoungDiagram` (`Mathlib.Combinatorics.Young.YoungDiagram`), `YoungDiagram.ofRowLensFin` (`PaperLib.Combinatorics.Young.RowLens`), `Digraph` (`Mathlib.Combinatorics.Digraph.Basic`), normal Sprague–Grundy (`PaperLib.Combinatorics.ImpartialGame.Grundy`), misère kernel (`PaperLib.Combinatorics.ImpartialGame.Misere`), and misère Grundy / Conway–Gurvich–Ho game theory (`PaperLib.Combinatorics.ImpartialGame.MisereGrundy`) libraries.

Two source statement discrepancies and one omitted proof case discovered during formalization are documented with formal counterexamples and verified resolutions in `## Formalization Notes`:

- **Corollary `cor:cpair` and Figure `fig:conwaygurvich` (`IsForced`)**: `RIT` and `k-RIT` for `k ≥ 2` are **not** forced under Definition `D.DTP`(1), witnessed by the even-row moves `(2, 2) → (2)` (taking `(0, 1)` to `(2, 2)`) and `(2, 1) → (2)` (taking `(1, 0)` to `(2, 2)`). Forcedness holds for `1-RIT` and along odd-row moves (`ritOddMove_isForced`), and both `RIT` and `k-RIT` remain miserable and tame.
- **Lemmas `lem:oddtonim` and `lem:two-move-rem` (trailing-zero remnant length)**: removing the last nonempty row drops `(rem λ).length = (λ.colLen 0 + 1) / 2` by `1` while `nimDigraph` preserves list length, so literal equality/adjacency holds up to a trailing `[0]` (`remAtLen`), which preserves all Nim Grundy values and Conway pairs.
- **Theorem `thm:misere-grit=grem` (non-terminal core sinks)**: when `λ ≠ ⊥` satisfies `λ = core λ`, `rem λ` is a terminal sink in `nimDigraph` (`g⁻ = 1`) whereas `λ` is non-terminal in `ritDigraph`; attaining option value `0` requires an explicit even-row move reducing the last row by `1`.

## Module Structure

- **`PaperLib/Combinatorics/ImpartialGame/MisereGrundy.lean`**: paper-independent misère Grundy function (`Digraph.misereGrundy`), Conway pairs (`Digraph.conwayPair`), forward-closed induced subdigraph transfer (`Digraph.Induce.{grundy_eq,misereGrundy_eq,conwayPair_eq}`), Conway–Gurvich–Ho hierarchy (`Digraph.IsForced`, `Digraph.IsMiserable`, `Digraph.IsPet`, `Digraph.IsTame`) extending `Digraph.IsMiserePPosition` and `Digraph.IsMisereNPosition` (`PaperLib/Combinatorics/ImpartialGame/Misere.lean`), `Digraph.nimHeap` evaluation, and separating finite witnesses.
- **`Papers/arxiv_2509_03390/Rules.lean`**: `ofRows`, Figure 1 partitions of `4` (`part1111`–`part4`, `mem_card_four_iff`), `ritMoveAt`, `ritRowReduce`, `ritDigraph`, row-reduction and odd/even move characterizations, reverse well-foundedness, out-local finiteness, unique sink `⊥`, out-degree `λ.rowLen 0`, Figure 2 `(5, 4, 2, 1)` moves (`ritDigraph_adj_yd5421_iff`), and `k-RIT` (`kRitSet`, `kRitDigraph`).
- **`Papers/arxiv_2509_03390/NimList.lean`**: fixed-length `nimVecDigraph k`, disjunctive-sum isomorphism `nimVecSuccIso`, variable-length `nimDigraph`, Sprague–Grundy XOR theorem, Bouton's Misère Nim theorem, Conway-pair formula, CGH classification of `Nim` and `1-Nim`, and the Section 2 `(3, 1, 2) → (1, 1, 2)` example.
- **`Papers/arxiv_2509_03390/CoreRemnant.lean`**: `core`, `remAtLen`, `rem`, unique core–remnant bijection `coreRemEquiv`, trailing-zero invariance for `nimDigraph`, odd-row Nim move bijection (`lem:oddtonim`), mirror odd-row response (`lem:two-move-rem`), and trailing-zero counterexamples.
- **`Papers/arxiv_2509_03390/SpragueGrundy.lean`**: normal-play Sprague–Grundy theorem `ritDigraph_grundy` (`thm:grit=grem`), winning odd-row and mirror responses (`cor:howtoplay`), Section 2 `mex`/XOR examples, and Section 5 core, partition-of-`4`, and staircase evaluations.
- **`Papers/arxiv_2509_03390/ConwayClassification.lean`**: misère Grundy theorem `ritDigraph_misereGrundy` (`thm:misere-grit=grem`), Conway-pair theorem `ritDigraph_conwayPair` (`cor:cpair`), CGH classification of `RIT` and `k-RIT` (`fig:conwaygurvich`), odd-row forcedness (`ritOddMove_isForced`), and formal disproofs of full forcedness (`ritDigraph_not_isForced`, `kRitDigraph_not_isForced_of_two_le`).
- **`Papers/arxiv_2509_03390.lean`**: public root export importing all five paper modules.

## Source Correspondence

| Paper item (`main.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 2 `mex` & XOR examples | `mex_example_0124`, `mex_example_123`, `xor_example_5_3` |
| Section 2 Sprague–Grundy & `ex:NIM` | `Digraph.grundy_cartSum`, `nimVecDigraph_grundy`, `nimDigraph_grundy`, `nimDigraph_adj_312_112`, `ncard_outNeighborSet_nim312`, `nimDigraph_isPPosition_312`, `nimDigraph_isNPosition_112` |
| Section 2B `D.DTP` (CGH classification) | `Digraph.IsForced`, `Digraph.IsMiserable`, `Digraph.IsPet`, `Digraph.IsTame`, `Digraph.IsPet.isMiserable`, `Digraph.IsMiserable.isTame` |
| Section 2D Partitions & Figure 1 | `part1111`, `part211`, `part22`, `part31`, `part4`, `partitionsOfFour_nodup`, `mem_card_four_iff` |
| Section 3 `RIT` move rules & Figure 2 | `ritMoveAt`, `ritRowReduce`, `ritDigraph`, `ritDigraph_adj_iff_row`, `ritOddMove`, `ritEvenMove`, `ncard_outNeighborSet_ritDigraph`, `ritDigraph_adj_yd5421_iff` |
| Section 3 `core`, `rem`, reconstruction | `core`, `rem`, `card_eq_card_core_add_sum_rem`, `eq_of_core_eq_of_rem_eq`, `IsCoreRemPair`, `ofCoreRem`, `coreRemEquiv` |
| `lem:oddtonim` | `core_eq_of_ritOddMove`, `remAtLen_adj_of_ritOddMove`, `exists_unique_ritOddMove_of_nim_adj`, `remOddEquiv`, `oddtonim_trailingZero_counterexample` |
| `lem:two-move-rem` | `two_le_colLen_of_ritEvenMove`, `ritMirrorOdd`, `ritRowMove_ritMirrorOdd`, `exists_ritOddMove_remAtLen_eq_of_ritEvenMove`, `exists_ritOddMove_conwayPair_rem_eq_of_ritEvenMove`, `two_move_rem_trailingZero_counterexample` |
| `thm:grit=grem` | `ritDigraph_grundy`, `ritDigraph_grundy_eq_xor`, `ritDigraph_isPPosition_iff`, `ritDigraph_isNPosition_iff` |
| `cor:howtoplay` | `exists_ritOddMove_isPPosition_of_isNPosition`, `rit_winning_response_odd_of_isPPosition`, `rit_winning_response_even_mirror` |
| `thm:misere-grit=grem` | `ritDigraph_misereGrundy`, `ritDigraph_isMiserePPosition_iff`, `ritDigraph_isMisereNPosition_iff` |
| `cor:cpair` | `ritDigraph_conwayPair`, `ritDigraph_isMiserable`, `ritDigraph_isTame`, `ritDigraph_not_isPet`, `ritOddMove_isForced`, `ritDigraph_not_isForced` |
| `fig:conwaygurvich` (`k-RIT`, `1-Nim`, `Nim`) | `kRitDigraph_misereGrundy`, `kRitDigraph_conwayPair`, `kRitOneIso`, `kRitDigraph_one_is*`, `kRitDigraph_two_isPet`, `kRitDigraph_isMiserable`, `kRitDigraph_isTame`, `kRitDigraph_not_isForced_of_two_le`, `kRitDigraph_not_isPet_of_three_le`, `nimDigraph_isForced`, `nimDigraph_isMiserable`, `nimDigraph_not_isPet`, `nimLenDigraph_one_is*` |
| Section 5 quadrated & staircase families | `ritDigraph_grundy_core`, `ritDigraph_isPPosition_core`, `staircase`, `ritDigraph_grundy_staircase`, `ritDigraph_isPPosition_staircase_iff` |

## Verification

```bash
lake build PaperLib.Combinatorics.ImpartialGame.MisereGrundy 'Papers.arxiv_2509_03390'
lake exe runLinter --no-build PaperLib.Combinatorics.ImpartialGame.MisereGrundy 'Papers.arxiv_2509_03390'
lake exe module-system PaperLib.Combinatorics.ImpartialGame.MisereGrundy 'Papers.arxiv_2509_03390'
lake exe axioms --module PaperLib.Combinatorics.ImpartialGame.MisereGrundy
lake exe axioms --module 'Papers.arxiv_2509_03390'
```
