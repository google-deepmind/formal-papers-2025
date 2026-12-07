# The Interplay between Additive and Multiplicative Central Sets Theorems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of:

> Pintu Debnath, Sayan Goswami, and Chunlin Liu,
> *The Interplay between Additive and Multiplicative Central Sets Theorems*,
> `arXiv:2506.00369` (staged LaTeX source in `CST_Add_Mul.tex`).

## Formalization Notes

All references below are to the staged source `CST_Add_Mul.tex`
(`arXiv:2506.00369`).

### Note

1. **Unique-representation hypothesis in Example 1(2) (`CST_Add_Mul.tex`, Section 2.1, lines 232–245 and line 260)**:
   - *Source statement*: For an arbitrary sequence $\langle x_n \rangle_{n=1}^{\infty}$ in a semigroup $(S, \cdot)$, the set $T = FP(\langle x_n \rangle) = \{ \prod_{n \in F} x_n : F \in \mathcal{P}_f(\mathbb{N}) \}$ is equipped with the partial binary operation
     \[
       \Bigl(\prod_{n \in F} x_n\Bigr) \cdot \Bigl(\prod_{n \in G} x_n\Bigr) =
       \begin{cases}
         \prod_{n \in F \cup G} x_n & \text{if } \max F < \min G, \\
         \text{undefined} & \text{otherwise},
       \end{cases}
     \]
     and stated to be an adequate partial semigroup without assuming that finite ordered products of $\langle x_n \rangle$ have unique index-set representations.
   - *Discrepancy and counterexample*: When an element of $T$ admits multiple finite index representations, the condition $\max F < \min G$ depends on the chosen representation, and even defining the partial product existentially over pairs $(F, G)$ with $\max F < \min G$ violates partial-semigroup associativity. Taking $(S, \cdot) = (\mathbb{N}_+, +)$ and $x_1 = 7, x_2 = 100, x_3 = 3, x_4 = 4, x_n = n + 1000$ ($n \ge 5$), the element $7 = x_1 = x_3 + x_4$ satisfies $\max\{1\} < \min\{2\}$ while $\max\{3, 4\} \not< \min\{2\}$, and $(3 \star 4) \star 100 = 7 \star 100$ is defined while $4 \star 100$ is undefined (`Papers.arxiv_2506_00369.unrestricted_finProd_counterexample` and `Papers.arxiv_2506_00369.existential_finProd_not_associative` in `Papers/arxiv_2506_00369/PartialSemigroups.lean`).
   - *Formalized statement*: Under the standard Hindman–McCutcheon unique-representation hypothesis (that $\prod_{n \in F_1}^{<} x_n = \prod_{n \in F_2}^{<} x_n$ implies $F_1 = F_2$ for nonempty finite $F_1, F_2 \subseteq \mathbb{N}_+$), `FP(⟨xₙ⟩)` is a well-defined adequate partial semigroup (`Papers.arxiv_2506_00369.finProdPartialSemigroup_adequate`).

### Formalization Notes

- **Positive-integer convention ($\mathbb{N} = \mathbb{N}_+$)**: Section 1 (`line 86`) fixes $\mathbb{N}$ to denote the set of all positive integers $\{1, 2, 3, \dots\}$, formalized throughout via Lean's `ℕ+` (`PNat`). In particular, in Theorem 1.3 (`\label{central commutative}`, `line 178`), the index bound $N \le m$ means $1 \le N \le m$, with the suffix product $\prod_{i=N+1}^m (\cdots)$ equal to the empty multiplicative identity $1 \in \mathbb{N}_+$ when $N = m$.
- **Block-separation notation in Section 3 (`line 319` vs. `lines 418, 510`)**: Section 3 (`line 319`) writes $\max H_j < \max H_{j+1}$ in the definition of $\mathcal{I}_m$; `Papers/arxiv_2506_00369/PaperBlockSeq.lean` formalizes this literal carrier as `Papers.arxiv_2506_00369.PaperBlockSeq` and proves Lemma 3.1 directly on it, while collapsing $\sum_{j=1}^m \sum_{t \in H_j} f(t)$ and $\prod_{j=1}^m \prod_{t \in H_j} f(t)$ to a single finite set $L = \bigcup_{j=1}^m H_j$ in the proof of Theorem 1.3 (`lines 418, 510`) uses Hindman–Strauss's disjoint-block partial semigroup $\max H_j < \min H_{j+1}$ (`Hindman.BlockSeq`, which embeds into `PaperBlockSeq` via `PaperBlockSeq.ofBlockSeq`).
- **Proof exposition notation in Section 3 (`lines 376, 440–448, 539–543`)**: In the informal proof of Theorem 1.3, `line 376` writes $-x + A^{\star\star} \in p$ for $-x + A^{\star\star} \in q$; `lines 440–448` write $a_0$ for the element $a$ chosen on `line 418` and omit specifying $\beta(\{f\}) = b_1$ in the base case; and `lines 539–543` swap the symbols $x$ and $y$ in the membership inclusions for $B_1$ and $C_1$. The formalized inductive step (`Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_of_mem_inter` in `Papers/arxiv_2506_00369/UnifiedCST.lean`) proves the full induction cleanly.

## Source & Attribution

- **Title**: *The Interplay between Additive and Multiplicative Central Sets Theorems*
- **Author(s)**: Pintu Debnath, Sayan Goswami, Chunlin Liu
- **Copyright**: Copyright © 2025 Pintu Debnath, Sayan Goswami, Chunlin Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.00369 (`arXiv:2506.00369v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled definitions, lemmas, examples, and theorems in Sections 1–3 of
`CST_Add_Mul.tex` are proved in Lean 4 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or
imported megatheorems. All cited structural results (Furstenberg's Central Sets Theorem,
De–Hindman–Strauss's Stronger Central Sets Theorem, Hindman–McCutcheon's Stone–Čech
compactification theory for adequate partial semigroups, and Hindman–Strauss's piecewise-syndetic
block-evaluation lemmas) are proved directly in Lean.

General reusable combinatorial foundations used by this formalization live in:

- `PaperLib.Combinatorics.CentralSet.Basic` (ultrafilter characterizations of syndetic, thick,
  and piecewise syndetic sets; central sets `Set.IsCentralSet` and `Set.IsAddCentralSet`)
- `PaperLib.Combinatorics.CentralSet.PartialSemigroup` (discrete partial semigroups
  `PartialSemigroup`, adequacy `PartialSemigroup.IsAdequate`,
  `Hindman.deltaSet`, Hindman–McCutcheon Lemma 2.4 and Theorem 2.6, rectangular
  integer matrices, and unique-product finite-product partial semigroups)
- `PaperLib.Combinatorics.CentralSet.StrongerTheorem` (disjoint block sequences
  `Hindman.BlockSeq`, Hindman–Strauss Lemmas 14.8.2–14.8.3, De–Hindman–Strauss's Stronger Central
  Sets Theorem, and Furstenberg's Central Sets Theorem)
- `PaperLib.Dynamics.Topological.Recurrence` (topological-dynamics return-time sets
  `Dynamics.returnTimes`)

## Module Overview

Entry point: `Papers.arxiv_2506_00369` (`Papers/arxiv_2506_00369.lean`).

| Module | Paper Section | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_00369/MinimalIdempotents.lean` | Sections 1–2 | Positive-integer return times `returnTimesPos`, minimal idempotent sets `addMinimalIdempotents` and `mulMinimalIdempotents`, closed left ideal property of $\overline{E(K(\beta \mathbb{N}_+, +))}$, nonemptiness of $\overline{E(K(\beta \mathbb{N}_+, +))} \cap E(K(\beta \mathbb{N}_+, \cdot))$ (Lemma 2.1), and simultaneous additive/multiplicative centrality of a monochromatic class. |
| `Papers/arxiv_2506_00369/PartialSemigroups.lean` | Section 2.1 | Rectangular integer matrix partial semigroup `PartialSemigroup.RectMatrix ℤ` and non-adequacy (`Example 1(1)`), finite-product counterexample without uniqueness (`Example 1(2)`, Note 1) and repaired adequate partial semigroup under unique representation, `deltaSet` intersection characterization (Definition 2.3), and Hindman–McCutcheon Lemma 2.4 and Theorem 2.6. |
| `Papers/arxiv_2506_00369/PaperBlockSeq.lean` | Section 3 | Literal block-sequence partial semigroup `PaperBlockSeq` ($\mathcal{I}$ with $\max H_j < \max H_{j+1}$ and $\max H_m < \min K_1$), characterization of $\delta \mathcal{I}$, ordered block evaluations `paperBlockSeqEval`/`paperBlockSeqAddEval`, and Lemma 3.1 for arbitrary semigroups. |
| `Papers/arxiv_2506_00369/UnifiedCST.lean` | Sections 1 & 3 | Furstenberg's Central Sets Theorem (`Theorem 1.1`), De–Hindman–Strauss's Stronger Central Sets Theorem (`Theorem 1.2`), Unified Central Sets Theorem (`Theorem 1.3`) via inductive block construction on $|F|$, and concrete 2-coloring witness. |

## Source Correspondence

| Compiled Source Item (`CST_Add_Mul.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 1, return-time set $R(x, U)$ (lines 72–76) | `Papers.arxiv_2506_00369.returnTimesPos` |
| Section 1, Theorem 1.1 `\label{cst}` (lines 94–108) | `Papers.arxiv_2506_00369.centralSetsTheorem_pnat` |
| Section 1, Theorem 1.2 `\label{gcst}` (lines 118–141) | `Papers.arxiv_2506_00369.strongerCentralSetsTheorem` |
| Section 1 & Section 3, Theorem 1.3 `\label{central commutative}` (lines 152–186, 351–550) | `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_of_mem_inter`, `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem`, `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_fin`, `Papers.arxiv_2506_00369.unifiedCentralSetsTheorem_witness` |
| Section 2, minimal idempotents & IP-sets (lines 192–202) | `Papers.arxiv_2506_00369.addMinimalIdempotents`, `Papers.arxiv_2506_00369.mulMinimalIdempotents`, `Papers.arxiv_2506_00369.exists_FS_of_addIdempotent`, `Papers.arxiv_2506_00369.exists_FP_of_mulIdempotent` |
| Section 2, Lemma 2.1 (lines 204–208) | `Papers.arxiv_2506_00369.isLeftIdeal_closure_addMinimalIdempotents`, `Papers.arxiv_2506_00369.closure_addMinimalIdempotents_inter_mulMinimalIdempotents_nonempty` |
| Section 2.1, Example 1(1) `\label{e}` & remark (lines 218–230, 260–266) | `Papers.arxiv_2506_00369.rectIntMatrix_finsetDomain_iff`, `Papers.arxiv_2506_00369.rectIntMatrix_not_adequate` |
| Section 2.1, Example 1(2) & remark (lines 232–245, 260) | `Papers.arxiv_2506_00369.unrestricted_finProd_counterexample`, `Papers.arxiv_2506_00369.existential_finProd_not_associative`, `Papers.arxiv_2506_00369.finProdPartialSemigroup_adequate` |
| Section 2.1, Definition 2.2 (lines 250–259) | `PartialSemigroup`, `PartialSemigroup.phi`, `PartialSemigroup.sigma`, `PartialSemigroup.IsAdequate` |
| Section 2.1.1, Definition 2.3 (lines 274–286) | `Papers.arxiv_2506_00369.deltaSet_eq_inter_finsetDomain`, `PartialSemigroup.leftPreimage` |
| Section 2.1.1, Lemma 2.4 (lines 290–302) | `Papers.arxiv_2506_00369.partialMul_pure_eq_some`, `Papers.arxiv_2506_00369.partialMul_eq_some_of_mem_deltaSet` |
| Section 2.1.1, Theorem 2.6 (lines 305–307) | `Papers.arxiv_2506_00369.deltaSet_compactRightTopological_exists_idempotent` |
| Section 3, block sequences $\mathcal{I}$ & evaluation (lines 314–338) | `Papers.arxiv_2506_00369.PaperBlockSeq`, `Papers.arxiv_2506_00369.PaperBlockSeq.instPartialSemigroup`, `Papers.arxiv_2506_00369.PaperBlockSeq.instIsAdequatePartialSemigroup`, `Papers.arxiv_2506_00369.PaperBlockSeq.mem_deltaSet_iff_forall_minElem_gt`, `Papers.arxiv_2506_00369.paperBlockSeqEval`, `Papers.arxiv_2506_00369.paperBlockSeqAddEval` |
| Section 3, Lemma 3.1 `\label{lem:key}` (lines 342–348) | `Papers.arxiv_2506_00369.paperBlockEvalSet`, `Papers.arxiv_2506_00369.paperBlockAddEvalSet`, `Papers.arxiv_2506_00369.paperBlockEvalSet_mem_of_isPiecewiseSyndeticSet`, `Papers.arxiv_2506_00369.paperBlockAddEvalSet_mem_of_isAddPiecewiseSyndeticSet` |
