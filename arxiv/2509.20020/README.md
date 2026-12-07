# The Syntax and Semantics of `einsum` (`arXiv:2509.20020`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Maurice Wenig, Paul G. Rump, Mark Blacher, and Joachim Giesen, *"The Syntax and Semantics of einsum"* (`arXiv:2509.20020`).

Every definition, theorem, lemma, and corollary in `main.tex` is formalized in full generality over arbitrary commutative semirings (`CommSemiring R`) and arbitrary index symbol types (`σ : Type*`), with zero `sorry`s and relying exclusively on standard Lean axioms.

## Source & Attribution

- **Title**: *The Syntax and Semantics of einsum*
- **Author(s)**: Maurice Wenig, Paul G. Rump, Mark Blacher, Joachim Giesen
- **Copyright**: Copyright © 2025 Maurice Wenig, Paul G. Rump, Mark Blacher, Joachim Giesen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20020 (`arXiv:2509.20020v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Layout

| Module | Contents |
|---|---|
| `Papers.arxiv_2509_20020` | Top-level umbrella re-exporting all submodules |
| `Papers.arxiv_2509_20020.Defs` | Tensors, delta tensors, elementwise aggregations, `einsum` syntax/validity (Constraints I–III), denotational semantics, α-renaming invariance |
| `Papers.arxiv_2509_20020.Algebraic` | Commutativity, sharp associativity (+ counterexample to literal `main.tex:464`), distributivity over aggregations, restricted nesting/denesting |
| `Papers.arxiv_2509_20020.DeltaSplit` | `δ`-split, `δ`-merge, `δ`-switch, and semantic equivalence of `δ`-split and `δ`-merge |
| `Papers.arxiv_2509_20020.Nesting` | Index symbol maps, index symbol graphs, constructive map existence, general nesting/denesting (single-map and two-map), and collision counterexample |
| `Papers.arxiv_2509_20020.Simplification` | Identity operation (+ duplicate-index sharpness), neutral combination, constant vectorization, delta substitution, and delta (de)composition |
| `Papers.arxiv_2509_20020.DeltaRemoval` | Simultaneous delta and constant tensor removal, plus Table 1 (matrix multiplication, transposition) and Figure 1 (nine-vector denesting) witnesses |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2509_20020`.

| Paper Item (`main.tex`) | Lean Declaration | Module |
|---|---|---|
| Definition (Tensors) (`main.tex:223-230`) | `Pos`, `Tensor`, `Tensor.order`, `Tensor.scalar`, `Tensor.const`, `Tensor.ones` | `Defs` |
| Definition (Delta tensors) (`main.tex:252-267`) | `Tensor.delta`, `Tensor.unitMatrix` | `Defs` |
| Section 3 (Syntax & Constraints I–III) (`main.tex:269-347`) | `EinsumExpr`, `EinsumExpr.usedSymbols`, `HasAxisLen`, `EinsumExpr.Valid`, `EinsumExpr.axisLen` | `Defs` |
| Definition (Global positions and projections) (`main.tex:356-361`) | `GlobalPos`, `proj` | `Defs` |
| Definition (The semantics of `einsum`) (`main.tex:368-380`) | `EinsumExpr.evalWith`, `EinsumExpr.eval`, `eval_mapSymbols_of_injOn` | `Defs` |
| Definition (Elementwise aggregation) (`main.tex:398-403`) | `Tensor.agg` | `Defs` |
| Theorem (Commutativity of `einsum`) (`main.tex:423-443`) | `EinsumExpr.permute`, `einsum_comm`, `einsum_perm` | `Algebraic` |
| Theorem (Associativity of `einsum`) (`main.tex:462-470`, `thm:associativity`) | `einsum_assoc` (sharp repair); `associativity_literal_counterexample` | `Algebraic` |
| Theorem (Distributivity of `einsum` over aggregations) (`main.tex:488-523`, `thm:distributivity`) | `einsum_distrib_agg` | `Algebraic` |
| Theorem (Restricted nesting and denesting) (`main.tex:561-593`, `thm:nesting:simple`) | `valid_restricted_denest`, `restricted_nesting_denesting` | `Algebraic` |
| Definition (Index symbol map) (`main.tex:635-639`) | `IsIndexSymbolMap`, `extendSymbolMap`, `isIndexSymbolMap_image` | `Nesting` |
| Definition (Index symbol graph) (`main.tex:644-657`) | `IndexGraphVertex`, `indexSymbolGraph`, `indexEquiv`, `RespectsIndexSymbolGraph`, `exists_respecting_symbolMap` | `Nesting` |
| Theorem (General nesting and denesting) (`main.tex:669-677`, `thm:nesting:general`) | `general_nesting_denesting` (disjoint single-map), `general_nesting_denesting_pair` (general two-map), `general_nesting_denesting_collision_counterexample` | `Nesting` |
| Definition (Delta split and delta merge) (`main.tex:706-716`) | `IsSymbolSplit`, `IsDeltaSplit`, `IsDeltaSplit.valid` | `DeltaSplit` |
| Theorem (Equivalence of `δ`-split and `δ`-merge) (`main.tex:723-752`) | `delta_split_merge_equiv`, `delta_switch_equiv` | `DeltaSplit` |
| Lemma (Identity operation) (`main.tex:805-821`, `lem:identityOp`) | `einsum_identity_op`, `einsum_identity_op_duplicate_ne` | `Simplification` |
| Lemma (Neutral combination) (`main.tex:823-841`, `lem:neutral_combination`) | `einsum_neutral_combination_cons`, `einsum_neutral_combination` | `Simplification` |
| Lemma (Constant vectorization) (`main.tex:844-863`, `lem:vectorization`) | `einsum_const_vectorization` | `Simplification` |
| Lemma (Delta substitution) (`main.tex:865-888`, `lem:delta_substitution`) | `einsum_delta_substitution` | `Simplification` |
| Corollary (Delta (de)composition) (`main.tex:890-895`) | `delta_eq_einsum_onesVecs`, `delta_decomposition` | `Simplification` |
| Corollary (Delta removal) (`main.tex:897-904`) | `DeltaOperand`, `ConstOperand`, `delta_const_removal` | `DeltaRemoval` |
| Table 1 & Figure 1 Concrete Witnesses (`main.tex:333-334, 685-696`) | `matrix_mul_eq_einsum`, `matrix_transpose_eq_einsum`, `figure1_denesting_example` | `DeltaRemoval` |

## Formalization Notes

During formalization of `arXiv:2509.20020`, two statements in `main.tex` were found to require a minor side-condition adjustment relative to their literal printed wording. Both are repairable: for each, we commit a public disproof theorem on intended-domain positive-dimension tensors under standard Lean axioms together with the sharp repaired theorem.

1. **Theorem (Associativity of `einsum`) (`main.tex:462-470`, `\label{thm:associativity}` in `arXiv:2509.20020`)**:
   - **Observation**: The printed statement requires $\sigma(I) = \sigma(I_4) \cup \sigma(I_5)$ as the condition linking the intermediate output strings $I_4, I_5$ to $I$. This condition is neither sufficient nor necessary: it fails to hold for standard matrix multiplication $(AB)C = A(BC)$ (where $I_1 = ij$, $I_2 = jk$, $I_3 = kl$, $I = il$, $I_4 = ik$, $I_5 = jl$, so $k \in \sigma(I_4) \setminus \sigma(I)$), and conversely it allows an index symbol shared between the inner pair and the third operand to be summed out prematurely.
   - **Counterexample**: `Papers.arxiv_2509_20020.associativity_literal_counterexample` exhibits $T_1 = T_2 = T_3 = \delta_1^{(2)}$ (the $2 \times 2$ identity matrix over $\mathbb{N}$) with $I_1 = [0, 1]$, $I_2 = [1, 2]$, $I_3 = [2, 3]$, $I = [0, 3]$, $I_4 = [0]$, and $I_5 = [3]$. Here all expressions are valid and $\sigma(I) = \{0, 3\} = \sigma(I_4) \cup \sigma(I_5)$, yet the left-associated expression evaluates to the all-ones matrix $J_{2 \times 2}$ (with $(0, 1)$-entry $1$, whereas the right-hand side and the flat expression evaluate to $\delta_1^{(2)}$ with $(0, 1)$-entry $0$).
   - **Sharp repair**: Matching the paper's own proof reference at `main.tex:471` (via restricted nesting/denesting, Theorem `thm:nesting:simple`, and the remark at `main.tex:595-604`), `Papers.arxiv_2509_20020.einsum_assoc` proves full three-way associativity under the sharp disjointness hypotheses $(\sigma(I_1) \cup \sigma(I_2)) \cap \sigma(I_3) \subseteq \sigma(I_4)$ and $\sigma(I_1) \cap (\sigma(I_2) \cup \sigma(I_3)) \subseteq \sigma(I_5)$ (together with syntactic validity of the nested expressions, which covers $(AB)C = A(BC)$ and all valid reassociations).

2. **Theorem (General nesting and denesting) (`main.tex:669-677`, `\label{thm:nesting:general}` in `arXiv:2509.20020`)**:
   - **Observation**: The printed theorem applies a single index symbol map $\nu : S \to \hat{S}$ directly to both inner strings $I_1, \ldots, I_m$ and outer strings $I_{m+1}, \ldots, I_{m+n}, I_v$ without stating in the theorem header that the inner and outer index symbol sets must first be made disjoint (an assumption the proof introduces at `main.tex:761` via $\alpha$-renaming). When inner and outer expressions collide on a symbol outside $I_u, \hat{I}_u$, applying any single function $\nu$ to both sides necessarily merges their symbols.
   - **Counterexample**: `Papers.arxiv_2509_20020.general_nesting_denesting_collision_counterexample` constructs $V = \#(\lambda, 0 \to 0; \#(0 \to \lambda; v), w)$ over $\mathbb{N}$ with $v = (1, 0)$ and $w = (0, 1)$ (where $I_u = \hat{I}_u = \lambda$, so the index symbol graph is empty): $V$ evaluates to $w = (0, 1)$, whereas for *every* target type $\tau$ and *every* single map $\nu : \mathbb{N} \to \tau$, the denested expression $\#(\nu(0), \nu(0) \to \nu(0); v, w)$ evaluates to the Hadamard product $v \odot w = (0, 0) \neq w$.
   - **Sharp repair**: We formalize both the single-map theorem `Papers.arxiv_2509_20020.general_nesting_denesting` (under `RespectsIndexSymbolGraph`, which captures the disjointness/freshness requirement from `main.tex:761`, paired with constructive map existence `exists_respecting_symbolMap` and $\alpha$-renaming invariance `eval_mapSymbols_of_injOn`) and the strictly more general two-map theorem `Papers.arxiv_2509_20020.general_nesting_denesting_pair` using separate maps $(\nu_{\mathrm{in}}, \nu_{\mathrm{out}})$ without requiring prior disjointness.
