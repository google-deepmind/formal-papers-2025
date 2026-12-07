# Substructural Parametricity (`arXiv:2503.03153`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of *Substructural Parametricity* by C. B. Aberlé, Chris Martens, and Frank Pfenning (`arXiv:2503.03153`), covering Sections 2–9 of `main.tex`: the minimalist ordered calculus, mixed ordered/unrestricted calculus, extended calculus with unit, sums, twist, and purely positive equirecursive types, the unary and binary monoid-indexed algebraic logical predicates, Fundamental Theorems for ordered and linear calculi, pair classifications, ordered list and fold free theorems, binary tree traversal free theorems, and linear list permutation free theorems.

## Source & Attribution

- **Title**: *Substructural Parametricity*
- **Author(s)**: C. B. Aberlé, Chris Martens, Frank Pfenning
- **Copyright**: Copyright © 2025 C. B. Aberlé, Chris Martens, and Frank Pfenning
- **Source**: https://arxiv.org/abs/2503.03153 (`arXiv:2503.03153v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2503_03153` and are exported via `Papers/arxiv_2503_03153.lean`. Upstream `Mathlib` algebraic carriers reused directly include `FreeMonoid` (ordered list, fold, and tree free theorems), `Multiplicative (Multiset _)` (commutative-monoid linear parametricity), and `Equiv.Perm` / `List.ofFn` (uniform per-length linear list permutation classification).

| Module | Contents |
| :--- | :--- |
| `Types.lean` | Types (`Ty`), disciplines (`ordered`, `linear`), contractive purely positive equirecursive signatures (`PosTy`, `TypeDef`, `Sig`), de Bruijn type substitution, and equirecursive type equivalence (`TyEquiv`) |
| `Syntax.lean` | Curry-style expressions (`Expr`, including structurally recursive `fix`), values (`Val`, `ClosedVal`), free variables, and simultaneous value substitution (`Expr.substEnv`) |
| `Semantics.lean` | Call-by-value big-step evaluation (`Eval`), determinism, closedness preservation, reverse evaluation, and right-fold expressions (`foldrExpr`) |
| `Typing.lean` | Minimalist ordered typing (`MinHasType`), mixed ordered/unrestricted typing (`MixedHasType`), full extended ordered/linear typing (`HasTypeRec`, `HasType`), and fragment embeddings |
| `LogicalPredicate.lean` | Unary monoid-indexed algebraic logical predicate (`LogVal`, `LogExpr`), `compositionality`, `TyEquiv.logVal_iff`, context predicates (`LogOrdCtx`, `LogUnrCtx`), and Section 3 pair theorems |
| `EnvLemmas.lean` | Association-list lookup and simultaneous substitution helpers for typing contexts |
| `FundamentalTheorem.lean` | Unary Fundamental Theorems (`fundamental_purelyOrdered`, `fundamental_mixed`, `fundamental_ordered`, `fundamental_linear`) and Section 4 pair uniqueness (`mustbe_ordered_pair_of_typed`) |
| `BinaryLogicalPredicate.lean` | Binary monoid-indexed algebraic logical relation (`BinLogVal`, `BinLogExpr`), `binCompositionality`, `TyEquiv.binLogVal_iff`, and binary context relations |
| `BinaryFundamentalTheorem.lean` | Binary Fundamental Theorems (`bin_fundamental_ordered`, `bin_fundamental_linear`, and closed specializations) for uniform extensionality proofs |
| `PairClassification.lean` | Uniform 4-way unrestricted pair classification (`unrestricted_pair_classification`) and uniform 2-way linear pair classification (`linear_pair_classification`) |
| `OrderedListsAndTrees.lean` | Standard list/tree signatures (`stdSig`), `lm:ordlist`, ordered list identity/reversal/fold free theorems, binary tree inorder/preorder/postorder free theorems, and linear list permutation theorems |
| `NonVacuityAndNotes.lean` | Concrete well-typed non-vacuity inhabitants for all headline theorems and compiling counterexamples for the three literal compiled-LaTeX discrepancies noted below |

## Theorem Mapping

Every compiled lemma and theorem in `main.tex` is mapped 1-to-1 below (all names in `namespace Papers.arxiv_2503_03153`):

| Source item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Section 3, Theorem (`ex:isin`, `main.tex:472`) | `pairLam_mem_logExpr` | `λx. λy. (x, y)` satisfies the unary ordered logical predicate at `∀α. α ↣ (α ↣ (α • α))` for every monoid `M` |
| Section 3, Theorem (`ex:mustbe`, `main.tex:507`) | `mustbe_ordered_pair_of_logExpr`, `not_mem_logExpr_swapPairLam` | Any term in the unary logical predicate at `∀α. α ↣ (α ↣ (α • α))` maps `(v, w)` to `(v, w)`; `λx. λy. (y, x)` fails membership |
| Section 4, Lemma (`lm:compositionality`, `main.tex:552`) | `compositionality` | Compositionality for all types including purely positive equirecursive types |
| Section 4, Fundamental Theorem (purely ordered, `main.tex:582`) | `fundamental_purelyOrdered` | Derived from `fundamental_ordered` via `MinHasType.toMixed` and `MixedHasType.toHasType` |
| Section 4, Theorem (`ex:mustbe` revisited, `main.tex:667`) | `mustbe_ordered_pair_of_typed` | Any closed typed `e : ∀α. α ↣ (α ↣ (α • α))` satisfies `e v w ↦ (v, w)` |
| Section 5, Fundamental Theorem (mixed ordered/unrestricted, `main.tex:739`) | `fundamental_mixed` | Derived from `fundamental_ordered` via `MixedHasType.toHasType` |
| Section 5, Unrestricted pair classification (`main.tex:754`) | `unrestricted_pair_classification`, `unrestricted_pair_classification_hasType` | Uniform 4-way extensionality disjunction (`(v, w)`, `(w, v)`, `(v, v)`, or `(w, w)`) proved via binary parametricity |
| Section 6, Compositionality (equirecursive types, `main.tex:930`) | `compositionality`, `binCompositionality` | Covers all contractive purely positive equirecursive types |
| Section 6, Fundamental Theorem (extended ordered, `main.tex:941`) | `fundamental_ordered`, `fundamental_ordered_closed` | Covers unit, sums, twist, equirecursive conversion, and structural recursion (with repaired `1E`/`⊕E`; see Formalization Notes) |
| Section 7, Lemma (`lm:ordlist`, `main.tex:964`) | `logVal_llist_iff`, `logVal_rlist_iff`, `logVal_llist_list_iff`, `logVal_rlist_list_iff` | Exact algebraic characterization of `llist α` and `rlist α` |
| Section 7, Theorem (`ex:listid`, `main.tex:1007`) | `llist_to_llist_eq_id` | Every `f : ∀α. llist α ↣ llist α` is extensionally the identity |
| Section 7, Theorem (ordered list variants, `main.tex:1039`) | `rlist_to_rlist_eq_id`, `rlist_to_llist_eq_reverse`, `llist_to_rlist_eq_reverse`, `ordered_list_free_theorems` | `rlist ↣ rlist` is identity; `rlist ↣ llist` and `llist ↣ rlist` are reversal |
| Section 7, Theorem (uniqueness of `fold`, `main.tex:1063`) | `ordered_fold_unique_of_typed`, `ordered_fold_unique` | Any typed `f : ∀α. ∀β. (α • β ↣ β) → β → llist α ↣ β` satisfies `f g b [v₁,…,vₙ] = g (v₁, …, g (vₙ, b))` |
| Section 8, Theorem (`thm:tree-traverse`, `main.tex:1120`) | `lxrtree_to_llist_eq_inorder`, `xlrtree_to_llist_eq_preorder`, `lrxtree_to_llist_eq_postorder`, `tree_traverse_free_theorems` | Inorder, preorder, and postorder uniqueness (with repaired `lrxtree` definition; see Formalization Notes) |
| Section 9, Fundamental Theorem (linear, `main.tex:1201`) | `fundamental_linear`, `fundamental_linear_closed`, `bin_fundamental_linear` | Commutative-monoid unary and binary Fundamental Theorems validating exchange |
| Section 9, Linear pair classification (`main.tex:1209`) | `linear_pair_classification` | Uniform 2-way extensionality disjunction (`(v, w)` or `(w, v)`) proved via binary linear parametricity |
| Section 9, Linear list permutation (`main.tex:1278`) | `linear_list_eq_perm`, `linear_list_uniform_perm` | Both pointwise multiset permutation (`ws.Perm vs`) and uniform per-length permutation (`∃ π : Equiv.Perm (Fin n), …`) |

## Formalization Notes

Three minor typographical discrepancies appear in the compiled LaTeX of `arXiv:2503.03153` (`main.tex`). In each case we commit a compiling counterexample theorem strictly under standard Lean axioms showing that the literal printed statement fails, adopt the clearly intended repair, and prove all downstream theorems cleanly:

1. **Unit elimination rule `1E` (`main.tex:853`, `arXiv:2503.03153`)**: Figure 4 prints the scrutinee premise of `1E` as `Δ | Γ ; Ω ⊢ e : A ∘ B` (a copy-paste from `∘E`) rather than `Δ | Γ ; Ω ⊢ e : 1`. Under the literal premise (formalized in `Papers.arxiv_2503_03153.LiteralUnitERule`), the closed term `match ((), ()) (() => ())` has type `1` yet is stuck and fails the logical predicate; this is proved in `Papers.arxiv_2503_03153.counterexample_literal_unitE`. The formalization uses the intended scrutinee premise `e : 1` in `HasTypeRec.unitE`.
2. **Sum elimination rule `⊕E` (`main.tex:863`, `arXiv:2503.03153`)**: Figure 4 prints each branch premise of `⊕E` as `Δ | Γ ; Ω_L (x_ℓ : A_ℓ) Ω_R ⊢ e_ℓ : A_ℓ` rather than `e_ℓ : C`. Under the literal premise (formalized in `Papers.arxiv_2503_03153.LiteralSumERule`), the closed term `match a(()) { a(x) => x }` can be given arbitrary type `C = 1 • 1` while evaluating to `() ∉ [1 • 1]`; this is proved in `Papers.arxiv_2503_03153.counterexample_literal_sumE`. The formalization uses the intended branch conclusion `e_ℓ : C` in `HasTypeRec.sumE`.
3. **Recursive definition of `lrxtree` (`main.tex:1115`, `arXiv:2503.03153`)**: Section 8 prints `lrxtree α = ⊕{leaf : 1, cons : lrxtree α • (α ∘ xlrtree α)}`, where the right subtree mistakenly references `xlrtree α` instead of `lrxtree α`. Under that literal signature (`Papers.arxiv_2503_03153.literalStdSig`), a closed well-typed ordered term `Papers.arxiv_2503_03153.literalLrxBadTerm : ∀α. lrxtree α ↣ llist α` traverses right subtrees in preorder rather than postorder, yielding `[v₂, v₁, v₀] ≠ postorder t₀ = [v₁, v₂, v₀]` on a three-node tree `t₀`; this is proved in `Papers.arxiv_2503_03153.counterexample_literal_lrxtree`. Using the intended recursive definition `lrxtree α = ⊕{leaf : 1, cons : lrxtree α • (α ∘ lrxtree α)}` (`lrxtreeDef`), Theorem `thm:tree-traverse` (part 3) holds in full (`Papers.arxiv_2503_03153.lrxtree_to_llist_eq_postorder`).

In addition, two technical aspects of the paper's presentation are made explicit in the formalization:

- **Uniformity in pair and linear-list classifications**: The paper's unary logical-predicate proofs in Sections 5 and 9 establish pointwise case splits (for each pair `(v, w)` or list `vs`, the output is one of the permitted shapes). To prove the exact *uniform* extensionality statements asserted in those theorems ("`e` is extensionally equal to one of the 4 functions / 2 functions / a single permutation per length"), we also develop the binary monoid-indexed algebraic logical relation (`BinaryLogicalPredicate.lean`, `BinaryFundamentalTheorem.lean`), deriving uniform classifications in `unrestricted_pair_classification`, `linear_pair_classification`, and `linear_list_uniform_perm`.
- **Structural recursion (`fix`)**: Section 6 remarks that recursive functions over purely positive types are supported without writing out a syntax rule. We include a standard terminating structural-recursion construct `Expr.fix` with decreasing-argument tracking (`RecCtx`) so that all recursive inhabitants of the list reversal, `fold`, and tree traversal free theorems (`revLtoRTerm`, `revRtoLTerm`, `foldTerm`, `inorderTerm`, `preorderTerm`, `postorderTerm` in `NonVacuityAndNotes.lean`) are genuinely well-typed within the same calculus proved sound by both the unary and binary Fundamental Theorems.
