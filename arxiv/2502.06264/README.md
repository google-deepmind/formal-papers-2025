# Flip Graphs for Polynomial Multiplication (`arXiv:2502.06264`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Shaoshi Chen and Manuel Kauers, *Flip Graphs for Polynomial
Multiplication* (`arXiv:2502.06264`), inside `namespace Papers.arxiv_2502_06264`. All theorems
are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry` and zero external axioms.

## Source & Attribution

- **Title**: *Flip Graphs for Polynomial Multiplication*
- **Author(s)**: Shaoshi Chen, Manuel Kauers
- **Copyright**: Copyright (c) 2025 the author(s)
- **Source**: https://arxiv.org/abs/2502.06264 (`arXiv:2502.06264v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2502_06264.lean` | Root entry point re-exporting all six submodules |
| `Papers/arxiv_2502_06264/Defs.lean` | 3-tensors, `TensorRep`, `tensorRank`, flips/reductions/splits, `FlipPath`, Definition 1, Lagrange basis, Toom–Cook representation, Lemma 2, Toom–Cook rank optimality |
| `Papers/arxiv_2502_06264/LemmasBC.lean` | Multiset flip-path primitives, slice-span lower bound, Lemma 4 (repaired bound, matching lower bound, large-degree recovery, literal-bound counterexample), Lemma 5 |
| `Papers/arxiv_2502_06264/MainPath.lean` | Exact recurrence `flipBoundRec`, swap symmetry, Theorem 3 (exact/repaired bounds, large-degree recovery, literal-bound counterexample) |
| `Papers/arxiv_2502_06264/SmallFieldsCerts.lean` | Sound flip-graph interpreters and kernel-verified (`decide`) flip-graph path certificates over `ZMod 2` and `ZMod 3` |
| `Papers/arxiv_2502_06264/SmallFieldsUpper.lean` | Block direct-sum composition, universal Karatsuba paths `(1,1) → 3`, `(2,2) → 6`, `(3,3) → 9`, Theorem 6 (Parts 1 and 2) |
| `Papers/arxiv_2502_06264/SmallFieldsLower.lean` | Bilinear evaluation bridge, binary Griesmer bound, coprime divisibility obstructions for `(2,3)` and `(3,3)`, exact ranks over `ZMod 2`, Theorem 7, joint non-vacuity witnesses |

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2502_06264` | Notes |
| :--- | :--- | :--- |
| Section 2 (`main.tex:191-298`) | `IsPureTensor`, `TensorRep`, `tensorRank`, `IsFlip`, `IsReduction`, `IsSplit`, `FlipPath`, `IsFlip.symm`, `IsFlip.exists_split_red` | 3-tensors, flips, reductions, splits, reversibility, flip = split + reduction |
| Definition 1 (`main.tex:313-321`) | `polyMulTensor`, `stdPolyMulRep` | Polynomial multiplication tensor and standard representation of length `(n + 1)(m + 1)` |
| Equations `(1)`–`(2)` (`main.tex:339-348`) | `lagrangePoly`, `toomCookPolyMulRep` | Lagrange basis `c^{(k)}` and Toom–Cook representation of rank `n + m + 1` |
| Lemma 2 (`main.tex:351-366`) | `lemma_A` | Monomial expansion `∑_k x_k^{i+j} c^{(k)} = c_{i+j}` |
| Section 3 optimality (`main.tex:370-375`) | `tensorRank_polyMulTensor_eq` | Exact rank `n + m + 1` whenever `K` has at least `n + m + 1` distinct elements |
| Theorem 3 (`main.tex:381-392`) | `theorem_main_exact`, `theorem_main_repaired`, `theorem_main_literal_of_large`, `theorem_main_literal_counterexample` | Repaired universal bound + large-degree recovery + counterexample (see Formalization Notes) |
| Lemma 4 (`main.tex:486-529`) | `lemma_B_repaired`, `lemma_B_lower_bound`, `lemma_B_literal_of_large`, `lemma_B_literal_counterexample` | Sharp `n * m + n + m` bound + matching lower bound + recovery + counterexample (see Formalization Notes) |
| Lemma 5 (`main.tex:531-571`) | `lemma_C`, `lemma_C_finset_multiset` | Exact `2 * n + 1` flips; subset-indexed version handles zero-difference terms cleanly |
| Theorem 6, Part 1 (`main.tex:757-762`) | `theorem_small_fields_deg_one`, `ceil_three_halves_eq` | Arbitrary field `K`, degrees `n` and `1` reach rank `⌈(3 / 2)(n + 1)⌉` |
| Theorem 6, Part 2 (`main.tex:763-767`) | `theorem_small_fields_deg_two`, `FlipPath.polyMul_block_add`, `karatsuba_22_path` | Arbitrary field `K`, degrees `n ≥ 5` and `2` reach rank `2n + 1` |
| Theorem 7 (`main.tex:839-851`) | `theorem_minimal_rank_zmod2`, `tensorRank_zmod2_1_1` .. `tensorRank_zmod2_3_3`, `griesmer_bound`, `eight_le_tensorRank_polyMul_2_3`, `nine_le_tensorRank_polyMul_3_3` | Exact minimal ranks `(3, 5, 6, 8, 9, 6, 8, 10, 9)` over `ZMod 2` reached via flip-graph paths |
| Joint non-vacuity witness | `nonvacuity_main_theorems` | Concrete non-degenerate instantiations over `ℚ`, `ZMod 3`, and `ZMod 2` |

## Formalization Notes

1. **Flip count in Lemma 4 (`main.tex:486-529`, `arXiv:2502.06264`)**:
   The statement of Lemma 4 gives an upper bound of `nm + (n - 1)(m - 1) + n` flips, corresponding
   to an accounting of `(n - 1)(m - 1)` flips in the second phase (`main.tex:527`). In fact, the
   second phase sweeps `j = 1, ..., m` and `i = n, ..., 1` (`main.tex:512`) and uses `n * m` flips,
   while the first phase (eliminating `c^{(n+m)}` from each `(i, j)` with `j ≥ 1`) and the third
   phase together combine to a sharp total of `n * m + n + m` flips (with `(n - 1)(m - 1)` being
   smaller than `m` for small degrees). At `n = 1, m = 1` over `ℚ` with distinct nodes `![0, 1, 2]`,
   the literal formula yields `1 * 1 + 0 * 0 + 1 = 2` flips, whereas every flip-graph path from
   the standard representation to the Lemma 4 target requires at least `3` flips; this is certified
   by `Papers.arxiv_2502_06264.lemma_B_literal_counterexample`. The sharp bound `n * m + n + m` is
   proved for all `n, m : ℕ` in `lemma_B_repaired`, shown to be optimal whenever `x_{n+m} ≠ 0` via
   the slice-span invariant in `lemma_B_lower_bound`, and the literal bound `nm + (n - 1)(m - 1) + n`
   is recovered unconditionally for all `3 ≤ n` and `2 ≤ m` in `lemma_B_literal_of_large`.

2. **Small-degree flip bound and zero-difference terms in Theorem 3 (`main.tex:381-392, 573-663`,
   `arXiv:2502.06264`)**:
   - *Small-degree flip count*: The literal cubic bound `n * m * (2 * n + 2 * m + 1)` evaluates to
     `0` whenever `n = 0` or `m = 0`. For `n = 0, m = 1` over `ℚ` with distinct nodes `![0, 1]`,
     the standard representation and the Toom–Cook representation are distinct, so no path of `0`
     flips and `0` reductions connects them; this is certified by
     `Papers.arxiv_2502_06264.theorem_main_literal_counterexample`. Using the exact constructive
     recurrence `flipBoundRec n m`, `theorem_main_exact` and `theorem_main_repaired` establish a
     flip-graph path with at most `n * m * (2 * n + 2 * m + 1) + n * (n + 1) + m * (m + 1)` flips
     and exactly `n * m` reductions for all `n, m : ℕ`, while `theorem_main_literal_of_large`
     recovers the literal bound `n * m * (2 * n + 2 * m + 1)` whenever
     `(n = 0 ∧ m = 0) ∨ (5 ≤ n ∧ 5 ≤ m)`.
   - *Avoiding division by zero in the inductive step*: At `main.tex:609-613`, rescaling the
     second-row summands by `x_ℓ^i - x_{n+m}^i` can encounter `x_ℓ^i = x_{n+m}^i` for `i ≥ 2` even
     when the evaluation nodes are pairwise distinct (for instance `x_ℓ = -x_{n+m}` when `i` is
     even). The formalization avoids dividing by zero by applying the subset-indexed Lemma 5
     (`lemma_C_finset_multiset`) strictly to those indices `i` with `x_ℓ^{i+1} ≠ x_{n+m}^{i+1}`,
     preserving the full statement over arbitrary fields and arbitrary distinct nodes.

3. **Kernel-verified proofs for Section 5 (`main.tex:757-851`, `arXiv:2502.06264`)**:
   The paper proves the base cases of Theorem 6 by flip-graph search and proves the rank lower
   bounds in Theorem 7 over `ZMod 2` using an external SAT solver. In this formalization, all base
   paths over `ZMod 2` and `ZMod 3` are verified directly by Lean's kernel via sound bitmask/vector
   interpreters (`SmallFieldsCerts.lean`), and all nine rank lower bounds over `ZMod 2` are proved
   algebraically under standard Lean axioms via the binary Griesmer bound (`griesmer_bound`) and
   pairwise-coprime polynomial divisibility obstructions (`eight_le_tensorRank_polyMul_2_3`,
   `nine_le_tensorRank_polyMul_3_3`).
