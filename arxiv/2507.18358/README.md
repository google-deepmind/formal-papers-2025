# Cuntz Algebra Automorphisms: Transpositions (`arXiv:2507.18358`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Junyao Pan, *Cuntz algebra automorphisms: transpositions* (`arXiv:2507.18358`, compiled source `Trans6.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

# Statement Discrepancies (`arXiv:2507.18358`)

Source inspected: `Trans6.tex` (`arXiv:2507.18358`).

## Source & Attribution

- **Title**: *Cuntz algebra automorphisms: transpositions*
- **Author(s)**: Junyao Pan
- **Copyright**: Copyright © 2025 Junyao Pan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.18358 (`arXiv:2507.18358v1`); arXiv math.OA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all 11 formal statements of the source paper (`Theorem 1.1` and `Lemmas 2.1–2.10` in Sections 1–2 of `Trans6.tex`, plus the Section 1 observation that every permutation in $S([n]^1)$ is stable of rank $1$) over finite-word symmetric groups `Equiv.Perm (Fin t → Fin n)`, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Section 1 of `Trans6.tex` cites Conti–Hong–Szymański and Brenti–Conti as operator-algebraic background motivation for the combinatorial definition of stable permutations; every formal definition, lemma, and theorem of the paper is formalized here.

One statement discrepancy was encountered in `Trans6.tex` Section 2, Lemma 2.7 (, lines 288–290), where the lemma statement omits the rank-one stable exception noted in the surrounding prose; see `## Formalization Notes` for the compiling counterexample and amended statement.

## Module Structure

| Module | Contents | Source correspondence |
|:--- |:--- |:--- |
| `Papers/arxiv_2507_18358/Basic.lean` | `wordTensor`, `blockPerm`, `psi` ($\Psi_k(u)$), `IsStablePerm`, `IsStablePermOfRank`, `InTensorRightOne`, transposition tensor expansions | Section 1 (lines 145–157), Lemma 2.2 (`pan2-11`) |
| `Papers/arxiv_2507_18358/Stability.lean` | `InTensorRightOne` API, Brenti–Conti stability criterion, rank-one stability on length-1 words, rank-one criterion on length-3 words, conjugation formulas for $\Psi_1, \Psi_2$ | Section 1 (line 156), Lemma 2.1 (`pan2-1`), Lemma 2.3 (`pan2-111`), Lemmas 2.4–2.5 setup |
| `Papers/arxiv_2507_18358/RankOne.lean` | `IsStableTripleCond`, rank-one stability for disjoint-endpoint and equal-endpoint branches, concrete `Fin 3` witnesses | Theorem 1.1 `(3) → (2)`, Lemma 2.4 (`pan2-2`), Lemma 2.5 (`pan2-3`) |
| `Papers/arxiv_2507_18358/Unstable.lean` | Non-stability for `a₁ = a₂ = a₃`, repaired non-stability for `a₁ = a₃ ≠ a₂`, explicit counterexample to the un-amended Lemma 2.7 | Lemma 2.6 (`pan2-4`), Lemma 2.7 (`pan2-5`) |
| `Papers/arxiv_2507_18358/UnstableOverlap.lean` | Non-stability for `a₁ = b₃` (`a₁ ≠ a₃`, `b₁ ≠ b₃`) and overlapping word pairs `(a₂, a₃) = (b₁, b₂)` / `(b₂, b₃) = (a₁, a₂)` | Lemma 2.8 (`pan2-6`), Lemma 2.9 (`pan2-7`), Lemma 2.10 (`pan2-8`) |
| `Papers/arxiv_2507_18358/Main.lean` | Complete characterization (`transposition_stability_tfae`, iff equivalences), explicit two-equation `Lemma 2.2` forms, `Fin 2` witness | Theorem 1.1 (`pan1-2`), Lemma 2.2 (`pan2-11`) |
| `Papers/arxiv_2507_18358.lean` | Umbrella module re-exporting the formalization | Full paper (`Trans6.tex`) |

## Main Declarations

- `Papers.arxiv_2507_18358.transposition_stability_tfae`: `List.TFAE` equivalence of `IsStablePerm u`, `IsStablePermOfRank u 1`, and `IsStableTripleCond a₁ a₂ a₃ b₁ b₂ b₃` for any transposition `u = Equiv.swap ![a₁, a₂, a₃] ![b₁, b₂, b₃]` in `Equiv.Perm (Fin 3 → Fin n)`.
- `Papers.arxiv_2507_18358.isStablePerm_swap_iff_cond`, `isStablePermOfRank_one_swap_iff_cond`, `isStablePerm_swap_iff_rank_one`: pairwise iff characterizations extracted from `Theorem 1.1`.
- `Papers.arxiv_2507_18358.isStablePermOfRank_one_finOne`: every permutation on length-1 words is stable of rank `1` (Section 1, line 156).
- `Papers.arxiv_2507_18358.isStablePermOfRank_one_witness_disjoint`, `isStablePermOfRank_one_witness_eq_ends`, `not_isStablePerm_witness_finTwo`: non-degenerate inhabitants of both stable branches (on `Fin 3`) and an unstable transposition (on `Fin 2`).

## 1. Omitted exception in Section 2, Lemma 2.7 (, lines 288–290)

- **Source location**: `Trans6.tex`, Section 2, Lemma 2.7 (, lines 288–290).
- **Note**: The stated lemma reads:
  > Let $u = ((a_1, a_2, a_3), (b_1, b_2, b_3))$ be a transposition in $S([n]^3)$ with $a_1 = a_3 \neq a_2$. Then $u$ is not stable.

  This universal statement omits the exceptional family where $a_1 = a_3 = b_1 = b_3$ and $a_1 \neq a_2 \neq b_2 \neq b_1$, for which $u$ is in fact stable of rank $1$ (Lemma 2.5 / , lines 241–245). Notably, the surrounding prose in Section 2 explicitly excludes this family both in the proof overview (line 250) and inside the proof of Lemma 2.7 itself (line 298: *"Since except for $a_1=a_3=b_1=b_3$ and $a_1\neq a_2\neq b_2\neq b_1$, we have $b_1=b_2\neq b_3$"*), so only the formal statement of Lemma 2.7 omitted the side condition.
- **Counterexample in Lean**: In `Papers/arxiv_2507_18358/Unstable.lean`, `Papers.arxiv_2507_18358.exists_isStablePerm_of_eq_ends_ne_mid` and `Papers.arxiv_2507_18358.not_forall_unstable_of_eq_ends_ne_mid` construct $n = 3$, $a = (0, 1, 0)$, and $b = (0, 2, 0)$ in `Fin 3 → Fin 3`, satisfying every standing and local assumption ($2 \le n$, $a \neq b$, $a_1 = a_3 \neq a_2$) while proving `IsStablePerm (Equiv.swap a b)` (of rank $1$).
- **Repaired Lean theorem**: `Papers.arxiv_2507_18358.not_isStablePerm_of_eq_ends_ne_mid` (`Papers/arxiv_2507_18358/Unstable.lean`) adds the hypothesis `¬(a₁ = a₃ ∧ a₃ = b₁ ∧ b₁ = b₃ ∧ a₁ ≠ a₂ ∧ a₂ ≠ b₂ ∧ b₂ ≠ b₁)`, under which instability holds unconditionally.
