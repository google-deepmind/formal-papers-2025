# Formalization of `arXiv:2502.10612v1`: *Hamiltonian Cycles in Signed and Multisigned Complete Graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

- In §3 Lemma 3.1, vertex indices in $v_1, \dots, v_n$ are interpreted cyclically modulo $n$ (`cycSucc` on `Fin n`, so $v_{n+1} = v_1$ when $j = n$), matching the statement's condition that $j > i$ and $v_i, v_{i+1}, v_j, v_{j+1}$ are distinct.
- In §5 Theorem 5.2, the standing condition $m \ge 1$ ensures the existence of non-identity elements $g \in \{-1, +1\}^m$ (`exists_ne_one_multisignGroup_iff`); the identity-multisign and distinct-multisign equivalences hold for all `m : ℕ` without requiring an explicit `1 ≤ m` hypothesis.

## Source & Attribution

- **Title**: *Hamiltonian Cycles in Signed and Multisigned Complete Graphs*
- **Author(s)**: Xiyong Yan
- **Copyright**: Copyright © 2025 Xiyong Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.10612 (`arXiv:2502.10612v1`, submitted 2025-02-14; arXiv math.CO (2025);)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2502_10612.lean` and `Papers/arxiv_2502_10612/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes every definition, lemma, and theorem in Sections 1–5 of `arXiv:2502.10612v1` in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Multisigned and signed graph foundations (§2)**:
  - Models the multisign group $G = \{-1, +1\}^m$ as `MultisignGroup m := Fin m → ℤˣ` under componentwise multiplication, edge multisigns on an underlying graph `Γ : SimpleGraph V` via `Γ.EdgeLabeling (MultisignGroup m)` (and ordinary signs via `Γ.EdgeLabeling ℤˣ`), walk multisigns `walkMultisign` bridged to `SimpleGraph.Walk.sign`, balanced multisigned graphs `IsMultisignBalanced` bridged to `SimpleGraph.IsBalanced`, and `3`-clique triangle multisigns `triangleMultisign` and signs `triangleSign` bridged to cycles of length `3`.
- **The Hourglass Lemma (§3)**:
  - Constructs forward-indexed cycles `vertexCycle` on `completeGraph V` and the involutive 2-opt segment reversal `twoOptPerm` / `twoOptEquiv` (with cyclic index successor `cycSucc`), proving that $v_1 v_2 \dots v_n$ and $v_1 \dots v_i v_j v_{j-1} \dots v_{i+1} v_{j+1} \dots v_n$ share the same multisign if and only if $\sigma(v_i v_{i+1})\sigma(v_j v_{j+1}) = \sigma(v_i v_j)\sigma(v_{i+1} v_{j+1})$ whenever $i < j$ and $v_i, v_{i+1}, v_j, v_{j+1}$ are pairwise distinct (`hourglass_walkMultisign_eq_iff`).
- **Fan triangulation, balance characterization & Consistent Triangle Multisign Lemma (§4)**:
  - Decomposes any cycle $P$ of length $k \ge 3$ in `completeGraph V` into its $k - 2$ fan triangles $\triangle v_1 v_r v_{r+1}$, establishing $\sigma(P) = \prod_{r} \sigma(\triangle v_1 v_r v_{r+1})$ (`walkMultisign_eq_prod_fanTriangle_of_isCycle`).
  - Proves that a multisigned complete graph on any vertex type `V` is unbalanced if and only if it contains a triangle with non-identity multisign (`not_isMultisignBalanced_iff_exists_triangle`), and that if all Hamiltonian cycles in $K_n$ ($n \ge 4$) share a common multisign then all triangles share a common multisign (`triangleMultisign_eq_of_forall_isHamiltonianCycle_eq`).
- **Classification of Hamiltonian cycle multisigns and signs (§5)**:
  - Establishes for multisigned complete graphs $K_n$ ($n \ge 4$) the complete characterization of when all Hamiltonian cycles have a fixed non-identity multisign $g \neq e$ (`forall_isHamiltonianCycle_walkMultisign_eq_of_ne_one_iff`), when all Hamiltonian cycles have the identity multisign $e$ (`forall_isHamiltonianCycle_walkMultisign_eq_one_iff`), and when at least two Hamiltonian cycles have distinct multisigns (`exists_isHamiltonianCycle_walkMultisign_ne_iff`).
  - Deduces the corresponding classification for signed complete graphs $K_n$ ($n \ge 4$) via the $m = 1$ specialization `toSingletonMultisign` (`forall_isHamiltonianCycle_sign_eq_neg_one_iff`, `forall_isHamiltonianCycle_sign_eq_one_iff`, `exists_pos_and_neg_isHamiltonianCycle_iff`), together with concrete intended-domain witnesses on $K_4$ (`Fin 4`) and $K_5$ (`Fin 5`).

## Module Mapping

| Source Section (`article..tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2 Preliminaries, §3 Lemma 3.1, §4 Lemma 4.1 | `MultisignGroup`, `walkMultisign`, `IsMultisignBalanced`, `triangleMultisign`, `triangleSign`, `vertexCycle`, `twoOptPerm` / `twoOptEquiv`, Hourglass Lemma, and fan triangulation of cycles | [`Hourglass.lean`](Papers/arxiv_2502_10612/Hourglass.lean) |
| §4 Lemmas 4.2–4.3, §5 Theorems 5.1–5.2 | Unbalanced complete graph characterization, Consistent Triangle Multisign Lemma, classification of Hamiltonian cycle multisigns and signs on $K_n$ ($n \ge 4$), and $K_4$/$K_5$ witnesses | [`HamiltonianSigns.lean`](Papers/arxiv_2502_10612/HamiltonianSigns.lean) |
| Umbrella re-export | Re-exports both modules under `namespace Papers.arxiv_2502_10612` | [`Papers/arxiv_2502_10612.lean`](Papers/arxiv_2502_10612/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2502_10612'
lake exe module-system 'Papers.arxiv_2502_10612'
```
