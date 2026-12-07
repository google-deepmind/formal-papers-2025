# Formalization of *On prime coprime graphs of certain finite groups* (`arXiv:2507.15993v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On prime coprime graphs of certain finite groups*
- **Author(s)**: Ravi Ranjan, Shubh N. Singh
- **Copyright**: Copyright © 2025 Ravi Ranjan, Shubh N. Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.15993 (`arXiv:2507.15993v1`, version `arXiv:2507.15993v1`, staged from `arxiv-version-21july2025.tex`); DOI: https://doi.org/10.22049/cco.2026.30921.2661; *Communications in Combinatorics and Optimization*, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This package formalizes all 33 compiled results across Sections 2–6 of Ravi Ranjan and Shubh N. Singh, *"On prime coprime graphs of certain finite groups"* (`arXiv:2507.15993v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiomatic assumptions.

All paper-specific declarations live inside `namespace Papers.arxiv_2507_15993` and are stated directly on canonical `SimpleGraph`, `Multiplicative (ZMod n)`, `DihedralGroup n`, and `QuaternionGroup n` carriers, building on two reusable library modules:

- `PaperLib.Combinatorics.SimpleGraph.KLPartition`: `(k, ℓ)`-partitions (`SimpleGraph.IsKLPartition`, `SimpleGraph.IsKLGraph`), split-graph equivalences, `H`-substitution and complete-join recognition isomorphisms, and join degree/clique-number formulas.
- `PaperLib.Combinatorics.SimpleGraph.Toughness`: `1`-toughness (`SimpleGraph.IsOneTough`) and the component-count obstruction to Hamiltonicity (`SimpleGraph.IsHamiltonian.card_connectedComponent_induce_compl_le_ncard`, `SimpleGraph.not_exists_isHamiltonianCycle_of_ncard_lt_card_connectedComponent`).

One statement discrepancy in the source preprint (Section 6, vertex degree of coset elements of order `4` in `Q_n` when `n` is odd) is documented below under `## Formalization Notes` with a compiling counterexample on `QuaternionGroup 3` and its complete repaired characterization.

## Module Map

| Module | Sections Covered | Main Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2507_15993.lean` | Umbrella | Re-exports all seven paper modules. |
| `Papers/arxiv_2507_15993/PrimeCoprimeGraph.lean` | Sections 1–2 | Paper-scoped definition and general theory of the prime coprime graph `Group.primeCoprimeGraph G`, dominating-vertex locus `Group.primeCoprimeDomSet G`, EPO-groups `Group.IsEPOGroup G`, universal-vertex characterization, completeness criterion, join decomposition, and exact-order slices. |
| `Papers/arxiv_2507_15993/Preliminaries.lean` | Section 2 & shared decompositions | Cyclic order-slice counts (`\varphi(d)`), Euler's totient product formula, dominating-set cardinalities for `Z_n`, `D_n`, `Q_n`, dihedral complete-join decomposition (`Θ(D_n) ≅ Θ(Z_n) ∨ K_n`), odd-index dicyclic complete-join decomposition (`Θ(Q_n) ≅ Θ(Z_{2n}) ∨ E_{2n}`), and `H`-substitution join lemmas. |
| `Papers/arxiv_2507_15993/KLPartitionsCyclicDihedral.lean` | Section 3 (opening, Subsections 3.1 & 3.2) | Prime-order and semiprime-order groups (`|G| = p`, `|G| = pq`), Figures 1–3 base graphs, and `H`-join / `(k, 1)`-partition theorems for cyclic groups (`Z_{p^m}`, `Z_{pq^m}`, `Z_{p^ℓ q^m}`, `Z_{pqr}`) and dihedral groups (`D_p`, `D_{pq}`, `D_{p^m}`, `D_{pq^m}`, `D_{p^ℓ q^m}`, `D_{pqr}`). |
| `Papers/arxiv_2507_15993/KLPartitionsDicyclic.lean` | Section 3 (Subsection 3.3) | Figures 4–6 base graphs and `H`-join / `(k, 1)`-partition theorems for dicyclic and generalized quaternion groups (`Q_p`, `Q_{2p}`, `Q_{pq}`, `Q_{2^m}`, `Q_{p^m}`). |
| `Papers/arxiv_2507_15993/Hamiltonian.lean` | Section 4 | Elementary proof of the Ranjan–Singh Euler totient inequality and complete Hamiltonicity characterizations for `Θ(Z_n)`, `Θ(D_n)`, and `Θ(Q_n)`. |
| `Papers/arxiv_2507_15993/CliqueNumber.lean` | Section 5 | Exact clique-number formulas for `Θ(Z_n)` (intrinsic and canonical-factorization forms), `Θ(D_n)`, and `Θ(Q_n)` (even and odd `n`). |
| `Papers/arxiv_2507_15993/VertexDegree.lean` | Section 6 | Dominating-vertex degrees, Euler totient divisor-sum identity, composite-order vertex degree formulas for `Θ(Z_n)`, `Θ(D_n)`, and `Θ(Q_n)`, plus the odd-index dicyclic counterexample (`counterexample_degree_quaternion_three_xa`) and complete repair. |

## Formalization Notes

### Vertex degree of composite-order elements in `Θ(Q_n)` for odd `n`

- **Compiled source location**: `arXiv:2507.15993v1`, Section 6 (*Vertex Degree*), Proposition on `deg_{Θ(Q_n)}(x)` (`arxiv-version-21july2025.tex`, lines 1058–1069).
- **Compiled statement**: Let `x` be an element of composite order `d` in the dicyclic group `Q_n` (standing assumption `n ≥ 2`, line 578). The proposition states that
  $$\deg_{\Theta(Q_n)}(x) = \begin{cases} 2n + \deg_{\Theta(\mathbb{Z}_{2n})}(x) & \text{if } 4 \nmid d, \\ \deg_{\Theta(\mathbb{Z}_{2n})}(x) & \text{if } 4 \mid d. \end{cases}$$
- **Clarification**: The proof identifies the cyclic subgroup `⟨a⟩ ≤ Q_n` of order `2n` with `ℤ_{2n}` and implicitly assumes that `x` corresponds to an element of order `d` inside `⟨a⟩`. When `n` is **odd** (`n ≥ 3`), `4 ∤ 2n`, so `ℤ_{2n}` contains no element of order `4`, whereas every coset element `x ∈ Q_n \ ⟨a⟩` has composite order `d = 4` (so `4 ∣ d`). In `Θ(Q_n)`, such a coset element `x` is non-adjacent to all elements of `Q_n \ ⟨a⟩` and adjacent to all `2n` elements of `⟨a⟩` (since every divisor `m ∣ 2n` satisfies `gcd(4, m) ∈ {1, 2}`), giving `deg_{Θ(Q_n)}(x) = 2n`. Because `Θ(ℤ_{2n})` is a simple graph on `2n` vertices, every vertex `y ∈ ℤ_{2n}` has `deg_{Θ(ℤ_{2n})}(y) ≤ 2n - 1 < 2n`, so the `4 ∣ d` clause cannot match `deg_{Θ(ℤ_{2n})}(y)` for any `y ∈ ℤ_{2n}`.
- **Counterexample in Lean**: `Papers.arxiv_2507_15993.counterexample_degree_quaternion_three_xa` (`Papers/arxiv_2507_15993/VertexDegree.lean`) proves under standard Lean axioms on `QuaternionGroup 3` (`n = 3 ≥ 2`, order `12`) and `Multiplicative (ZMod 6)` that `x = QuaternionGroup.xa 0` has composite order `4` (`4 ∣ orderOf x`), lies outside `Set.range QuaternionGroup.a`, and satisfies `(Group.primeCoprimeGraph (QuaternionGroup 3)).degree x = 6`, while `∀ y : Multiplicative (ZMod 6), (Group.primeCoprimeGraph (Multiplicative (ZMod 6))).degree y < 6`.
- **Sharp repair**:
  1. For every `x = QuaternionGroup.a i ∈ ⟨a⟩` (any `n ≠ 0`, including all composite-order elements), the original two-case formula holds verbatim (`Papers.arxiv_2507_15993.degree_primeCoprimeGraph_quaternion_a`).
  2. When `n` is even (`n ≠ 0`), `4 ∣ 2n`, so `ℤ_{2n}` contains elements of order `4` and every `x ∈ Q_n` (including all composite-order and coset elements `x ∈ Q_n \ ⟨a⟩`) satisfies the original two-case formula with any `y ∈ ℤ_{2n}` of order `d` (`Papers.arxiv_2507_15993.degree_primeCoprimeGraph_quaternion_of_even`).
  3. Across all `n ≠ 0` and all elements `x ∈ Q_n` of order `d` (in particular, all composite-order elements), the complete three-branch characterization is:
     - if `4 ∤ d`, then `x ∈ ⟨a⟩` and `deg_{Θ(Q_n)}(x) = 2n + deg_{Θ(ℤ_{2n})}(y)` for the corresponding `y ∈ ℤ_{2n}`;
     - if `4 ∣ d` and `n` is even, then `deg_{Θ(Q_n)}(x) = deg_{Θ(ℤ_{2n})}(y)` for any `y ∈ ℤ_{2n}` of order `d`;
     - if `4 ∣ d` and `n` is odd, then `x ∈ Q_n \ ⟨a⟩` and `deg_{Θ(Q_n)}(x) = 2n` (`Papers.arxiv_2507_15993.degree_primeCoprimeGraph_quaternion_xa` and `Papers.arxiv_2507_15993.degree_primeCoprimeGraph_quaternion`).
