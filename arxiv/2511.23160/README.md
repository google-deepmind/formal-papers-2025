# Efficient Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Saumya Shah and Patrick Rebentrost, *Efficient Identification
of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory* (`arXiv:2511.23160`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Efficient Identification of Permutation Symmetries in Many-Body Hamiltonians via Graph Theory*
- **Author(s)**: Saumya Shah, Patrick Rebentrost
- **Copyright**: Copyright © 2025 Saumya Shah, Patrick Rebentrost (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.23160 (`arXiv:2511.23160v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All mathematical definitions, operator-level equivalences, main propositions (Propositions 1–3),
and analytical symmetry characterizations for the physical models studied in Sections III–V of
`main.tex` are formalized unconditionally under standard Lean
axioms inside `namespace Papers.arxiv_2511_23160`. Empirical Python/NetworkX/Nauty software
experiments in Section V are outside the scope of formal proof, while every analytical symmetry
group and generator claim verified in Tables 1–5 is formally proved.

### Modules

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2511_23160/Defs.lean` | `PauliOp`, `NonTrivialPauli`, `PauliString`, `PauliHamiltonian`, `termSet`, `symmetryGroup`, `PermEquiv`, `ColoredGraph`, `ColoredGraph.Iso`, `ColoredGraph.Aut`, `hamiltonianGraph` |
| `Papers/arxiv_2511_23160/Operator.lean` | Hilbert-space matrix realization (`pauliMatrix`, `hamiltonianMatrix`, `qubitPermMatrix`) via `Cslib.Quantum.pauliString`, basis completeness (`pauliMatrixBasis`), and `[H, U_σ] = 0 ↔ σ ∈ G_H` |
| `Papers/arxiv_2511_23160/Isomorphism.lean` | **Proposition 1** (`symmetryGroupMulEquivAut`), **Proposition 2** (`permEquiv_iff_nonempty_graphIso`), exact vertex/edge counts |
| `Papers/arxiv_2511_23160/DegreeBound.lean` | `IsKLocal`, `interactionGraph`, `HasBoundedInteractionDegree`, **Proposition 3** (`hamiltonianGraph_maxDegree_le`, `hamiltonianGraph_maxDegree_O1`), and sharp repaired qubit degree bound |
| `Papers/arxiv_2511_23160/Models.lean` | Master `graphTFIM` theorem, 1D PBC/OBC/inhomogeneous TFIM, 2D `2 × 2` square-lattice TFIM, mean-field Heisenberg XXX model, and general-`n` generator theorems |
| `Papers/arxiv_2511_23160/Validation.lean` | Concrete validation checks (Tables 1–4), Example Eq. `eq:exampleforgraph`, formalization-note counterexamples, and joint non-vacuity witnesses |
| `Papers/arxiv_2511_23160.lean` | Re-export entry point |

### Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2511_23160.*`) |
| :--- | :--- |
| Sec. III.1, Eq. `eq:hamdef`, `eq:symcom` (`L164–197`) | `PauliHamiltonian`, `termSet`, `pauliMatrixBasis`, `hamiltonianMatrix`, `mem_symmetryGroup_iff_commute`, `mem_symmetryGroup_iff_termSet` |
| Sec. III.2 (`L199–210`) | `ColoredGraph`, `ColoredGraph.Iso`, `ColoredGraph.Aut`, `ColoredGraph.autToPermHom_injective` |
| Sec. IV.1 (`L330–352`, Eq. `eq:exampleforgraph`) | `hamiltonianGraph`, `hamiltonianSimpleGraph_isBipartite`, `hamiltonianGraphRelabelIso`, `exampleGraphHamiltonian`, `exampleGraphHamiltonian_properties` |
| Sec. IV.2, **Proposition 1** (`L372–446`) | `symmetryToAutHom`, `symmetryToAutHom_injective`, `symmetryToAutHom_surjective`, `symmetryGroupMulEquivAut` |
| Sec. IV.2, **Proposition 2** (`L453–501`) | `graphIsoOfPermEquiv`, `permEquivOfGraphIso`, `permEquiv_iff_nonempty_graphIso` |
| Sec. IV.3, **Proposition 3** (`L507–537`, Eq. `eq:lim_degvt`) | `termVertex_degree_le_of_isKLocal`, `qubitVertex_degree_le_exactWeight`, `qubitVertex_degree_le`, `hamiltonianGraph_degree_le`, `hamiltonianGraph_maxDegree_le`, `hamiltonianGraph_maxDegree_O1` |
| Sec. III.3.1 & V.1, 1D PBC TFIM (`L226–241`, Table 1) | `tfim1DPBC`, `tfim1DPBC_symmetryGroup_iso_dihedral`, `tfim1DPBC_graphAut_iso_dihedral`, `table1GenP2_mul_table1GenP1`, `tfim1DPBC_table1_generators`, `table1_n5_cycle_forms` |
| Sec. III.3.1 & V.1, 1D OBC TFIM (`L242`, Table 2) | `tfim1DOBC`, `tfim1DOBC_symmetryGroup_iso_c2`, `tfim1DOBC_symmetryGroup_eq_closure_rev`, `tfim1DOBC_card_symmetryGroup` |
| Sec. III.3.1 & V.1, 1D Inhomogeneous TFIM (`L244–247`, Table 3) | `tfim1DInhomOBC`, `tfim1DInhomOBC_symmetryGroup_eq_bot` |
| Sec. III.3.2 & V.1, 2D Square TFIM (`L248–302`, Table 4) | `tfim2DSquare`, `tfim2DSquare_symmetryGroup_iso_dihedral4`, `tfim2DSquare_table4_generators` |
| Sec. III.4 & V.2, Mean-Field Heisenberg XXX (`L304–327`, Table 5) | `heisenbergMeanField`, `heisenbergMeanField_symmetryGroup_eq_top`, `heisenbergMeanField_graphAut_iso_perm`, `adjacentSwaps_closure_eq_top` |

## Formalization Notes

All three main propositions of `arXiv:2511.23160` hold as stated; during formalization, four minor
intermediate-step and example discrepancies in `main.tex` were
identified, witnessed by compiling counterexample theorems under standard Lean axioms, and
resolved with sharp repaired statements:

1. **Intermediate qubit-degree bound and term-vs-qubit maximum in the proof of Proposition 3
   (`main.tex:523–533`, Eq. `eq:lim_degvq`)**:
   - The proof counts only terms of exact weight `k`, writing
     `deg(v_Q) ≤ C(d, k - 1) · 3^k` (Eq. `eq:lim_degvq`, `main.tex:525–527`). Because a `k`-local
     Hamiltonian may also contain lower-weight terms of weights `1 ≤ s < k`, this inequality does
     not hold in general:
     - `counterexample_eq_lim_degvq_zero`: for `H = X₁ + Y₁ + Z₁` on 1 qubit (`k = 2, d = 0`),
       `deg(q₁) = 3 > C(0, 1) · 3² = 0`.
     - `counterexample_eq_lim_degvq_pos`: even when `d ≥ k - 1`, taking all 3 single-qubit terms on
       qubit 0 and all 9 two-qubit terms on `{0, 1}` (`k = 2, d = 1`) yields
       `deg(q₀) = 12 > C(1, 1) · 3² = 9`.
   - The proof also writes `max_{v_T} deg(v_T) ≤ max_{v_Q} deg(v_Q)` (`main.tex:533`), which fails
     for `H = Z₁ Z₂ Z₃` (`k = 3, d = 2`), where `deg(v_T) = 3 > 1 = deg(q_i)` for every qubit
     (`counterexample_max_term_le_max_qubit`).
   - **Resolution**: Eq. `eq:lim_degvq` holds verbatim when every term has exact weight `k ≥ 1`
     (`qubitVertex_degree_le_exactWeight`). For general `k`-local Hamiltonians, summing over all
     weights `1 ≤ s ≤ k` yields the sharp bound
     `qubitDegreeBound k d = ∑_{r=0}^{k-1} C(d, r) · 3^{r+1}`, which bounds both qubit and term
     vertex degrees (`qubitVertex_degree_le`, `termVertex_degree_le_qubitDegreeBound`) and
     establishes Proposition 3 (`hamiltonianGraph_maxDegree_le`, `hamiltonianGraph_maxDegree_O1`).

2. **Generating set for the 2D `2 × 2` square-lattice TFIM (`main.tex:291–302`)**:
   - Section III.3.2 states that `G_H ≅ D_4` (order 8) is generated by the horizontal reflection
     `P_{1.5} = (1 2)(3 4)` and the vertical reflection `P_{2.5} = (1 4)(2 3)`. These two
     involutions commute and generate only the Klein four-group `V_4` of order 4 (omitting the
     diagonal reflection `(2 4)` and 4-cycles), as proved in `counterexample_tfim2d_generators_v4`.
   - **Resolution**: The full symmetry group is indeed `D_4` of order 8
     (`tfim2DSquare_symmetryGroup_iso_dihedral4`), and the generators `{(2 4), (1 2)(3 4)}`
     reported in Table 4 (`main.tex:629`) do generate `G_H` (`tfim2DSquare_table4_generators`).

3. **Composition formula for Table 4 generators (`main.tex:634`)**:
   - Section V.1 states that `P_{1.5} ∘ (2 4) = P_{2.5}`. In fact, `P_{1.5} ∘ (2 4) = (1 2 3 4)`
     is a 4-cycle of order 4 rather than the involution `P_{2.5} = (1 4)(2 3)`; the vertical
     reflection is instead the conjugate `(2 4) ∘ P_{1.5} ∘ (2 4)`
     (`counterexample_tfim2d_comp_ne_vertical`).

4. **Indexing and minimum-size clarifications for 1D TFIM variants (`main.tex:242, 246, 599`)**:
   - For 1-based sites `{1, …, n}` under open boundary conditions, Section III.3.1 (`main.tex:242`)
     writes `P_{(n-1)/2}`, whereas Section V.1 (`main.tex:599`) writes the correct 1-based
     midpoint `P_{(n+1)/2}` (`P_3, P_{4.5}, P_{5.5}` for `n = 5, 8, 10`). For `n = 5`, 1-based
     `P_2` is not a symmetry while `P_3` generates `C_2` (`counterexample_obc_axis_index`,
     `tfim1DOBC_symmetryGroup_eq_closure_rev`).
   - For the 1D inhomogeneous OBC TFIM (`main.tex:246`), trivial symmetry requires `n ≥ 3`
     (`tfim1DInhomOBC_symmetryGroup_eq_bot`); when `n = 2` with a uniform transverse field, the
     single edge is invariant under swapping the two sites (`counterexample_inhom_tfim_two`).
