# Rado's Graph has no Quantum Symmetry

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Husam Ismaeel, *"Rado's Graph has no Quantum Symmetry"* (`arXiv:2511.17536v1`).

## Source & Attribution

- **Title**: *Rado's Graph has no Quantum Symmetry*
- **Author(s)**: Husam Ismaeel
- **Copyright**: Copyright © 2025 Husam Ismaeel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.17536 (`arXiv:2511.17536v1`); arXiv math.QA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, remarks, Lemma 3.1, and Theorem 3.1 from `arXiv:2511.17536v1` are formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
extra axioms and no `sorry`.

- **Canonical carriers**: Built directly on `TauCeti.radoGraph`,
  `SimpleGraph.HasExtensionProperty`, and `TauCeti.nonempty_iso_radoGraph_iff` from `TauCeti`,
  together with the reusable `PaperLib` theories of Hilbert-space quantum permutations, quantum
  graph automorphisms, quantum symmetry, and the quadratic-residue Rado graph on primes
  `p ≡ 1 (mod 4)`.
- **Generalizations**: Lemma 3.1 (`lemma_finiteSum`) and Theorem 3.1
  (`commute_of_hasExtensionProperty`) hold over any `RCLike` scalar field `𝕜` (including both `ℝ`
  and `ℂ`) and any simple graph satisfying `SimpleGraph.HasExtensionProperty`. Moreover, Lemma 3.1
  omits the unused vertex-distinctness hypothesis `y ≠ t` from the source statement, and
  Theorem 3.1 is instantiated explicitly on both `TauCeti.radoGraph` and
  `SimpleGraph.radoPrimesGraph`.

## Module Map

### Paper Formalization (`namespace Papers.arxiv_2511_17536`)

- `Papers/arxiv_2511_17536.lean` — root export module.
- `Papers/arxiv_2511_17536/QuantumSymmetry.lean` — Section 2 preliminaries: Definition 2.1
  (`quantumPermutation_iff_paper`), classical permutation embedding on `ℂ`
  (`classicalPermutationℂ`), Definition 2.2 (`quantumAutomorphism_iff_paper`), classical graph
  automorphism embedding on `ℂ` (`classicalAutomorphismℂ`), quantum symmetry
  (`hasQuantumSymmetry_iff_paper`), and Rado graph characterizations
  (`radoPrimesGraph_is_radoGraph`, `countable_hasExtensionProperty_iff_iso_radoGraph`).
- `Papers/arxiv_2511_17536/NoQuantumSymmetry.lean` — Section 3 main results: Lemma 3.1
  (`lemma_finiteSum`), Theorem 3.1 (`commute_of_hasExtensionProperty`, `radoGraph_commute`,
  `radoPrimesGraph_commute`), non-existence of quantum symmetry (`radoGraph_no_quantumSymmetry`,
  `radoPrimesGraph_no_quantumSymmetry`), and an explicit classical-automorphism witness on
  `TauCeti.radoGraph` (`radoGraph_classicalQuantumAutomorphism`).

### Reusable Library Extensions (`PaperLib`)

- `PaperLib/Combinatorics/SimpleGraph/QuantumAutomorphism.lean` — Hilbert-space theory of
  quantum permutations (`QuantumSymmetry.IsQuantumPermutation`), quantum graph automorphisms
  (`SimpleGraph.IsQuantumAutomorphism`), quantum symmetry (`SimpleGraph.HasQuantumSymmetryOver`,
  `SimpleGraph.HasQuantumSymmetry`), complement and isomorphism invariances, commutativity for at
  most `3` vertices (`not_hasQuantumSymmetry_completeGraph_fin_three`), and a concrete quantum
  symmetry witness on `K_4` (`hasQuantumSymmetry_completeGraph_fin_four`).
- `PaperLib/Combinatorics/SimpleGraph/RadoGraph.lean` — nonemptiness, infinitude, and
  isomorphism invariance of `SimpleGraph.HasExtensionProperty`, together with the quadratic-residue
  prime graph `SimpleGraph.radoPrimesGraph`, proof of `hasExtensionProperty_radoPrimesGraph` via
  Chinese remaindering, Dirichlet's theorem on primes in arithmetic progressions, and quadratic
  reciprocity, and `SimpleGraph.nonempty_iso_radoPrimesGraph_radoGraph`.
