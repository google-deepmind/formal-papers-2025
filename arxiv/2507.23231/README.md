# Perfecting the Line Graph (`arXiv:2507.23231v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, *"Perfecting the Line Graph"*,
[arXiv:2507.23231v3](https://arxiv.org/abs/2507.23231v3) (2026). Original paper copyright (c) 2026 the
author(s), licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see <https://creativecommons.org/licenses/by/4.0/legalcode>). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied.

## Scope

Complete formalization of all 24 numbered statements (Definitions 1–2, Lemmas 1–3, Propositions
1–2, Theorems 1–14, and Corollaries 1–3) together with the worked `P_3` examples of Section 2.2.1,
the Gram positive-semidefiniteness bound of Section 4.1, the Paley second-eigenvalue and spectral
gap formulas of Section 6, and the iterated symmetric-lift recursions of Section 7, built natively
on `SimpleGraph`, `SimpleGraph.lineGraph`, `SignedGraph`, and polyhedral total dual integrality in
`PaperLib`.

## Module Overview

- `Papers/arxiv_2507_23231/Defs.lean`: Ordered and symmetric bipartite covers and line-graph lifts
  (`orderedBipartiteCover`, `orderedLift`, `symmetricBipartiteCover`, `symmetricLift`), intrinsic
  ordered-edge models (Lemma 1, Proposition 1), induced-subgraph embedding (Proposition 2),
  acyclic-orientation equivalence and `|𝒜(G)|` isomorphism-type bound (Lemma 2), and the `P_3`
  examples of Section 2.2.1.
- `Papers/arxiv_2507_23231/ConnectivityAndQuotient.lean`: Line-graph connectedness modulo isolated
  vertices (Theorem 1), ordered-lift connectivity (Corollary 1), symmetric-lift bipartiteness
  dichotomy (Theorem 2), `(2d - 2)`-regularity of symmetric lifts (Theorem 3), and the canonical
  involution quotient isomorphism `HL'₂(G) / ι ≃g L(G)` (Theorem 7).
- `Papers/arxiv_2507_23231/PerfectionAndBox.lean`: Perfection, claw-freeness, and odd-hole-freeness
  of ordered and symmetric lifts via König's edge-coloring theorem and Krausz's characterization
  (Theorem 4), clique and chromatic numbers `ω = χ = d` for nonempty finite `d`-regular lifts
  (Theorem 6 and Corollary 2), box-total dual integrality (`IsBoxPerfect`) via Hoffman–Kruskal total unimodularity
  and LP strong duality (Theorem 5), and strict separation from chordal graphs via the `6`-vertex
  sun `hajosGraph`.
- `Papers/arxiv_2507_23231/AntisymmetricSector.lean`: Antisymmetric signed overlap graph
  `antisymSignedGraph G ω`, potential switching equivalence and `±1`-diagonal conjugation (Lemma 3),
  oriented incidence Gram identity `Dᵀ D = M + 2I` and eigenvalue lower bound `-2`, separation of
  Whitney's exceptional pair `{K_3, K_{1,3}}` and Whitney refinement (Theorem 12), and the
  rule-based matrix representation on `antisymSubspace G` (Theorem 11).
- `Papers/arxiv_2507_23231/SpectrumAndRegular.lean`: Orthogonal symmetric/antisymmetric sector
  block diagonalization and multiset spectral decomposition (Theorem 8), rectangular Schur
  polynomial identity and regular-lift spectral theorem (Theorem 9), second eigenvalue and spectral
  gap of connected non-bipartite regular lifts (Theorem 10), and Ramanujan-type bounds
  (Corollary 3).
- `Papers/arxiv_2507_23231/ExamplesAndIteration.lean`: Complete-graph symmetric lifts `HL'₂(K_n)`
  for `n ≥ 4` including vertex/edge-transitivity, canonical `2`-to-`1` projection onto
  `johnsonGraph (Fin n) 2`, and four-eigenvalue spectrum (Theorem 13); Paley graphs `paleyGraph p`
  for primes `p ≡ 1 (mod 4)`, their exact spectrum, `HL'₂(G_p)` spectrum (Theorem 14), and second
  eigenvalue/gap; and iterated symmetric lifts `iteratedSymmetricLift G k` (Section 7).
- `Papers/arxiv_2507_23231/Counterexamples.lean`: Compiled shared-carrier counterexamples paired
  with the sharp hypotheses and formulas in `SpectrumAndRegular.lean` and
  `ExamplesAndIteration.lean`.

## Formalization Notes

### Regular-Lift Flat-Band Multiplicity Guard (`2 ≤ d`) in Theorem 9

Theorem 9 (`thm:regular-spectrum`) writes the `-2` multiplicity of `HL'₂(G)` for a `d`-regular
`n`-vertex graph as `n(d - 2)`. For `n > 0` and `d ∈ {0, 1}`, the integer `n(d - 2)` is strictly
negative (`2m < 2n`), so `-2` roots are cancelled from the two shifted `n`-multisets rather than
appended:
- `spectrumMultiset_symmetricLift_add_replicate_regular` (`SpectrumAndRegular.lean`) establishes the
  exact cancellation-free multiset identity valid for all `d : ℕ`, and
  `spectrumMultiset_symmetricLift_regular` proves the verbatim multiset union under the sharp guard
  `2 ≤ d` (which holds automatically in Theorems 10, 13, 14 and Corollary 3).
- `counterexample_regular_spectrum_d_eq_one` (`Counterexamples.lean`) proves on `G = K_2` (`d = 1`,
  `n = 2`) that `(symmetricLift G).spectrumMultiset = {0, 0}` (`-2` absent), whereas the unguarded
  shifted union contains `-2` and has size `4`; `counterexample_regular_spectrum_d_eq_zero` proves
  the analogous `d = 0` refutation on `⊥ : SimpleGraph (Fin 1)`.

### Second Eigenvalue and Spectral Gap of Paley Lifts in Section 6

Theorem 14 (`thm:paley-lift-spectrum`) holds verbatim (`spectrumMultiset_symmetricLift_paleyGraph`).
In the unnumbered prose computation immediately following Theorem 14, writing
`λ_± = (-1 ± √p) / 2` and `d = (p - 1) / 2`, one has `-λ_- = (1 + √p) / 2 > (-1 + √p) / 2 = λ_+`,
so `max(d - 2 + λ_+, d - 2 - λ_-) = d - 2 - λ_- = (p - 4 + √p) / 2` (rather than
`d - 2 + λ_+ = (p - 5 + √p) / 2`), giving spectral gap `(p - 3) - λ_2 = (p - 2 - √p) / 2` (rather
than `(p - 1 - √p) / 2`). Both sharp formulas are proved for all primes `p ≡ 1 (mod 4)` in
`secondAdjEigenvalue_and_gap_symmetricLift_paleyGraph` (`ExamplesAndIteration.lean`) and contrasted
at `p = 5` in `counterexample_paley_lift_prose_second_eigenvalue` (`Counterexamples.lean`).
