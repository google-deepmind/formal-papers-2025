# Formalization of `arXiv:2507.09670`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Saak Gabriyelyan and Evgenii Reznichenko, *"Functions on products $X \times Y$ with applications to Ascoli spaces, $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces"* (`arXiv:2507.09670v1`).

## Scope & Verification

All definitions, constructions, diagrams, propositions, lemmas, theorems, corollaries, and counterexample constructions in `arXiv:2507.09670v1` (Sections 1–5) are formalized and proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.

## Module Structure

### Reusable Topological Infrastructure (`PaperLib`)

- `PaperLib.Topology.ContinuousMap.AscoliSpace` — $k$-continuous maps, $k_{\mathbb{R}}$-spaces, $s_{\mathbb{R}}$-spaces, Ascoli spaces, sequentially Ascoli spaces, $R$-quotient maps, locally functionally bounded spaces, adjoint characterizations of $R$-quotient maps, preservation under products with locally compact spaces, completeness of $C_k(X)$ on $k_{\mathbb{R}}$-spaces, and disjoint-sum stability.
- `PaperLib.Topology.Compactification.DieudonneCompletion` — compatible uniform structure induced by the universal symmetric uniformity, Dieudonné completion $\mu_D X$, $\mu$-completion $\mu X$, universal continuous extensions into complete uniform spaces and realcompact spaces, and weight-preserving embeddings into Tychonoff cubes $[0, 1]^I$.
- `PaperLib.Topology.Compactness.SelectiveCompactness` — near sequentially compact spaces, selectively $\omega$-bounded spaces, the Fréchet–Urysohn fan $S_\omega$, and the characterization of selectively $\omega$-bounded spaces as pseudocompact Ascoli spaces.

### Paper Formalization (`Papers.arxiv_2507_09670`)

- `Papers.arxiv_2507_09670.Preliminaries` (Sections 1 & 2) — Classical characterization of $k_{\mathbb{R}}$-spaces via completeness of $C_k(X)$, the introductory implication diagram among sequential, Fréchet–Urysohn, $k$-, $k_{\mathbb{R}}$-, $s_{\mathbb{R}}$-, Ascoli, and sequentially Ascoli spaces, $R$-quotient map characterizations, Okunev–Páramo product preservation with locally compact spaces, and Noble's theorem on $k_{\mathbb{R}}$-products including $\mathbb{R}^{\aleph_n}$ and $\omega_1^{\aleph_n}$.
- `Papers.arxiv_2507_09670.AscoliCharacterizations` (Section 3, part 1) — Selectively $\omega$-bounded characterization of Ascoli and sequentially Ascoli spaces, $R$-quotient and open-hereditary permanence of Ascoli spaces, characterization of Ascoli spaces via $R$-quotient maps from disjoint sums of compact spaces, dense-subspace extension theorems, and completion invariance (`μ X ⊆ Y ⊆ υ X`, `X ⊆ Y ⊆ β X`, and `ℕ ∪ {z} ⊆ βℕ`).
- `Papers.arxiv_2507_09670.PseudocompactEmbeddings` (Section 3, part 2) — Pseudocompactness hierarchy diagram, pseudocompact Ascoli spaces that fail to be $k_{\mathbb{R}}$-spaces (`Σ(2^{\aleph_1})`), and weight-preserving embeddings of arbitrary Tychonoff spaces into pseudocompact Ascoli spaces and pseudocompact $s_{\mathbb{R}}$-spaces.
- `Papers.arxiv_2507_09670.ProductSpaces` (Section 4) — Permanence and non-permanence of $k_{\mathbb{R}}$-, $s_{\mathbb{R}}$-, and Ascoli properties under products: local compactness vs. $k_{\mathbb{R}}$/$s_{\mathbb{R}}$ products with arbitrary $k_{\mathbb{R}}$/$s_{\mathbb{R}}$ spaces, $k_{\mathbb{R}} \times \text{compact}$ and $s_{\mathbb{R}} \times \text{compact}$ product theorems, equivalence of local pseudocompactness and local functional boundedness, and products of $k_{\mathbb{R}}$-spaces with $\mu$-spaces.
- `Papers.arxiv_2507_09670.OmegaOneProducts` (Section 4, Remark 4.1(i)) — Proof that $\omega_1^{\aleph_2}$ is an $\omega$-bounded Tychonoff $k_{\mathbb{R}}$-space (hence Ascoli and $s_{\mathbb{R}}$) that is not a $k$-space.
- `Papers.arxiv_2507_09670.SRSpaceExamples` (Section 4, Remark 4.1(ii)) — Construction of a pseudocompact Tychonoff space $X$ of weight $\mathfrak{c}$ that is not countably compact, together with the proof that $X^{\omega_1}$ is a pseudocompact $s_{\mathbb{R}}$-space (hence sequentially Ascoli) that is neither a $k$-space nor countably compact.
- `Papers.arxiv_2507_09670.CompactlySupportedMeasures` (Section 5, infrastructure) — Compactly supported regular Borel signed measures $M_c(Z)$, total variation norm, Dirac measures, canonical pairing with $C(Z, \mathbb{R})$, and weak$^*$ topology $\sigma(M_c(Z), C(Z, \mathbb{R}))$.
- `Papers.arxiv_2507_09670.DualCharacterization` (Section 5) — Riesz–Markov–Kakutani identification $C_k(Z)' \cong M_c(Z)$, weak$^*$ compactness of equicontinuous closed disks, polar identification $[K; \varepsilon]^\circ = \{\mu \in M_c(Z) : \mathrm{supp}(\mu) \subseteq K, \|\mu\| \le 1/\varepsilon\}$, Grothendieck's Completeness Theorem applied to $C_k(Z)$, and the dual characterization of Tychonoff $k_{\mathbb{R}}$-spaces.

## Formalization Notes

- **Proposition 3.11(iii) (`Papers.arxiv_2507_09670.p_Ascoli_non_kR_pseudocompact`)**: The formalization includes the explicit hypothesis `X.Nonempty` for part (iii) (`¬ IsKRSpace Y`). When $X = \emptyset$, the space $Y = S$ (`countableSupportCube Λ`) is Fréchet–Urysohn and hence a $k_{\mathbb{R}}$-space, so nonemptiness of $X$ is needed for the characteristic function $\mathbf{1}_X$ to be discontinuous.
- **Theorem 3.13 (`Papers.arxiv_2507_09670.t_Tych_embed_ps_Ascoli_2`)**: To cover arbitrary Tychonoff spaces $X$ without assuming $X$ is nonempty, the proof handles the `IsEmpty X` branch separately, constructing a pseudocompact Ascoli non-$k_{\mathbb{R}}$-space $Y$ of weight $\max\{w(X), \aleph_2\}$ into which the empty space embeds as a closed subspace.
- **Open Problems (Problems 3.15, 3.16, and 4.11)**: The open problems stated in the paper are intentionally omitted from the formalization, as they are open research questions rather than proved results.

## Source & Attribution

- **Title**: *Functions on products $X \times Y$ with applications to Ascoli spaces, $k_{\mathbb{R}}$-spaces and $s_{\mathbb{R}}$-spaces*
- **Authors / Creators**: Saak Gabriyelyan, Evgenii Reznichenko
- **Copyright**: Copyright © 2025 the author(s)
- **Source Identifier & URL**: `arXiv:2507.09670v1` (<https://arxiv.org/abs/2507.09670>)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind in accordance with Section 5 of CC BY 4.0.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated derivative work adapted from the original preprint by translating its definitions, theorems, and proofs into formal Lean 4 code.
- **Non-Endorsement**: No endorsement of this formalization by the original authors or arXiv is implied.
