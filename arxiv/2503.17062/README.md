# Topologically Independent Sets in Topological Groups and Vector Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Spěvák, *"Topologically independent sets in topological groups and vector spaces"*, `arXiv:2503.17062v1` (submitted 2025-03-21).

## Formalization Notes

Source: Jan Spěvák, *"Topologically independent sets in topological groups and vector spaces"*, `arXiv:2503.17062v1` (`main.tex`).

### 1. Lemma 2.4: Non-Identity Power Condition

- **Source statement**: For a faithfully indexed topologically independent subset $A = \{a_n : n \in \mathbb{N}\}$ of a topological group $G$ and a sequence $(z_n)_{n \in \mathbb{N}}$ of nonzero integers, Lemma 2.4 states that $B = \{a_n^{z_n} : n \in \mathbb{N}\}$ is a faithfully indexed topologically independent subset of $G$.
- **Note**: When $G$ contains torsion elements, nonzero integer exponents $z_n \neq 0$ can satisfy $a_n^{z_n} = 1_G$. For instance, in the Hausdorff commutative topological group $G = (\mathbb{C}^\times)^{\mathbb{N}}$ of Section 2, let $a_n \in (\mathbb{C}^\times)^{\mathbb{N}}$ be defined by $a_n(n) = -1$ and $a_n(k) = 1$ for $k \neq n$, and set $z_n = 2 \neq 0$ for all $n \in \mathbb{N}$. Then $A = \{a_n : n \in \mathbb{N}\}$ is faithfully indexed and topologically independent, yet $a_n^{z_n} = 1_G$ for every $n \in \mathbb{N}$, so $B = \{1_G\}$ is neither faithfully indexed nor topologically independent (since $1_G \in B$ violates Definition 1.1).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2503_17062.counterexample_lemma_zpow_topologicallyIndependent` (`Papers/arxiv_2503_17062/ComplexPower.lean`).
  - Amended statements: `Papers.arxiv_2503_17062.topologicallyIndependent_zpow_range` and `Papers.arxiv_2503_17062.injective_zpow_of_topologicallyIndependent` (`Papers/arxiv_2503_17062/ComplexPower.lean`), replacing $z_n \neq 0$ with $\forall n \in \mathbb{N},\, a_n^{z_n} \neq 1_G$ (and `[T1Space G]` for injectivity, included in the paper's Hausdorff standing assumption in the introduction). In the sole downstream application inside the proof of Lemma 2.5, $a_n^{z_n} \notin \mathcal{U}(\{i\}, 1/2)$ holds by construction, which implies $a_n^{z_n} \neq 1_G$, so Lemma 2.5 and all subsequent results are unaffected.

### 2. Definition 1.2 and Proposition 4.4: Exclusion of $0_X \in A$

- **Source statement**: Unlike Definition 1.1 (*"A subset $A$ of nonzero elements of a topological group $G$..."*) and Theorem 3.8 (*"Let $A$ be a subset of nonzero elements..."*), Definition 1.2 and the norm-bound characterization in Proposition 4.4 omit the clause $0_X \notin A$, although the proof of Proposition 4.7 explicitly invokes it (*"because all $a_n$'s are nonzero, being elements of a topologically linearly independent set"*).
- **Note**: For $A = \{0\}$ in $X = \mathbb{R}$, every scalar multiple $r \cdot 0 = 0$ belongs to every zero-neighborhood $W$ and satisfies $\|r \cdot 0\| = 0 < 1$ (taking $U = \mathbb{R}$ in Definition 1.2 and $K = 1$ in Proposition 4.4). Without $0_X \notin A$, the singleton $\{0\} \subseteq \mathbb{R}$ would satisfy Definition 1.2 and the right-hand side of Proposition 4.4 while failing topological independence, linear independence (Lemma 3.3), minimality (Corollary 3.6), and uniform minimality (Theorem 4.5).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2503_17062.counterexample_zero_singleton_topologicallyLinearlyIndependent` (`Papers/arxiv_2503_17062/FreeBasis.lean`).
  - Amended statements: `Papers.arxiv_2503_17062.TopologicallyLinearlyIndependent` (`Papers/arxiv_2503_17062/Defs.lean`) includes `(0 : E) ∉ A`, and `Papers.arxiv_2503_17062.topologicallyLinearlyIndependent_iff_exists_norm_lt` (`Papers/arxiv_2503_17062/NormedMinimal.lean`) retains `(0 : X) ∉ A` on the norm-bound side so that Lemma 3.3, Corollary 3.6, Proposition 4.4, Theorem 4.5, and Proposition 4.7 all hold as stated.

### 3. Theorems 1.3, 2.1, and 2.7, and Corollary 2.8: Exclusion of $1_G \in A$ in Kalton Direct-Sum Equivalences

- **Source statement**: Each of Theorems 1.3, 2.1, and 2.7 and Corollary 2.8 states for an arbitrary subset $A \subseteq G$ that $A$ is topologically independent (and absolutely Cauchy summable in Theorem 2.1) if and only if $\langle A \rangle$ is the Tychonoff direct sum $\bigoplus_{a \in A} \langle a \rangle$ via the Kalton map $\mathcal{K}_A$.
- **Note**: For $A = \{1_G\}$, the cyclic subgroup $\langle 1_G \rangle = \{1_G\}$ is trivial, so $\bigoplus_{a \in \{1_G\}} \langle a \rangle$ is a singleton topological group and $\mathcal{K}_{\{1_G\}}$ is a topological group embedding onto $\langle \{1_G\} \rangle = \{1_G\}$ (and $\{1_G\}$ is absolutely Cauchy summable with $F = \{1_G\}$), whereas $\{1_G\}$ is not topologically independent because Definition 1.1 requires $1_G \notin A$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2503_17062.counterexample_one_singleton_isKaltonDirectSum` (`Papers/arxiv_2503_17062/FreeBasis.lean`), verified both on the compact (hence precompact, locally compact, and compactly generated) group `Circle` and on `Unit → ℂˣ`.
  - Amended statements: The forward implication `isKaltonDirectSum_of_topologicallyIndependent_of_absolutelyCauchySummable` (`Papers/arxiv_2503_17062/KaltonDirectSum.lean`) requires no extra hypothesis (since `TopologicallyIndependent` entails `1 ∉ A`), while the reverse direction and biconditionals (`isKaltonDirectSum_iff_topologicallyIndependent_and_absolutelyCauchySummable`, `isKaltonDirectSum_iff_topologicallyIndependent_pi_complexUnits`, `isKaltonDirectSum_iff_topologicallyIndependent_of_isPrecompact`, `isKaltonDirectSum_iff_topologicallyIndependent_of_compactSpace`, and `isKaltonDirectSum_iff_topologicallyIndependent_of_locallyCompact_compactlyGenerated`) include `(h1 : (1 : G) ∉ A)` (resp. `(h0 : (0 : E) ∉ A)`).

## Source & Attribution

- **Title**: *Topologically independent sets in topological groups and vector spaces*
- **Author(s)**: Jan Spěvák
- **Copyright**: Copyright © 2025 Jan Spěvák (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17062 (`arXiv:2503.17062v1`, submitted 2025-03-21); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All declarations in this formalization reside inside `namespace Papers.arxiv_2503_17062` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems.

- **Conditional set-theoretic statement**: In accordance with Remark 4.6(ii) of `arXiv:2503.17062v1`, `exists_nonSeparable_banach_forall_minimalSet_countable_of_ch` takes the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`) as an explicit hypothesis binder and constructs a non-separable Banach space $C(K, \mathbb{R})$ over a Kunen compactum $K$ in which every minimal (and hence every topologically linearly independent) subset is countable. All other results in the paper are proved unconditionally under standard Lean axioms.
- **Canonical shared carriers**: Tychonoff direct sums $\bigoplus_{i \in I} G_i$ and $\mathbb{R}^{(I)}$ together with the Kalton homomorphism $\mathcal{K}_A$ are built on `TychonoffMulDirectSum` and `TychonoffDirectSum` in `PaperLib.Topology.Algebra.Group.TychonoffDirectSum`; locally compact compactly generated abelian groups, Raïkov completions, Pontryagin duality, biorthogonal systems, Markushevich bases, Kunen compacta, weak topologies `WeakSpace ℝ X` / `WeakDual ℝ E`, $\ell^p$ spaces `lp`, Schauder bases, and Lipschitz-free spaces `LipschitzFree` use their shared `Mathlib`, `TauCeti`, and `PaperLib` carriers.
- **Statement notes**: Three minor boundary/torsion discrepancies in `arXiv:2503.17062v1` (torsion integer powers in Lemma 2.4, and explicit neutral-element exclusion $0 \notin A$ / $1 \notin A$ in Definition 1.2, Proposition 4.4, and Theorems 1.3, 2.1, 2.7, Corollary 2.8) are documented with machine-checked counterexamples in `## Formalization Notes`.

## Module Map

| Module | Contents (`arXiv:2503.17062v1`) |
|:--- |:--- |
| `Papers/arxiv_2503_17062.lean` | Top-level umbrella exporting all formalization modules. |
| `Papers/arxiv_2503_17062/Defs.lean` | Definitions 1.1 (`TopologicallyIndependent`, `TopologicallyAddIndependent`), 1.2 (`TopologicallyLinearlyIndependent`), 3.1 (`MinimalSet`), equation (1) (`AbsolutelyCauchySummable`, `AbsolutelyCauchyAddSummable`), Kalton direct sums (`IsKaltonDirectSum`, `IsAddKaltonDirectSum`, `kaltonContinuousMulEquiv`, `kaltonContinuousAddEquiv`), and topological embedding bridges. |
| `Papers/arxiv_2503_17062/KaltonDirectSum.lean` | Embedding invariance of Kalton direct sums and Theorem 2.1 (equivalence of Kalton direct sums with simultaneous topological independence and absolute Cauchy summability). |
| `Papers/arxiv_2503_17062/InvariantSpan.lean` | Simultaneous Dirichlet approximation, Lemma 3.3, and the Pernecká–Spěvák invariant linear span isomorphism `TychonoffDirectSum A (fun _ ↦ ℝ) ≃L[ℝ] Submodule.span ℝ A`. |
| `Papers/arxiv_2503_17062/ComplexPower.lean` | Local neighborhood basis (`uArg`, `uAbs`, `uNbhd`) in $(\mathbb{C}^\times)^I$, Lemmas 2.2–2.6 (including the Lemma 2.4 torsion counterexample and repair), Theorem 2.7, Theorem 1.3, Corollary 2.8, Theorem 2.9, and Example 2.10 on Schauder bases. |
| `Papers/arxiv_2503_17062/WeakTopology.lean` | Coordinate projections (`coordProj`, `coordProjVal`), Proposition 3.4, Proposition 3.5, Corollary 3.6 and the four-arrow implication diagram, Example 3.7, Theorem 3.8, and Examples 3.9–3.10. |
| `Papers/arxiv_2503_17062/NormedMinimal.lean` | Definition 4.2 (`UniformlyMinimal`), Hahn–Banach biorthogonal bridges (Remark 4.1), Proposition 4.4, Theorem 4.5, and Remark 4.6(i)–(iii). |
| `Papers/arxiv_2503_17062/FreeBasis.lean` | Proposition 4.7 and Remark 4.6(iv), Example 4.8 on continuous linear injections, free bases (`IsFreeBasis`), Theorem 4.9 (canonical isomorphism $X \simeq_L \ell^1(N)$ and unconditional Schauder basis), and neutral-element boundary counterexamples. |
