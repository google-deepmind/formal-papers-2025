# SC\*-Normal spaces and some functions (`arXiv:2505.06562v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the topological space paper *"SC\*-Normal spaces and some functions"* by Neeraj Kumar Tomar, Fahed Zulfeqarr, and M. C. Sharma (`arXiv:2505.06562v1`), formalized in `Papers.arxiv_2505_06562` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement and proof discrepancies identified while formalizing `main.tex` (*"SC\*-Normal spaces and some functions"*, Neeraj Kumar Tomar, Fahed Zulfeqarr, M. C. Sharma, `arXiv:2505.06562v1`), together with the corresponding compiling Lean counterexamples and amended statements in `Papers.arxiv_2505_06562`.

### 1. Example 1.5(2) (`main.tex` lines 143–150): Omission of $X$ from the $g$-closed sets

- **Source statement**: For $X = \{q, r, s, t\}$ and $\tau = \{\emptyset, \{r, t\}, \{q, r, t\}, \{r, s, t\}, X\}$, Example 1.5(2) lists the $g$-closed subsets of $(X, \tau)$ as $\emptyset, \{q\}, \{s\}, \{q, s\}, \{q, r, s\}, \{q, s, t\}$.
- **Formalization note**: The whole space $X$ is closed and therefore $g$-closed, so it is omitted from the six-element list in Example 1.5(2).
- **Compiling Lean witness and repaired enumeration** (`Papers/arxiv_2505_06562/Preliminaries.lean`):
  - `isGClosed_univ_ex15` proves `IsGClosed Set.univ` in `WithTopology (Fin 4) ex15Topology`.
  - `isGClosed_ex15Topology_iff` establishes the complete seven-element classification.

### 2. Definition 2.1 and Remark 2.2 (`main.tex` lines 174, 176–187): Disjointness and reversibility of normality implications

- **Source statement**: Definition 2.1 calls $X$ normal (respectively, $g$-normal, $SC^*$-normal) if for any disjoint closed sets $A$ and $B$, there exist open (respectively, $g$-open, $SC^*$-open) sets $U$ and $V$ with $A \subset U$ and $B \subset V$, without writing $U \cap V = \emptyset$. Remark 2.2 states that in the chain $\text{normal} \Rightarrow g\text{-normal} \Rightarrow SC^*\text{-normal}$, "these implications are not reversible in general. This fact will be supported by appropriate counterexamples presented in the following section."
- **Formalization note**:
  1. In Definition 2.1, omitting disjointness of $U$ and $V$ makes the condition hold for every topological space via $U = V = X$, whereas the proof of Theorem 2.4 relies on $U \cap V = \emptyset$. The formalization restores `Disjoint U V` in `IsGNormalSpace` and `IsSCStarNormalSpace`.
  2. In Remark 2.2, the implication $\text{normal} \implies g\text{-normal}$ is in fact reversible in every topological space: because every closed subset of a $g$-open set lies in its interior (`isGOpen_iff_subset_interior`), disjoint $g$-open separating neighborhoods $U, V$ of disjoint closed sets $A, B$ yield disjoint open separating neighborhoods $\mathrm{int}(U)$ and $\mathrm{int}(V)$. Only $g\text{-normal} \implies SC^*\text{-normal}$ fails to reverse in general, and Section 3 contains no normality counterexamples.
- **Compiling Lean counterexamples and amended statements** (`Papers/arxiv_2505_06562/SCStarNormal.lean`):
  - `exNonNormal3_not_normal_yet_univ_separated` proves that the non-normal three-point space `WithTopology (Fin 3) exNonNormal3Topology` satisfies separation via $U = V = X$ when disjointness is omitted.
  - `isGNormalSpace_iff_normalSpace` and `not_exists_isGNormalSpace_not_normalSpace` prove that $g$-normality and normality coincide in every topological space.
  - `exists_isSCStarNormalSpace_not_isGNormalSpace` witnesses that $SC^*$-normality strictly weakens $g$-normality (via `WithTopology (Fin 3) exNonNormal3Topology`).

### 3. Theorem 3.5 (`main.tex` lines 290–346): Missing image map $f$ on left-hand side

- **Source statement**: Theorem 3.5 asserts that $f : X \to Y$ is almost $SC^*$-irresolute if and only if
  $$SC^*\text{-}\mathrm{cl}(U) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$$
  for every $U \in SC^*O(X)$ (the same omission occurs at line 317 in the proof, whereas line 331 uses $f(SC^*\text{-}\mathrm{cl}(M)) \subseteq SC^*\text{-}\mathrm{cl}(f(M))$).
- **Formalization note**: $SC^*\text{-}\mathrm{cl}(U) \subseteq X$ while $SC^*\text{-}\mathrm{cl}(f(U)) \subseteq Y$, so the literal inclusion is ill-typed for distinct spaces and false even when $X = Y = \mathbb{R}$.
- **Compiling Lean counterexample and amended theorem** (`Papers/arxiv_2505_06562/AssociatedFunctions.lean`):
  - `not_scStarClosure_subset_scStarClosure_image_const_real` and `exists_isAlmostSCStarIrresolute_not_scStarClosure_subset_real` refute the literal inclusion for the constant function $f(x) = 0$ on $\mathbb{R}$ and $U = \{1\}$.
  - `isAlmostSCStarIrresolute_iff_image_scStarClosure` proves the intended characterization $f(SC^*\text{-}\mathrm{cl}(U)) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$.

### 4. Remark 4.9 (`main.tex` lines 490–491): Equivalence of $SC^*$-irresoluteness and $SC^*$-$gSC^*$-continuity

- **Source statement**: Remark 4.9 states that every $SC^*$-irresolute function is $SC^*$-$gSC^*$-continuous, "but the converse does not necessarily hold."
- **Formalization note**: Because every subset of every topological space is $SC^*$-closed and $SC^*$-open (`isSCStarClosed_all`, `isSCStarOpen_all`), every function is both $SC^*$-irresolute (`isSCStarIrresolute_all`) and $SC^*$-$gSC^*$-continuous (`isSCStarGSCStarContinuous_all`). Thus the converse always holds.
- **Compiling Lean refutation and equivalence** (`Papers/arxiv_2505_06562/GeneralizedClosedFunctions.lean`):
  - `isSCStarGSCStarContinuous_iff_isSCStarIrresolute` proves `IsSCStarGSCStarContinuous f ↔ IsSCStarIrresolute f`.
  - `not_exists_isSCStarGSCStarContinuous_not_isSCStarIrresolute` proves no $SC^*$-$gSC^*$-continuous map fails to be $SC^*$-irresolute.

### 5. Theorems 4.11 and 4.15 (`main.tex` lines 496–511, 556–569): Unassumed closed-map step in the proofs

- **Source statements**: Theorem 4.11 states that if $f : X \to Y$ is $SC^*$-$gSC^*$-continuous, then the preimage of every $gSC^*$-closed set in $Y$ is $gSC^*$-closed in $X$; its proof (`main.tex` line 501) lets $U \subseteq X$ be open with $f^{-1}(K) \subseteq U$ and asserts that $V = Y \setminus f(X \setminus U)$ is open in $Y$. Similarly, Theorem 4.15 states only that $g : Y \to Z$ is injective and $SC^*$-$gSC^*$-continuous, whereas its proof (`main.tex` line 568) explicitly relies on $g$ being both closed and $SC^*$-$gSC^*$-continuous.
- **Formalization note**: The openness of $Y \setminus f(X \setminus U)$ for arbitrary open $U \subseteq X$ requires $f$ to be a closed map (compare Corollary 4.12 at `main.tex` line 514, which explicitly assumes $f$ is closed). Without `IsClosedMap`, the proof step fails even for an injective $SC^*$-$gSC^*$-continuous bijection.
- **Compiling Lean counterexample and amended theorems** (`Papers/arxiv_2505_06562/GeneralizedClosedFunctions.lean`):
  - The bijection `exDiscToIndisc : WithTopology Bool ⊥ → WithTopology Bool ⊤` is injective (`exDiscToIndisc_injective`) and $SC^*$-$gSC^*$-continuous (`exDiscToIndisc_isSCStarGSCStarContinuous`), yet admits an open subset $U \subseteq \text{WithTopology Bool }\bot$ such that `(exDiscToIndisc '' Uᶜ)ᶜ` is not open in `WithTopology Bool ⊤` (`exDiscToIndisc_not_isOpen_compl_image`).
  - `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous` and `IsSCStarGSCStarClosedMap.left_of_comp_of_isClosedMap_injective` formalize the repaired structural proofs with `IsClosedMap`, while `isGSCStarClosed_preimage` / `IsGSCStarClosed.preimage_of_isSCStarGSCStarContinuous` and `isSCStarGSCStarClosedMap_all` / `IsSCStarGSCStarClosedMap.left_of_comp_of_injective_isSCStarGSCStarContinuous` prove the literal statements unconditionally.

## Source & Attribution

- **Title**: *SC\*-Normal spaces and some functions*
- **Author(s)**: Neeraj Kumar Tomar, Fahed Zulfeqarr, M. C. Sharma
- **Copyright**: Copyright © 2025 Neeraj Kumar Tomar, Fahed Zulfeqarr, M. C. Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.06562 (`arXiv:2505.06562v1`); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Findings

This formalization covers all definitions, theorems, lemmas, corollaries, remarks, and explicit finite examples across Sections 1–5 of `main.tex` (`arXiv:2505.06562v1`). Every result is proved under standard Lean axioms, reusing `TopologicalSpace.IsRegularOpen` and `TopologicalSpace.IsRegularClosed` from `PaperLib.Topology.GeneralizedOpen.DeltaOpen`.

### Structural Collapse of $SC^*$-Closedness and $SC^*$-Normality

In every topological space $X$, Definition 1.1 defines a subset $U \subseteq X$ to be $c^*$-open when $\mathrm{int}(\overline{U}) \subseteq U \subseteq \overline{\mathrm{int}(U)}$. In particular, $\mathrm{int}(\overline{U}) \subseteq U$ already means $U$ is semi-closed (`isCStarOpen_iff_isSemiClosed_and_isSemiOpen`). Because $\mathrm{scl}(A)$ is the smallest semi-closed set containing $A$, every $c^*$-open superset $U \supseteq A$ satisfies $\mathrm{scl}(A) \subseteq U$ (`semiClosure_minimal`). Consequently:

- Every subset $A \subseteq X$ is $SC^*$-closed (`isSCStarClosed_all`), $SC^*$-open (`isSCStarOpen_all`), $gSC^*$-closed (`isGSCStarClosed_all`), $gSC^*$-open (`isGSCStarOpen_all`), $SC^*g$-closed (`isSCStarGClosed_all`), and $SC^*g$-open (`isSCStarGOpen_all`).
- `scStarClosure` and `scStarInterior` equal the identity (`scStarClosure_eq_self`, `scStarInterior_eq_self`).
- In Remark 1.4 (`main.tex` lines 135–140), the two-dimensional `flushleft` diagram asserts that `closed ⇒ SC*-closed ⇔ SC*g-closed ⇔ gSC*-closed` and (via $\Downarrow$ under `closed`) `closed ⇒ g-closed`, all of which hold unconditionally (`IsClosed.isSCStarClosed`, `isSCStarClosed_iff_isSCStarGClosed`, `isSCStarGClosed_iff_isGSCStarClosed`, `IsClosed.isGClosed`), while `(0, 1) ⊆ ℝ` (`exists_isSCStarClosed_not_isGClosed_real`) and `{r}` in `ex15Topology` (`not_isGClosed_singleton_one_ex15`) confirm that `SC*-closed ⇏ g-closed` in general.
- Every topological space is $SC^*$-normal (`isSCStarNormalSpace_all`), whereas $g$-normality coincides with classical normality (`isGNormalSpace_iff_normalSpace`).
- Every function between topological spaces is strongly $SC^*$-open, strongly $SC^*$-closed, almost $SC^*$-irresolute, $SC^*$-closed, $SC^*g$-closed, $gSC^*$-closed, $SC^*$-$SC^*g$-closed, $SC^*$-$gSC^*$-closed, almost-$gSC^*$-closed, $SC^*$-$gSC^*$-continuous, and $SC^*$-irresolute. By contrast, `IsQuasiSCStarClosedMap` maps every subset of $X$ to a closed subset of $Y$, so a surjection is quasi-$SC^*$-closed if and only if $Y$ is discrete (`discreteTopology_of_isQuasiSCStarClosedMap_surjective`, `isQuasiSCStarClosedMap_of_discreteTopology`), and `id : ℝ → ℝ` is not quasi-$SC^*$-closed (`not_isQuasiSCStarClosedMap_id_real`).

Rather than bypassing proofs via these collapse theorems, all characterizations and preservation theorems in Sections 2–5 are proved **structurally** from the definitions and intermediate lemmas, faithfully mirroring the intended mathematical arguments alongside concrete Euclidean and finite witnesses.

### Generalizations and Statement Repairs

- **Theorem 3.6**: `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_almostSCStarIrresolute_surjective` matches the exact source hypotheses, while `isSCStarNormalSpace_of_stronglySCStarOpen_continuous_surjective` strictly generalizes the source statement by omitting the redundant `IsAlmostSCStarIrresolute f` hypothesis. The source proof at `main.tex` lines 369–374 also jumps from $f(SC^*\text{-}\mathrm{cl}(U)) \subseteq SC^*\text{-}\mathrm{cl}(f(U))$ and $f(SC^*\text{-}\mathrm{cl}(U)) \subseteq B$ to $SC^*\text{-}\mathrm{cl}(f(U)) \subseteq B$ (reversing the first inclusion) and cites Theorem 2.4 as Theorem 3.3; the intermediate inclusion $SC^*\text{-}\mathrm{cl}(f(U)) \subseteq B$ holds because $SC^*\text{-}\mathrm{cl}(f(U)) = f(U)$ (`scStarClosure_eq_self`).
- **Discrepancies with counterexamples (`## Formalization Notes`)**: Statement or proof discrepancies accompanied by compiling Lean counterexamples (for Example 1.5(2), Definition 2.1, Remark 2.2, Theorem 3.5, Remark 4.9, Theorem 4.11, and Theorem 4.15) are detailed in `## Formalization Notes`, together with the amended Lean theorems (`isAlmostSCStarIrresolute_iff_image_scStarClosure`, `IsGSCStarClosed.preimage_of_isClosedMap_of_isSCStarGSCStarContinuous`, and `IsSCStarGSCStarClosedMap.left_of_comp_of_isClosedMap_injective`).

## Section-to-Module Mapping

| Source section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 1 (Defs 1.1–1.3, Rem 1.4, Exs 1.5–1.6) | [`Preliminaries.lean`](Papers/arxiv_2505_06562/Preliminaries.lean) | Semi-open/$c^*$-open/$SC^*$-closed/$g$-closed/$gSC^*$-closed/$SC^*g$-closed sets, collapse theorems, Euclidean & `Fin 4` examples (`ex15Topology`, `ex16Topology`) |
| Section 2 (Def 2.1, Rem 2.2, Ex 2.3, Thm 2.4) | [`SCStarNormal.lean`](Papers/arxiv_2505_06562/SCStarNormal.lean) | `IsGNormalSpace`, `IsSCStarNormalSpace`, `isGNormalSpace_iff_normalSpace`, 3-point non-normal space `exNonNormal3Topology`, 4-point space `ex23Topology`, 3-way TFAE (`isSCStarNormalSpace_tfae`) |
| Section 3 (Defs 3.1–3.2, Thm 3.3, Lem 3.4, Thms 3.5–3.7) | [`AssociatedFunctions.lean`](Papers/arxiv_2505_06562/AssociatedFunctions.lean) | `IsRMap`, `IsCompletelyContinuous`, `IsRCContinuous`, strongly $SC^*$-open/closed and almost $SC^*$-irresolute maps, amended Theorem 3.5, preservation Theorems 3.6–3.7 |
| Section 4 (Defs 4.1–4.4, Thms 4.5–4.15, Lem 4.7, Rem 4.9, Cor 4.12) | [`GeneralizedClosedFunctions.lean`](Papers/arxiv_2505_06562/GeneralizedClosedFunctions.lean) | Generalized closed & $SC^*$-$gSC^*$-continuous/irresolute maps, composition & cancellation theorems, repaired closed-map preimage & cancellation theorems, `exDiscToIndisc` |
| Section 5 (Thms 5.1, 5.2, 5.4, 5.8; Lems 5.3, 5.6, 5.7; Cors 5.5, 5.9) | [`Preservation.lean`](Papers/arxiv_2505_06562/Preservation.lean) | 7-way TFAE (`isSCStarNormalSpace_seven_tfae`), quasi-$SC^*$-closed preservation of normality, closed-injective pullback theorems, almost-$gSC^*$-closed characterizations & preservation from normal spaces |
