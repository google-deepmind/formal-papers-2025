# Formalization of *The completeness and congruences of quasi-Boolean algebras* (`arXiv:2510.23094v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the preprint *The completeness and
congruences of quasi-Boolean algebras* by Xiaohao Liu, Heyan Wang, and Wenjuan Chen
(`arXiv:2510.23094v1`). Every definition, lemma, proposition, theorem, corollary, remark, and
concrete finite algebra example in the compiled source is formalized unconditionally in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom
extensions and all paper-specific declarations placed inside `namespace Papers.arxiv_2510_23094`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Xiaohao Liu, Heyan Wang,
and Wenjuan Chen, *The completeness and congruences of quasi-Boolean algebras* (`arXiv:2510.23094`,
version `arXiv:2510.23094v1`, compiled file
`The_completeness_and_congruences_of_quasi-Boolean_algebras.tex`). For each item below, the
formalization provides both a compiling counterexample on genuine quasi-Boolean algebras satisfying
all standing assumptions of the paper and the sharp repaired characterization.

Several secondary statements and examples in Sections 3 and 5 of `arXiv:2510.23094v1` (Proposition
3.2, Corollary 3.4, Corollary 5.1, Remark 5.2, and Example 5.4) require minor cardinality or
hypothesis refinements; all core structural theorems (Theorem 2.1, Proposition 3.1, Proposition 3.3,
Theorem 4.1, Theorem 4.2, Theorem 5.1, and Propositions 5.3–5.6) hold unconditionally as stated.
Both compiling counterexamples on the paper's concrete algebras and the corresponding sharp repaired
characterizations are documented below.

---

### 1. Proposition 3.2 (Section 3, lines 425–435) — Finiteness when $\mathbf{F}_{2k+1}$ has finite size $2k + 1$

- **Source statement (`arXiv:2510.23094v1`, lines 425–428)**:
  > Let $\mathbf{Q}$ be a non-flat QB-algebra. Then $\mathbf{Q}$ is irreducible if and only if
  > $\mathbf{Q}$ is embedded into the direct product of $\mathbf{2}$ and $\mathbf{F}_{2k+1}$ where
  > $\mathbf{F}_{2k+1}$ is some flat QB-algebra and $k \in \mathbb{N}$.
- **Note**: In the proof (line 433), the flat factor is taken to be the quotient
  $\mathbf{Q}/\tau = \{0/\tau, x_1/\tau, x_1^\ast/\tau, \dots\}$, which is infinite when
  $\mathbf{Q}$ is infinite. If $\mathbf{F}_{2k+1}$ is read as the finite $(2k + 1)$-element flat
  QB-algebra (`FlatOdd k`), an infinite irreducible QB-algebra such as
  $\mathbf{2} \times \mathbf{F}_{\mathbb{N}}$ (`QB2 × FlatNat`) cannot embed into
  $\mathbf{2} \times \mathbf{F}_{2k+1}$ for any $k \in \mathbb{N}$ by cardinality.
- **Lean counterexample & amended statements (`Papers/arxiv_2510_23094/FiniteQB.lean`)**:
  - Counterexample: `Papers.arxiv_2510_23094.prop3_2_infinite_counterexample`
  - Unconditional characterization over arbitrary flat factors:
    `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flat_embedding` and
    `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flat_iso`
  - Finite characterization with $\mathbf{F}_{2k+1}$ (`FlatOdd k`):
    `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flatOdd_embedding`

---

### 2. Corollary 3.4 (Section 3, lines 437–440) — Direct-product isomorphism vs. subdirect embedding for finite irreducible QB-algebras

- **Source statement (`arXiv:2510.23094v1`, lines 437–440)**:
  > Let $\mathbf{Q}$ be a finite non-flat QB-algebra. Then $\mathbf{Q}$ is irreducible if and only
  > if $\mathbf{Q}$ is the direct product of $\mathbf{2}$ and $\mathbf{F}_{2k+1}$ where
  > $\mathbf{F}_{2k+1}$ is a finite flat QB-algebra defined as Example 2.4 and $k \in \mathbb{N}$.
  > Moreover, $|Q| = 4k + 2$.
- **Note**: The four-element QB-algebra $\mathbf{4} = \{0, a, b, 1\}$ defined in Example 2.1
  is finite, non-flat, and explicitly shown to be irreducible in Example 3.1 (line 414,
  $\mathscr{R}(4) = \{0, 1\}$). However, $|\mathbf{4}| = 4 \neq 4k + 2$ for every $k \in \mathbb{N}$,
  and $\mathbf{4}$ is a proper 4-element subalgebra of $\mathbf{2} \times \mathbf{F}_3$ (Example
  2.6) rather than isomorphic to $\mathbf{2} \times \mathbf{F}_{2k+1}$. Every finite irreducible
  QB-algebra $\mathbf{Q}$ has $|\mathbf{Q}| = 2|\mathrm{cl}(0)|$ (an arbitrary positive even
  integer) and is isomorphic to $\mathbf{2} \times \mathbf{F}$ for a finite flat QB-algebra
  $\mathbf{F}$ of cardinality $|\mathrm{cl}(0)|$ (for $\mathbf{4}$, the two-element flat QB-algebra
  in which $x^\ast = x$ for both elements); isomorphism to $\mathbf{2} \times \mathbf{F}_{2k+1}$
  holds precisely when $|\mathrm{cl}(0)| = 2k + 1$ is odd, i.e., $|Q| = 4k + 2$.
- **Lean counterexample & amended statements (`Papers/arxiv_2510_23094/FiniteQB.lean`)**:
  - Counterexample on $\mathbf{4}$: `Papers.arxiv_2510_23094.qb4_counterexample_cor3_4`
  - Embedding characterization ($|Q| = 2k + 2$):
    `Papers.arxiv_2510_23094.exists_quotTau_iso_flatOdd_of_isIrreducibleQB` and
    `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flatOdd_embedding`
  - General flat-factor isomorphism ($\mathbf{Q} \cong \mathbf{2} \times \mathbf{F}$):
    `Papers.arxiv_2510_23094.isIrreducibleQB_iff_exists_flat_iso`
  - Odd-cloud isomorphism criterion ($\mathbf{Q} \cong \mathbf{2} \times \mathbf{F}_{2k+1} \iff$
    irreducible and $|Q| = 4k + 2$): `Papers.arxiv_2510_23094.exists_qbIso_qb2_prod_flatOdd_iff`

---

### 3. Corollary 5.1 (Section 5, lines 667–673) — Atomicity and congruence generation for $\theta_{x, y}$

- **Source statement (`arXiv:2510.23094v1`, lines 667–673)**:
  > Let $\mathbf{Q}$ be a non-flat QB-algebra. Then
  > (1) if $\theta$ is a congruence on $\mathscr{R}(\mathbf{Q})$. Then $\theta_{x, y}$ defined in
  > Proposition 5.1 is an atom in $\mathrm{Con}(\mathbf{Q})$, where $\mathrm{Con}(\mathbf{Q})$ is
  > the lattice of all congruences on $\mathbf{Q}$.
  > (2) for any $\rho \in \mathrm{Con}(\mathbf{Q})$, there exists a congruence
  > $\theta = \rho \cap \mathscr{R}(Q)^2$ on $\mathscr{R}(\mathbf{Q})$ such that $\rho$ is generated
  > by $\{\theta_{x, y} \mid x, y \in X\}$ for a suitable subset $X \subseteq \mathscr{IR}(Q)$.
- **Note**:
  1. In Proposition 5.1, $x = y \in \mathscr{IR}(Q)$ is permitted (e.g., on
     $\mathbf{4}$ with $\theta = \Delta_{\mathscr{R}(\mathbf{4})}$ and $x = y = a$, giving
     $\theta_{a, a} = \Delta_{\mathbf{4}} = \bot$, which is not an atom); moreover, even when
     $x \neq y$, if $\theta \neq \Delta_{\mathscr{R}(\mathbf{Q})}$ (for example on $\mathbf{6}$ of
     Example 5.1 with $\theta = \nabla_{\mathscr{R}(\mathbf{6})}$ and $x = a \neq e = y$), the
     congruence $(\Delta_{\mathscr{R}(\mathbf{6})})_{a, e}$ lies strictly between $\Delta_{\mathbf{6}}$
     and $\theta_{a, e}$. Rather than being an atom above $\bot$ for arbitrary $\theta$, $\theta_{x, y}$
     with $x \neq y$ covers $\theta \cup \Delta_Q$, and is an atom of $\mathrm{Con}(\mathbf{Q})$ if
     and only if $(\theta = \bot \land x \neq y) \lor (\mathrm{IsAtom}(\theta) \land x = y)$.
  2. Every congruence $\theta_{x, y}$ of Proposition 5.1 is contained in the proper congruence
     $\mathscr{R}(Q)^2 \cup (\chi \cap \mathscr{IR}(Q)^2) \subseteq \mathscr{R}(Q)^2 \cup \mathscr{IR}(Q)^2$
     and therefore cannot relate any regular element to any irregular element (nor irregular elements
     in distinct clouds). Consequently, on $\mathbf{4}$, congruences such as $\chi^{\mathbf{4}}$ and
     $\nabla^{\mathbf{4}}$ cannot be generated by any family of congruences of the form
     $\theta_{x, y}$ (which is why Propositions 5.5–5.6 introduce the cross-component
     $\theta_{\mathscr{R}(Q) \times \mathscr{IR}(Q)}$).
- **Lean counterexamples & amended statements (`Papers/arxiv_2510_23094/CongruenceDecomposition.lean`)**:
  - Counterexamples for (1): `Papers.arxiv_2510_23094.qb4_counterexample_cor5_1_part1_diag` and
    `Papers.arxiv_2510_23094.qb6_counterexample_cor5_1_part1`
  - Amended statements for (1): `Papers.arxiv_2510_23094.covBy_nonFlatPairCon_of_ne`,
    `Papers.arxiv_2510_23094.isAtom_nonFlatPairCon_iff_of_ne`, and
    `Papers.arxiv_2510_23094.isAtom_nonFlatPairCon_iff`
  - Counterexample for (2): `Papers.arxiv_2510_23094.qb4_counterexample_cor5_1_part2`
  - Repaired characterization for (2):
    `Papers.arxiv_2510_23094.eq_regularDiagExtCon_sup_iSup_nonFlatPairCon_iff` and
    `Papers.arxiv_2510_23094.eq_iSup_nonFlatPairCon_iff_of_exists_isIrregular`

---

### 4. Remark 5.2 (Section 5, lines 724–726) — Principal congruence vs. four-element block $\theta_{x, y}$ in flat QB-algebras

- **Source statement (`arXiv:2510.23094v1`, lines 724–726)**:
  > Let $\mathbf{Q}$ be a flat QB-algebra. Then the congruence $\theta_{x, y}$ defined in
  > Proposition 5.2 is the least congruence on $\mathbf{Q}$ which contains
  > $\Delta$ and $\langle x, y \rangle$.
- **Note**: When $x \neq x^\ast$, $y \neq y^\ast$, and $y \neq x^\ast$, Proposition 5.2 puts
  all pairs in $\{x, x^\ast, y, y^\ast\}^2$ (including $\langle x, x^\ast \rangle$) into
  $\theta_{x, y}$, whereas $\Delta \cup \{\langle x, y \rangle, \langle y, x \rangle,
  \langle x^\ast, y^\ast \rangle, \langle y^\ast, x^\ast \rangle\}$ is already a congruence on the
  flat QB-algebra $\mathbf{Q}$. On $\mathbf{F}_5 = \{0, g, h, i, j\}$ (Example 2.5) with $x = g$
  and $y = h$, the congruence generated by $\langle g, h \rangle$ has classes $\{0\}, \{g, h\}, \{i, j\}$
  and is strictly smaller than $\theta_{g, h}$ (which collapses $\{g, h, i, j\}$). In general,
  $\theta_{x, y}$ equals the principal congruence generated by $\langle x, y \rangle$ if and only if
  $x = x^\ast$, $y = y^\ast$, or $y = x^\ast$.
- **Lean counterexample & amended statement (`Papers/arxiv_2510_23094/CongruenceDecomposition.lean`)**:
  - Counterexample on $\mathbf{F}_5$: `Papers.arxiv_2510_23094.f5_counterexample_remark5_2`
  - Sharp characterization: `Papers.arxiv_2510_23094.flatPairCon_eq_qbConGen_iff`

---

### 5. Example 5.4 (Section 5, lines 911–914) — Extraneous regular pairs in the listed congruence on $\mathbf{6}$

- **Source statement (`arXiv:2510.23094v1`, lines 911–914)**:
  Lists a 20-pair binary relation $\theta$ on $\mathbf{6}$ containing both
  $\langle 0, 1 \rangle, \langle 1, 0 \rangle$ and $\langle a, 0 \rangle, \langle 1, b \rangle$
  while omitting $\langle a, 1 \rangle$ and $\langle a, b \rangle$, and places the irregular pairs
  $\langle a, e \rangle, \langle e, a \rangle, \langle f, b \rangle, \langle b, f \rangle$ inside
  $\theta_{\mathscr{R}(6) \times \mathscr{IR}(6)}$.
- **Note**: Because $\langle a, 0 \rangle \in \theta$ and $\langle 0, 1 \rangle \in \theta$
  while $\langle a, 1 \rangle \notin \theta$, the listed 20-pair set is not transitive. Consistent
  with Remark 5.5 (lines 916–918), which states $X_6 = \{\{0\}, \{1\}\}$ and
  $\mathscr{IR}(6)/\theta_{\mathscr{IR}(6)} = \{\{a, e\}, \{f, b\}\}$, omitting the extraneous pairs
  $\langle 0, 1 \rangle, \langle 1, 0 \rangle$ yields the 18-pair cloud congruence $\chi^{\mathbf{6}}$,
  where $\theta_{\mathscr{R}(6)} = \{\langle 0, 0 \rangle, \langle 1, 1 \rangle\}$,
  $\theta_{\mathscr{IR}(6)}$ has classes $\{a, e\}$ and $\{f, b\}$, and $f$ is bijective.
- **Lean disproof & repaired example (`Papers/arxiv_2510_23094/CongruenceDecomposition.lean`)**:
  - Non-transitivity of the literal 20-pair set:
    `Papers.arxiv_2510_23094.example5_4_literalRel_not_equivalence`
  - Repaired 18-pair congruence $\chi^{\mathbf{6}}$ and bijective map $f$:
    `Papers.arxiv_2510_23094.chiCon_QB6_iff_repaired_pairs`,
    `Papers.arxiv_2510_23094.decompDataOfCon_chiCon_QB6_parts`, and
    `Papers.arxiv_2510_23094.remark5_5_bijective_f`

## Source & Attribution

- **Title**: *The completeness and congruences of quasi-Boolean algebras*
- **Author(s)**: Xiaohao Liu, Heyan Wang, Wenjuan Chen
- **Copyright**: Copyright © 2025 Xiaohao Liu, Heyan Wang, Wenjuan Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23094 (`arXiv:2510.23094`, version `arXiv:2510.23094v1`); arXiv math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Architecture

Quasi-Boolean algebras (`QB`-algebras) generalize Boolean algebras by weakening lattice absorption
and idempotency to Chajda's distributive quasi-lattices (`q`-lattices) equipped with an involutive
unary operation $^\ast$ satisfying $x \vee x^\ast = 1$, $x \wedge x^\ast = 0$, and
$(x \wedge x)^\ast = x^\ast \vee x^\ast$. Every `QB`-algebra $\mathbf{Q}$ admits a Boolean
subalgebra $\mathscr{R}(\mathbf{Q})$ of regular elements, a Boolean quotient $\mathbf{Q}/\chi$, and
a flat quotient $\mathbf{Q}/\tau$ into whose direct product $\mathbf{Q}$ embeds subdirectly.

### Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Contents |
|:--- |:--- |:--- |
| Section 2: Preliminary (lines 154–320) | `Papers/arxiv_2510_23094/Preliminaries.lean` | Definitions 2.1–2.3 (`IsBooleanAlgebraAxioms`, `QuasiLattice`, `DistribQuasiLattice`, `QuasiBooleanAlgebra`, `IsFlat`), regular Boolean subalgebra $\mathscr{R}(\mathbf{Q})$ (`RegularSubalgebra`), quasi-order `qle` and Lemma 2.1, congruences $\chi$ and $\tau$ with Lemma 2.2 (`QBCon`, `chiCon`, `tauCon`, `QuotChi`, `QuotTau`, `cloud`), morphisms (`QBHom`, `QBEmbedding`, `QBIso`), Theorem 2.1 (`subdirectEmbedding`), and concrete finite models $\mathbf{2}, \mathbf{4}, \bar{\mathbf{4}}, \mathbf{A}, \mathbf{F}_3, \mathbf{F}_5, \mathbf{F}_{2k+1}, \mathbf{6}$. |
| Section 3: Finite quasi-Boolean algebras (lines 322–472) | `Papers/arxiv_2510_23094/FiniteQB.lean` | Unique regular cloud representatives (Lemma 3.1), cloud complementation bijection $\mathrm{cl}(x) \simeq \mathrm{cl}(x^\ast)$ (Lemmas 3.2–3.4), fixed-point-free complementation, cloud partition, and even cardinality of finite non-flat `QB`-algebras (Lemma 3.5, Corollary 3.1, Proposition 3.1), irreducible `QB`-algebras and direct-product characterizations (Definition 3.1, Corollaries 3.2–3.4, Proposition 3.2), and flat `QB`-algebra structure and parity (Lemma 3.6, Corollaries 3.5–3.6, Proposition 3.3). |
| Section 4: The standard completeness of QB-algebras (lines 474–546) | `Papers/arxiv_2510_23094/Completeness.lean` | First-order algebraic signature `langQB` over `FirstOrder.Language`, flat normal-form evaluation and standard completeness $\mathbb{FQB} \models p \approx q \iff \mathbf{F}_3 \models p \approx q$ (Theorem 4.1), Boolean completeness $\mathbb{B} \models p \approx q \iff \mathbf{2} \models p \approx q$ (Lemma 4.1), `QB`-algebra standard completeness with respect to $\mathbf{4}$ and $\bar{\mathbf{4}}$ (Theorem 4.2, Remark 4.2), and Birkhoff `HSP` variety generation for $\mathbb{FQB}$, $\mathbb{B}$, and $\mathbb{QB}$ (Remarks 4.1–4.2). |
| Section 5: Congruences on QB-algebras — Part 1 (lines 548–624) | `Papers/arxiv_2510_23094/CongruenceExtension.lean` | Subalgebras `QBSubalgebra`, congruence restriction, and the congruence extension property `HasCEP`; CEP for $\mathbb{B}$ (Lemma 5.1) and $\mathbb{FQB}$ (Lemma 5.2); subdirect congruence factorization across $\mathbf{Q}/\chi \times \mathbf{Q}/\tau$ and subalgebra quotient embeddings (Lemmas 5.3–5.5); CEP for the variety $\mathbb{QB}$ (Theorem 5.1); and explicit extension witness on $\mathbf{4} \le \mathbf{6}$ (Example 5.1). |
| Section 5: Congruences on QB-algebras — Part 2 (lines 625–919) | `Papers/arxiv_2510_23094/CongruenceDecomposition.lean` | Pointwise congruence extensions $\theta_{x, y}$ in the non-flat and flat cases (Lemmas 5.6–5.7, Propositions 5.1–5.2, Remarks 5.1–5.2, Corollary 5.1), flat congruence decomposition (Proposition 5.3), complete `(C1)–(C3)` synthesis and converse decomposition of congruences on non-flat `QB`-algebras (Lemma 5.8, Propositions 5.4–5.6, Remark 5.3), and concrete congruence decompositions on $\mathbf{4}$, $\mathbf{F}_3$, and $\mathbf{6}$ (Examples 5.2–5.4, Remarks 5.4–5.5). |
