# Formalization of `arXiv:2510.23647`: *Coherent Conditions: Algebraic Geometry for Arbitrary Classes of Algebras*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of K. R. van Nispen, *Coherent Conditions: Algebraic Geometry for Arbitrary Classes of Algebras* (`arXiv:2510.23647v1`, submitted 2025-10-25, updated 2025-10-29), from `UAGfromCoherentConditions.tex`.

## Formalization Notes

- **Title**: *Coherent Conditions: Algebraic Geometry for Arbitrary Classes of Algebras*
- **Author**: K. R. van Nispen
- **Source**: `arXiv:2510.23647v1` (submitted `2025-10-25`, updated `2025-10-29`, `UAGfromCoherentConditions.tex`)

All results of `arXiv:2510.23647v1` are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Four compiled statements require a minor hypothesis adjustment or
quantifier/carrier clarification; each discrepancy is verified by a self-contained counterexample on
standard topological or ring-theoretic carriers alongside the amended theorem.

---

### 1. Closed Prebasis Descending Chain Condition (Proposition 4.1, Section 4)

- **Compiled statement**: For a topological space $X$ with a prebasis $\mathcal{B}$ of closed
  subsets, the closed sets of $X$ satisfy the descending chain condition if and only if
  $\mathcal{B}$ satisfies the descending chain condition.
- **Observation**: A closed prebasis (subbasis of closed sets, whose complements generate the
  topology) need not be closed under binary intersections. On $\mathbb{N}$ equipped with the
  discrete topology, the family $\mathcal{B} = \{\mathbb{N} \setminus \{n\} \mid n \in \mathbb{N}\}$
  is a prebasis of closed sets in which no two distinct elements are comparable under inclusion, so
  $\mathcal{B}$ satisfies the descending chain condition, whereas discrete $\mathbb{N}$ is not a
  Noetherian topological space. (In the cited Remark 4.8 of Daniyarova, Myasnikov, and Remeslennikov,
  `arXiv:0808.2522`, the prebasis consists of algebraic sets $V_{\mathbf{A}}(S)$, which are closed
  under arbitrary intersections.)
- **Counterexample**:
  `Papers.arxiv_2510_23647.Prebasis.not_noetherianSpace_discrete_nat_prebasis_wellFounded`
  (`Papers/arxiv_2510_23647/ClosureSystem.lean`).
- **Formalized statement**: Assuming in addition that $\mathcal{B}$ is closed under binary
  intersections — which holds for the family of Zariski-closed sets $V_\varphi(S)$ to which the
  proposition is applied in Theorem 4.2 — the descending chain condition on $\mathcal{B}$ is
  equivalent to `NoetherianSpace X`
  (`Papers.arxiv_2510_23647.Prebasis.noetherianSpace_iff_wellFoundedLT_of_prebasis_inter` in
  `Papers/arxiv_2510_23647/ClosureSystem.lean`).

---

### 2. Uniqueness of Minimal Irreducible Decompositions (Proposition 5.6, Section 5.1)

- **Compiled statement**: Every Noetherian topological space $X$ has a unique (up to ordering)
  minimal decomposition into irreducibles $X = C_1 \cup \dots \cup C_n$, where $C_1, \dots, C_n$ are
  the irreducible components.
- **Observation**: If the subsets in a competing irredundant finite decomposition
  $X = A_1 \cup \dots \cup A_m$ are only assumed irreducible rather than closed and irreducible,
  uniqueness does not hold. On $\mathbb{N}$ with the cofinite topology (which is Noetherian and
  irreducible), both $\{\mathbb{N}\}$ and
  $\{\{n \in \mathbb{N} \mid \mathrm{Even}\, n\},\, \{n \in \mathbb{N} \mid \mathrm{Odd}\, n\}\}$
  are irredundant finite decompositions of $\mathbb{N}$ into irreducible subsets.
- **Counterexample**:
  `Papers.arxiv_2510_23647.Prebasis.cofinite_nat_exists_irredundant_nonclosed_irreducible_decomp`
  (`Papers/arxiv_2510_23647/ClosureSystem.lean`).
- **Formalized statement**: Every closed subset $s$ of a Noetherian topological space admits a unique
  irredundant finite decomposition into closed irreducible subsets
  (`Papers.arxiv_2510_23647.Prebasis.unique_irredundant_isClosed_isIrreducible_decomp`), and for
  $s = X$ that unique family is `irreducibleComponents X`
  (`Papers.arxiv_2510_23647.Prebasis.unique_irredundant_isClosed_isIrreducible_decomp_univ` in
  `Papers/arxiv_2510_23647/ClosureSystem.lean`).

---

### 3. Universal Quantification in $n$-Separation (Theorem 5.8, Section 5.2)

- **Compiled statement**: $\mathbf{A}$ is $n$-separated by $K$ if and only if it is
  $\varphi$-reduced and has an irreducible spectrum.
- **Observation**: The natural number $n$ appears free in the display statement rather than
  universally quantified ($\forall n \in \mathbb{N}$, i.e. $\mathbf{A} \in \mathbf{Sep}_\omega(K)$
  as in the preceding prose and in Theorem 5.10). For fixed $n$, $n$-separation does not imply
  irreducibility of $\mathrm{Spec}^\varphi \mathbf{A}$:
  - For $n = 1$ over `Language.ring`, $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ is
    $1$-separated by $K_1 = \{\mathbb{Z}/2\mathbb{Z}\}$ and hence $\varphi$-reduced, yet its Zariski
    spectrum is reducible.
  - For $n = 2$ over `Language.ring`, $(\mathbb{Z}/2\mathbb{Z})^3$ is $2$-separated by
    $K_2 = \{\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}\}$ and $\varphi$-reduced, yet is
    not $3$-separated and has a reducible Zariski spectrum.
- **Counterexamples**:
  `Papers.arxiv_2510_23647.erratum_theorem58_counterexample_one` and
  `Papers.arxiv_2510_23647.erratum_theorem58_counterexample_two`
  (`Papers/arxiv_2510_23647/IrreducibleSpectrum.lean`).
- **Formalized statement**: Quantifying over all $n \in \mathbb{N}$ gives the equivalence
  `(∀ n : ℕ, IsNSeparatedBy K A n) ↔ IsReduced (phi V K) hA ∧ IsIrreducible Set.univ`
  (`Papers.arxiv_2510_23647.forall_isNSeparatedBy_iff_isReduced_and_isIrreducible` in
  `Papers/arxiv_2510_23647/IrreducibleSpectrum.lean`).

---

### 4. Ambient Radical vs. Distinguished Carrier for $\varphi$-Prime Congruences (Theorem 5.11, Section 5.2)

- **Compiled statement**: Section 5.2 defines $\varphi$-prime congruences as the
  $\varphi$-distinguished congruences $\theta \in \mathrm{Spec}^\varphi \mathbf{A}$ for which
  $\mathbf{A}/\theta$ has an irreducible $\varphi$-spectrum (citing closure of
  $\mathbf{Sep}_\omega(K)$ under embeddings), and Theorem 5.11 states that if $\mathbf{A}$ is
  congruence-Noetherian, or $\varphi$ is equationally Noetherian and $\mathbf{A}$ is finitely
  generated, every $\varphi$-radical congruence is an intersection of finitely many $\varphi$-prime
  congruences.
- **Observation**: The proof of Theorem 5.11 sets $\psi_i := \psi(C_i) = \bigcap C_i$ for the
  irreducible components $C_i$ of $\mathrm{Spec}^\varphi \mathbf{A}$. Each $\psi_i$ lies in
  $\mathrm{RSpec}^\varphi \mathbf{A}$ and has $\mathbf{A}/\psi_i \in \mathbf{Sep}_\omega(K)$ (so
  $\mathbf{A}/\psi_i$ is $\varphi$-reduced with irreducible $\varphi$-spectrum), matching the
  fundamental class $\mathbf{Sep}_\omega(K)$, whereas $\psi_i$ need not lie in
  $\mathrm{Spec}^\varphi \mathbf{A}$ itself (where quotients must belong to
  $IS(K) \cap \mathbf{Sep}_\omega(K)$). Over `Language.ring`, $\mathbf{A} = \mathbb{Z}$ with
  $K = \{\mathbb{Z}/p\mathbb{Z} \mid p \text{ prime}\}$ is both congruence-Noetherian and finitely
  generated (and $K$ is equationally Noetherian), and $\bot \in \mathrm{RSpec}^\varphi \mathbb{Z}$,
  yet $\bot$ cannot be written as a finite infimum of congruences in
  $\mathrm{Spec}^\varphi \mathbb{Z}$ because every quotient by an element of
  $\mathrm{Spec}^\varphi \mathbb{Z}$ embeds into a finite ring $\mathbb{Z}/p\mathbb{Z}$ whereas
  $\mathbb{Z}$ is infinite.
- **Counterexample**:
  `Papers.arxiv_2510_23647.erratum_theorem511_counterexample_int`
  (`Papers/arxiv_2510_23647/IrreducibleSpectrum.lean`).
- **Formalized statement**: Both coherent conditions are formalized — `primeDistinguished` (with
  fundamental class $IS(K) \cap \mathbf{Sep}_\omega(K)$) and `primeRadical` (congruences
  $\theta \in \mathrm{RSpec}^\varphi \mathbf{A}$ whose quotient has irreducible $\varphi$-spectrum,
  with fundamental class $\mathbf{Sep}_\omega(K) = \mathbf{Dis}(K)$) — and every $\varphi$-radical
  congruence decomposes as a finite infimum of congruences in `(primeRadical φ).spec A hA` whenever
  $\mathbf{A}$ is congruence-Noetherian or $\varphi$ is Noetherian and $\mathbf{A}$ is finitely
  generated (`Papers.arxiv_2510_23647.exists_finset_primeRadical_sInf_eq_of_congruenceNoetherian`
  in `Papers/arxiv_2510_23647/IrreducibleSpectrum.lean` and
  `Papers.arxiv_2510_23647.exists_finset_primeRadical_sInf_eq` in
  `Papers/arxiv_2510_23647/EquationalNoetherian.lean`).

## Source & Attribution

- **Title**: *Coherent Conditions: Algebraic Geometry for Arbitrary Classes of Algebras*
- **Author(s)**: K. R. van Nispen
- **Copyright**: Copyright © 2025 K. R. van Nispen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.23647 (`arXiv:2510.23647v1`, submitted 2025-10-25, updated 2025-10-29); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All 44 numbered statements (lemmas, propositions, theorems, and corollaries), definitions, and both mathematical remarks from `UAGfromCoherentConditions.tex` are formalized inside `namespace Papers.arxiv_2510_23647` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero external axioms.

Four compiled statements in the preprint require minor hypothesis adjustments or quantifier/carrier clarifications to hold in full generality; each discrepancy is verified by a concrete counterexample alongside the amended theorem in `## Formalization Notes`:
1. Proposition 4.1 (Section 4): prebasis DCC requires binary-intersection closure of the prebasis (counterexample on discrete `ℕ`).
2. Proposition 5.6 (Section 5.1): uniqueness of minimal finite irreducible decompositions requires closedness of the pieces (counterexample on `CofiniteTopology ℕ`).
3. Theorem 5.8 (Section 5.2): $n$ must be universally quantified (`∀ n, IsNSeparatedBy K A n`; counterexamples on `ZMod 2 × ZMod 2` at $n = 1$ and `Fin 3 → ZMod 2` at $n = 2$).
4. Theorem 5.11 (Section 5.2): the prime decomposition uses `primeRadical` ($\theta \in \mathrm{RSpec}^\varphi \mathbf{A}$ with irreducible quotient spectrum) rather than `primeDistinguished` ($\theta \in \mathrm{Spec}^\varphi \mathbf{A}$; counterexample on `ℤ` over `{ZMod p | Nat.Prime p}`).

All algebraic structures, congruences, varieties, quasivarieties, free algebras, closure operators, and Noetherian topological decompositions are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib.ModelTheory.UniversalAlgebra` carriers (`ClosureOperator`, `TopologicalSpace`, `NoetherianSpace`, `FirstOrder.Language.Variety`, `FirstOrder.Language.Quasivariety.freeObj`, `FirstOrder.Language.FreeAlgebra`, `FirstOrder.Language.Congruence`, `FirstOrder.Language.QuasiIdentity`, `FirstOrder.Language.classH`/`classS`/`classP`/`classHSP`, and `TauCeti.exists_finite_isAntichain_irreducible_of_noetherianSpace`).

## Module Map

- [`Papers/arxiv_2510_23647.lean`](Papers/arxiv_2510_23647/) — Root export module importing all six formalization modules.
- [`ClosureSystem.lean`](Papers/arxiv_2510_23647/ClosureSystem.lean) — Section 1.2 (closure operators, 1-1 correspondence with intersection-closed families, morphisms, quasi-isomorphisms in Proposition 1.1, Remark 1.2, topologization, functoriality in Proposition 1.3 and Corollary 1.4), Section 4 (Proposition 4.1 counterexample and repaired equivalence), and Section 5.1 (Propositions 5.1–5.2 and 5.4–5.6: closure irreducibility, prebasis irreducibility, subclosure invariance, quasi-isomorphism preservation, and unique Noetherian closed-irreducible decomposition).
- [`CoherentCondition.lean`](Papers/arxiv_2510_23647/CoherentCondition.lean) — Section 1.1 (class operators `ISP`, `Q`, `K_ω`, `Res`, `Sep_ω`, `Dis`, and separation predicates), Section 2.1 (`CoherentCondition`, natural projection embeddings in Proposition 2.1, `Φ_V(K)` in Proposition 2.2, fundamental classes `F(φ)` in Proposition 2.3 and Lemma 2.4, and the coherency theorem in Theorem 2.5), and Section 2.2 (`φ`-radical congruences, `rad^φ`, `nil^φ`, `red^φ` in Proposition 2.6, quotient commutation in Lemma 2.7 and Corollary 2.8, `√φ` in Theorem 2.9, `F(√(Φ_V(K))) = ISP(K)` in Theorem 2.10, and radical coherent condition TFAE in Corollary 2.11).
- [`ZariskiTopology.lean`](Papers/arxiv_2510_23647/ZariskiTopology.lean) — Section 2.3 (Zariski zero sets `V_φ(T)`, Zariski closure and topology in Proposition 2.12, principal closed prebasis in Corollary 2.13, Generalised Nullstellensatz Part I in Theorem 2.14, Galois isomorphism for radical coherent conditions in Corollary 2.15, contravariant functoriality `specComap` in Proposition 2.16, `X^{zc} ≃ₜ Spec^φ (A / ψ(X))` in Theorem 2.17, and `Spec^φ A ≃ₜ Spec^φ (red^φ A)` in Corollary 2.18).
- [`FreeAlgebraSpectrum.lean`](Papers/arxiv_2510_23647/FreeAlgebraSpectrum.lean) — Section 3.1 (free-algebra bridge `F_V(X) ≃ FreeAlgebra`, evaluation kernels in Lemma 3.1, disjunctive systems `DisjEq` and `disjZero` in Lemma 3.2, monotonicity in Lemma 3.3, Generalised Nullstellensatz Part II in Theorem 3.4, and the empty-set criterion `PUnit ∉ IS(K)`) and Section 3.2 (quasi-isomorphism `affineToSpec : (X → A) → Spec^{{A}} (L.Term X)` in Theorem 3.5 and `θ_{Rad(Y)} = ψ(α(Y))` in Proposition 3.6).
- [`IrreducibleSpectrum.lean`](Papers/arxiv_2510_23647/IrreducibleSpectrum.lean) — Section 5.1 (Corollary 5.3, Zariski closedness of irreducible components, correspondence with quotient spectra in Proposition 5.4) and Section 5.2 (distinguished open sets `D^φ`, Lemma 5.7, `n`-separation counterexamples and repaired equivalence for Theorem 5.8, `Dis(K) = Sep_ω(K)` in Lemma 5.9, Theorem 5.10, `primeDistinguished` vs. `primeRadical`, `ℤ` counterexample, and finite prime decomposition on Noetherian spectra / congruence-Noetherian algebras for Theorem 5.11).
- [`EquationalNoetherian.lean`](Papers/arxiv_2510_23647/EquationalNoetherian.lean) — Section 4 (equational Noetherianness for algebras, classes, and coherent conditions; six-way `equationalNoetherian_tfae` in Theorem 4.2; radical preservation in Corollary 4.3; hereditary compactness in Corollary 4.4; compact-top Remark 4.5; Noetherian-variety criterion; `fg_quasivariety_isp_reduced_separated_tfae` in Theorem 4.6; local closure `L_ω(K)` and `Q(K) = L_ω(ISP(K))` in Corollary 4.7), Section 5.2 combined prime decomposition (Theorem 5.11), Hilbert's basis theorem for commutative rings over `Language.ring`, and concrete instantiation on `ULift ℤ`.
- `## Formalization Notes` — Detailed documentation of the four statement discrepancies, their Lean counterexamples, and amended statements.

## Verification

Check the compiled formalization, module-system compliance, linter rules, and axiom hygiene with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2510_23647
lake exe axioms --module Papers.arxiv_2510_23647
```
