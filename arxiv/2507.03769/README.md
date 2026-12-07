# Representations of the Group of Two-Diagonal Triangular Matrices (`arXiv:2507.03769v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Dmitry Fuchs** and **Alexandre Kirillov**, *"Representations of the group of two-diagonal triangular matrices"*, `arXiv:2507.03769v1` (2025).

## Formalization Notes

- **Paper**: Dmitry Fuchs, Alexandre Kirillov, *Representations of the group of two-diagonal triangular matrices*, `arXiv:2507.03769v1` (2025), https://arxiv.org/abs/2507.03769.
- **Compiled TeX source**: `twodiagonal5new.tex`.

All amended statements and counterexamples listed below are formalized in `namespace Papers.arxiv_2507_03769` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 2.3.3, Corollary 2.5 (`twodiagonal5new.tex`, line 323)

- **Printed statement**: For odd $n$, Corollary 2.5 displays
  $$Q_{\mathrm{even}}(n) = 2\,Q_{\mathrm{odd}}(n) + 1.$$
- **Note**: Proposition 2.4 (`twodiagonal5new.tex`, line 319) establishes that for odd $n \ge 1$,
  $$Q_{\mathrm{even}}(n) = \frac{2^n + 1}{3}, \qquad Q_{\mathrm{odd}}(n) = \frac{2^{n-1} + 2}{3},$$
  whence $2\,Q_{\mathrm{odd}}(n) = \frac{2^n + 4}{3} = Q_{\mathrm{even}}(n) + 1$, i.e., $Q_{\mathrm{even}}(n) = 2\,Q_{\mathrm{odd}}(n) - 1$. This matches the numerical table in Section 2.3.3 (`twodiagonal5new.tex`, lines 255–296), where $Q_{\mathrm{even}}(1) = 1, Q_{\mathrm{odd}}(1) = 1$, $Q_{\mathrm{even}}(3) = 3, Q_{\mathrm{odd}}(3) = 2$, and $Q_{\mathrm{even}}(5) = 11, Q_{\mathrm{odd}}(5) = 6$.
- **Lean counterexamples and repairs** (`Papers/arxiv_2507_03769/OrderedPartitions.lean`):
  - Counterexamples: `corollary_2_5_odd_disproof` (disproving $Q_{\mathrm{even}}(n) = 2\,Q_{\mathrm{odd}}(n) + 1$ for every odd $n$) and `corollary_2_5_odd_disproof_three` ($n = 3$).
  - Amended statements: `qEven_add_one_eq_two_mul_qOdd_of_odd` ($Q_{\mathrm{even}}(n) + 1 = 2\,Q_{\mathrm{odd}}(n)$) and `qEven_eq_two_mul_qOdd_sub_one_of_odd` ($Q_{\mathrm{even}}(n) = 2\,Q_{\mathrm{odd}}(n) - 1$, guarded by `one_le_two_mul_qOdd_of_odd`).

### 2. Section 3.2, Theorem 3.1 (`twodiagonal5new.tex`, lines 548–550 and 597)

- **Printed statement**: For $n \ge 3$ and $k \le n - 1$, Theorem 3.1 displays the unweighted recurrences
  $$d_n^\circ(k) = d_{n-1}^\bullet(k - 1) + d_{n-1}^\circ(k), \qquad d_n^\bullet(k) = d_{n-1}^\bullet(k - 1) + d_{n-2}(k - 1),$$
  with base values printed on line 597 as $d_n^\circ(0) = q^{n-2}$ ($n \ge 2$) and $d_3^\circ(1) = q - 1$.
- **Note**: As explained in Section 3.2 (`twodiagonal5new.tex`, line 472), a heavy/light dot string with $m$ heavy dots ($a_i \neq 0$) and $\ell$ $b$-invariants contributes $(q - 1)^m q^\ell$ adjoint classes of dimension $k = n - 1 - \ell$ over $\mathbb{F}_q$. In the five-row prefix-removal table of the proof (`twodiagonal5new.tex`, lines 555–592), decreasing $m$ by $1$ scales the contribution by $q - 1$ and decreasing $\ell$ by $1$ scales the contribution by $q$:
  - $\circ \mid \bullet \dots$: $\Delta m = 0, \Delta \ell = 0 \implies 1 \cdot d_{n-1}^\bullet(k - 1)$,
  - $\circ \mid \circ \dots$: $\Delta m = 0, \Delta \ell = -1 \implies q \cdot d_{n-1}^\circ(k)$,
  - $\bullet \mid \bullet \dots$: $\Delta m = -1, \Delta \ell = 0 \implies (q - 1) \cdot d_{n-1}^\bullet(k - 1)$,
  - $\bullet \circ \mid \bullet \dots$ and $\bullet \circ \mid \circ \dots$: $\Delta m = -1, \Delta \ell = -1 \implies q(q - 1) \cdot d_{n-2}(k - 1)$.

  Consequently, for $n \ge 3$ and $1 \le k$, the weighted recurrences are
  $$d_n^\circ(k) = d_{n-1}^\bullet(k - 1) + q\,d_{n-1}^\circ(k),$$
  $$d_n^\bullet(k) = (q - 1)\,d_{n-1}^\bullet(k - 1) + q(q - 1)\,d_{n-2}(k - 1),$$
  with base values $d_n^\circ(0) = q^{n-1}$ ($n \ge 1$), $d_n^\bullet(0) = 0$ ($n \ge 2$), and $d_3^\circ(1) = q(q - 1)$, matching the explicit $n = 3$ enumeration table (`twodiagonal5new.tex`, lines 477–546, where line 546 writes subscript $4$ for $3$). For instance, over any finite field $\mathbb{F}_q$ ($q \ge 2$), $d_3^\circ(1) = q(q - 1) \neq 0 + (q - 1) = d_2^\bullet(0) + d_2^\circ(1)$ and $d_3^\bullet(1) = q^2(q - 1) \neq 0 + 1 = d_2^\bullet(0) + d_1(0)$.
- **Lean counterexamples and repairs** (`Papers/arxiv_2507_03769/AdjointClasses.lean`):
  - Counterexamples: `theorem_3_1_light_disproof` and `theorem_3_1_heavy_disproof` (over any finite field `Fq` at $(n, k) = (3, 1)$ and $(4, 2)$).
  - Amended statements: `classCountLight_rec`, `classCountHeavy_rec_split`, `classCountHeavy_rec`, `classCountLight_zero`, and `classCountLight_three_one`.

### 3. Section 3.3.2, Proposition 3.3(iv) (`twodiagonal5new.tex`, line 633)

- **Printed statement**: Part (iv) of Proposition 3.3 prints: *"For a class $c \in C(I)$, the number of $b$-invariants is $|I^+| + 1$."*
- **Note**: In the proof immediately following (`twodiagonal5new.tex`, lines 644–647), comparing $|c| = q^{|I^-|}$ with $|c| = q^{n - 1 - |b\text{-inv.}|}$ yields
  $$|b\text{-inv.}| = n - 1 - |I^-| = |I^+| - 1$$
  (with $|I^+| \ge 1$ whenever $n \ge 1$ and $I \subseteq \{1, \dots, n\}$ is sparse). Both Proposition 3.3(v) (`twodiagonal5new.tex`, line 635: $(q - 1)^{|I|} q^{|I^+| - 1}$) and Section 5.2 (`twodiagonal5new.tex`, line 1168: $|I^+| - 1$ $b$-invariants) use $|I^+| - 1$.
- **Lean counterexamples and repairs** (`Papers/arxiv_2507_03769/AdjointClasses.lean`):
  - Counterexamples: `prop_3_3_iv_disproof` (for every $n \ge 1$ and sparse $I \subseteq \mathrm{Fin}\, n$) and `prop_3_3_iv_concrete_disproof` ($n = 2, I = \emptyset$, where $|I^+| = 2$ and the number of $b$-invariants is $1 \neq 3$).
  - Amended statement: `bInvariantCount_eq_card_sparsePlus_sub_one` (with `sparsePlus_card_pos` establishing $1 \le |I^+|$).

## Source & Attribution

- **Title**: *Representations of the group of two-diagonal triangular matrices*
- **Author(s)**: Dmitry Fuchs, Alexandre Kirillov
- **Copyright**: Copyright © 2025 Dmitry Fuchs, Alexandre Kirillov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.03769 (`arXiv:2507.03769v1`); arXiv math.RT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, construction, lemma, proposition, theorem, and corollary in the compiled source `twodiagonal5new.tex` (`arXiv:2507.03769v1`, Sections 1–5) is formalized inside `namespace Papers.arxiv_2507_03769` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external `megatheorem`s.

Three minor formula discrepancies in `arXiv:2507.03769v1` (a sign in Corollary 2.5 for odd $n$, omitted $(q - 1)$ and $q$ scaling factors in Theorem 3.1, and $+1$ vs. $-1$ in Proposition 3.3(iv)) are documented alongside counterexamples and amended theorems in `## Formalization Notes`.

## Canonical Shared Carriers

The formalization states its definitions and theorems on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Algebraic group & quotient presentation**: `TauCeti.upperUnitriangularGroup (Fin (n + 1)) K` (`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic`) and `PaperLib.GroupTheory.SpecificGroups.UpperUnitriangularCommutator`, realizing `TwoDiagonalGroup n K` directly as the quotient by the second commutator subgroup `⁅⁅N_n(K), N_n(K)⁆, N_n(K)⁆`.
- **Lie algebra & dual space**: `TauCeti.StrictlyUpperLieAlgebra (Fin (n + 1)) K` (`TauCeti.Algebra.Lie.GeneralLinear.Borel`), `LieIdeal.Quotient` (`Mathlib.Algebra.Lie.Quotient`), and `Module.Dual K` (`Mathlib.LinearAlgebra.Dual.Defs`).
- **Combinatorics & geometry**: `Composition n` (`Mathlib.Combinatorics.Enumerative.Composition`), `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`), `AffineSubspace` (`Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs`), and `ConjClasses` (`Mathlib.Algebra.Group.Conj`).
- **Representation theory & characters**: `AddChar Fq ℂ` (`Mathlib.NumberTheory.LegendreSymbol.AddCharacter`), `Representation ℂ G V` (`Mathlib.RepresentationTheory.Character`), `PiTensorProduct` (`TauCeti.RepresentationTheory.Tensor.Pi.Basic`), `FDRep` and `TauCeti.indFDRep` (`TauCeti.RepresentationTheory.Induction.LinearCharacter`), and `TauCeti.ClassFunction` (`TauCeti.RepresentationTheory.CharacterTable.Completeness`, `IrreducibleClassification`, `Determined`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2507_03769.lean`](Papers/arxiv_2507_03769/) | Top-level umbrella re-exporting all 15 modules of the formalization. |
| [`TwoDiagonalGroup.lean`](Papers/arxiv_2507_03769/TwoDiagonalGroup.lean) | §1 & §2.4 eq. (3): `UpperUnitriangularN`, `secondCommutatorSubgroup`, `TwoDiagonalGroup`, coordinates `elem α β`, `TwoDiagonalLieAlgebra`, `TwoDiagonalDual`, `adjointRep`, `coadjointRep` (eq. (1)), and `blockProjHom`. |
| [`OrderedPartitions.lean`](Papers/arxiv_2507_03769/OrderedPartitions.lean) | §2.3: even/odd ordered partitions (`IsEvenType`, `IsOddType`), `qEven`, `qOdd`, Lemma 2.2 (`card_composition_even_odd`), Lemma 2.3 (`qEven_eq_qOdd_succ`), Proposition 2.4, amended Corollary 2.5, and Propositions 2.6–2.7 (`Nat.fib`). |
| [`CoadjointOrbits.lean`](Papers/arxiv_2507_03769/CoadjointOrbits.lean) | §2.1–2.2, §2.4: `CoadjointOrbit`, affine-subspace structure, odd-$n$ invariant (eq. (2)), `even_coadjointOrbitDim`, Theorem 2.1 (`card_coadjointOrbits_dim_two_mul`), and decomposition into basic coadjoint orbits (`orbitOfCompositionEquivBasicProd`). |
| [`AdjointClasses.lean`](Papers/arxiv_2507_03769/AdjointClasses.lean) | §3.1–3.3: `AdjointClass`, `adjointClassEquivConjClasses`, heavy/light dot supports (eq. (4)) and $b$-invariants, amended Theorem 3.1 (`classCountLight_rec`, `classCountHeavy_rec`), Proposition 3.2 (`card_sparseSubsets`), `mSet`, involutions in characteristic $2$, containers `container`, stabilizers `containerStabilizer`, and Proposition 3.3(i)–(v). |
| [`PolarizationSetup.lean`](Papers/arxiv_2507_03769/PolarizationSetup.lean) | §4.1–4.2: master equation representation, coadjoint stabilizers, basic polarizations `basicPolarizationSubgroup` ($P = A_+ \ltimes B$), even-$n$ diagram (eq. (5)), and explicit coset sections `basicCosetSection`. |
| [`BasicRepresentations.lean`](Papers/arxiv_2507_03769/BasicRepresentations.lean) | §4.2: basic coadjoint-orbit representations `basicOrbitRep`, odd-$n$ invariant and $\kappa$-parameterization (eqs. (6)–(7)), character formulas `basicOrbitRep_character_of_even` and `basicOrbitRep_character_of_odd`, and `isIrreducible_basicOrbitRep`. |
| [`OrbitRepresentations.lean`](Papers/arxiv_2507_03769/OrbitRepresentations.lean) | §4.3 & §5.4: general coadjoint-orbit representations `orbitRep` and indexed tensor products `orbitPiTensorRep`, `orbitPiTensorRepEquivOrbitRep`, product character formula `orbitRep_character`, and coordinate formula `orbitRep_character_elem`. |
| [`OrbitClassification.lean`](Papers/arxiv_2507_03769/OrbitClassification.lean) | §4.3: character injectivity `orbitRep_character_injective`, `isIrreducible_orbitRep`, Plancherel identity `sum_finrank_sq_orbitRep` (eq. (8)), `card_coadjointOrbit_eq_card_conjClasses`, `basisOfOrbitRepCharacters`, and Kirillov classification `existsUnique_coadjointOrbit_of_isIrreducible`. |
| [`EvenFlocks.lean`](Papers/arxiv_2507_03769/EvenFlocks.lean) | §5.3.1: even-flock heads and tails, `EvenFlock`, interval characterization `[F.head, F.tail]`, carrier size $2^{k-1}$ ($k \ge 1$, and $1$ at $k = 0$), and count `card_evenFlock` ($F_{n+1}$). |
| [`Flocks.lean`](Papers/arxiv_2507_03769/Flocks.lean) | §5.3.2–5.3.3: `OddFlock`, combined `Flock`, `card_oddFlock` ($F_n$), `card_flock` ($F_{n+2}$), unique flock membership away from `Composition.ones n`, and double membership `mem_flock_carrier_ones_iff`. |
| [`FlockContainers.lean`](Papers/arxiv_2507_03769/FlockContainers.lean) | §5.3.3–5.3.5: sparse container assignments `evenFlockSparse`, `oddFlockSparse`, explicit bijection `flockContainerEquiv`, and small-$n$ / worked flock examples (`flock_small_n_counts`, `flock_paper_examples`). |
| [`ModelFoundations.lean`](Papers/arxiv_2507_03769/ModelFoundations.lean) | §5.1–5.2: `IsModel` and `IsFDModel` predicates, character criteria, equivariant line-bundle cocycles `IsLiftingCocycle` on `Ad`-invariant subsets, `twistedFunctionRep`, character decomposition into induced representations, and `stabilizerLinearCharEquiv` (eq. (9)). |
| [`StabilizerAssignment.lean`](Papers/arxiv_2507_03769/StabilizerAssignment.lean) | §5.5: divider sets `nonUnderlinedBetas`, `underlinedBetas`, `activeAlphas`, explicit centralizer character assignment `modelCoeffA` and `modelCoeffB` (eqs. (12)–(13)), and stabilizer compatibility `isValidStabilizerCharCoeff_modelCoeff`. |
| [`ModelCarrier.lean`](Papers/arxiv_2507_03769/ModelCarrier.lean) | §5.1–5.2, §5.4–5.5: container parameter bijections, `mClassStabilizerChar`, `mClassIndFDRep`, `twoDiagonalModelRep`, `twoDiagonalModelFDRep`, geometric model `twoDiagonalTwistedModelRep` on `mSet n Fq → ℂ`, and global character expansion `character_twoDiagonalModelRep_elem`. |
| [`Model.lean`](Papers/arxiv_2507_03769/Model.lean) | §5.1, §5.4–5.5: fiberwise and per-flock character identities (`sum_mClassIndFDRep_character_nontrivial_eq_sum_flock`, `sum_mClassIndFDRep_character_trivial_eq_sum_ones`), global character identity `character_twoDiagonalModelRep_eq_sum_orbitRep`, main model theorems `isModel_twoDiagonalModelRep`, `isFDModel_twoDiagonalModelFDRep`, `isModel_twoDiagonalTwistedModelRep`, and intended-domain witnesses (`intendedDomain_model_zmod2_n6`, `intendedDomain_model_zmod3_n7`). |

## Main Formalized Theorems

- **Coadjoint Orbit Enumeration (Theorem 2.1)**: `card_coadjointOrbits_dim_two_mul` proves that for $1 \le k$ and $2k \le n$, the number of coadjoint orbits of dimension $2k$ in $\mathfrak{g}_n^\ast(\mathbb{F}_q)$ equals $q^{n - k - 1}(q - 1)^k\bigl(\binom{n - k - 1}{k} q + \binom{n - k - 1}{k - 1}\bigr)$ (with $q^n$ at $k = 0$ via `card_coadjointOrbitsOfDim_zero` and `card_coadjointOrbits_dim_two_mul_all` for all $k$).
- **Even/Odd Partition Polynomials & Fibonacci Identities (Lemmas 2.2–2.3, Propositions 2.4, 2.6, 2.7, Corollary 2.5)**: `card_composition_even_odd`, `qEven_eq_qOdd_succ`, `qEven_even`, `qEven_odd`, `qOdd_even`, `qOdd_odd`, `qEven_eq_two_mul_qOdd_of_even`, `qEven_add_one_eq_two_mul_qOdd_of_odd`, `card_composition_ones_twos`, and `card_composition_odd_parts`.
- **Adjoint Classes, Sparse Containers & Stabilizers (Theorem 3.1, Propositions 3.2–3.3)**: `adjointClassEquivConjClasses`, `classCountLight_rec`, `classCountHeavy_rec`, `card_sparseSubsets`, `card_containers`, `card_containerStabilizer`, `card_conjClass_of_subset_container`, `bInvariantCount_eq_card_sparsePlus_sub_one`, and `card_containerClasses`.
- **Orbit Method & Kirillov Classification (Section 4)**: `basicOrbitRep_character_of_even`, `basicOrbitRep_character_of_odd`, `isIrreducible_basicOrbitRep`, `orbitPiTensorRepEquivOrbitRep`, `orbitRep_character`, `isIrreducible_orbitRep`, `sum_finrank_sq_orbitRep`, `card_coadjointOrbit_eq_card_conjClasses`, `basisOfOrbitRepCharacters`, and `existsUnique_coadjointOrbit_of_isIrreducible`.
- **Flocks & Geometric / Direct-Sum Models (Section 5)**: `flockContainerEquiv`, `sum_mClassIndFDRep_character_nontrivial_eq_sum_flock`, `character_twoDiagonalModelRep_eq_sum_orbitRep`, `isModel_twoDiagonalModelRep`, `isFDModel_twoDiagonalModelFDRep`, `isModel_twoDiagonalTwistedModelRep`, and `twoDiagonalTwistedModelRep_charTwo_carrier_eq_involutions`.
