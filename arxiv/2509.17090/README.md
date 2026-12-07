# Formalization of `arXiv:2509.17090v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, characteristic-free Lean 4 (`v4.36.0`, `module` system) formalization of Oksana
Bezushchak, *Jordan homomorphisms of triangular algebras over noncommutative algebras*
(`Jordan_hom_triangular_alg.tex`, pinned to `arXiv:2509.17090v1`). All paper declarations live
strictly inside `namespace Papers.arxiv_2509_17090`.

## Formalization Notes

Source audit of `Jordan_hom_triangular_alg.tex` (`arXiv:2509.17090v1`,
Oksana Bezushchak, *Jordan homomorphisms of triangular algebras over noncommutative algebras*).

### Note 1: Missing `Φ`-linearity in the definition of Jordan homomorphism

1. **Exact source location**: `Jordan_hom_triangular_alg.tex`
   (`arXiv:2509.17090v1`), Section 1, lines 70–75 (*"An additive map $\varphi: A\to B$ is called a
   Jordan homomorphism..."*), propagating to the universal special envelope $U(A) = T(A)/J$ over
   $\Phi$ (Section 2, lines 221–248), Theorem 1 (Section 1, lines 145–147), and Theorem 2
   (Section 1, lines 168–173). (Contrast line 141 citing D. Benkovič's result for
   Jordan *$\Phi$-linear* homomorphisms and lines 186–204 explicitly requiring $\Phi$-linearity for
   derivations, antiderivations, and Jordan derivations.)
2. **Mathematical counterexample**: Without $\Phi$-linearity, an additive map preserving $x^2$ and
   $xyx$ need not factor $\Phi$-linearly through $S\langle T_n^0(R) \oplus (T_n^0(R))^{\mathrm{op}}\rangle$
   or split into a $\Phi$-algebra homomorphism and antihomomorphism agreeing with $\varphi$ on
   $\mathrm{Diag}(\Phi)$. In characteristic $2$, take $\Phi = R = \mathbb{F}_2 \times \mathbb{F}_2$
   with entrywise coordinate swap $\sigma(x, y) = (y, x)$; in characteristic $0$, take
   $\Phi = R = \mathbb{Z}[i]$ with entrywise conjugation $\sigma(a + bi) = a - bi$. Then
   $\varphi(M)_{jk} := \sigma(M_{jk})$ on $T_2(\Phi)$ is an additive Jordan ring homomorphism
   satisfying $\varphi(1) = 1$, yet for scalar $c = (1, 0)$ (respectively $c = i$), any
   $\Phi$-linear map $\chi$ or $\psi_1$ matching $\varphi$ on $\mathrm{Diag}(\Phi)$ forces
   $\sigma(c) \cdot 1 = \varphi(c \cdot 1) = c \cdot \varphi(1) = c \cdot 1$, contradiction.
3. **Compiling Lean disproofs (`Papers/arxiv_2509_17090/Counterexamples.lean`)**:
   - `Papers.arxiv_2509_17090.errata_char_two_additive_jordanRingHom_not_standard_nor_decomposable`
     (characteristic $2$, `Φ = ZMod 2 × ZMod 2`, `CharP Φ 2`)
   - `Papers.arxiv_2509_17090.errata_char_zero_additive_jordanRingHom_not_standard_nor_decomposable`
     (characteristic $0$, `Φ = GaussianInt`, `CharZero Φ`)
4. **Sharp repaired formalization**:
   - `Papers/arxiv_2509_17090/JordanHom.lean` defines both `NonUnitalJordanRingHom` (merely
     additive, used for the formalization notes disproofs) and `NonUnitalJordanAlgHom Φ A B` ($\Phi$-linear)
     inside `namespace Papers.arxiv_2509_17090`.
   - `Papers/arxiv_2509_17090/UniversalEnvelopeIso.lean` (`Papers.arxiv_2509_17090.piZero_bijective`)
     and `Papers/arxiv_2509_17090/JordanDecomposition.lean`
     (`Papers.arxiv_2509_17090.jordanAlgHom_triZero_isStandard`,
     `Papers.arxiv_2509_17090.jordanAlgHom_triZero_existsUnique_decomposition`) establish
     Proposition 1, Theorem 1, and Theorem 2 faithfully for
     `φ : NonUnitalJordanAlgHom Φ (upperTriangularSubalgebra Φ n R) B` in arbitrary characteristic.

### Note 2: Misidentified target rings in Eq. (2) and Eq. (3)

1. **Exact source location**: `Jordan_hom_triangular_alg.tex`
   (`arXiv:2509.17090v1`), Section 3, proof of Theorem 2, lines 472–479 (Eq. (2) at line 475
   and Eq. (3) at line 479), claiming that the subalgebras
   $$\{a + a^{\mathrm{op}} \mid a \in \mathrm{Diag}(\Phi)\} + S_n(R)
   \quad\text{and}\quad
   \{a + a^{\mathrm{op}} \mid a \in \mathrm{Diag}(\Phi)\} + S_n(R)^{\mathrm{op}}$$
   are isomorphic to $S_n(R)$ and $S_n(R)^{\mathrm{op}}$, respectively.
2. **Mathematical counterexample**: Whenever $n$ is nonempty and $\Phi, R$ are nontrivial, both
   subalgebras contain the nonzero multiplicative identity $(1, 1^{\mathrm{op}})$, whereas every
   element of $S_n(R)$ and $S_n(R)^{\mathrm{op}}$ satisfies $x^{|n|} = 0$, so neither $S_n(R)$ nor
   $S_n(R)^{\mathrm{op}}$ contains a nonzero idempotent (in particular, neither is unital). Hence
   no ring isomorphism exists between the subalgebras in Eqs. (2)–(3) and $S_n(R)$
   or $S_n(R)^{\mathrm{op}}$. Instead, by $\mathrm{Diag}(\Phi) \ltimes S_n(R) = T_n^0(R)$, they are
   canonically isomorphic to $T_n^0(R)$ and $(T_n^0(R))^{\mathrm{op}}$.
3. **Compiling Lean disproofs (`Papers/arxiv_2509_17090/Counterexamples.lean`)**:
   - `Papers.arxiv_2509_17090.errata_leftFactorSubalgebra_not_ringEquiv_strictUpper` and concrete
     instance `Papers.arxiv_2509_17090.errata_eq2_not_iso_strictUpperIdeal`
   - `Papers.arxiv_2509_17090.errata_rightFactorSubalgebra_not_ringEquiv_strictUpperOp` and
     concrete instance `Papers.arxiv_2509_17090.errata_eq3_not_iso_strictUpperIdealOp`
4. **Sharp repaired formalization (`Papers/arxiv_2509_17090/JordanDecomposition.lean`)**:
   - `Papers.arxiv_2509_17090.leftFactorSubalgebra_toSubmodule_eq_diag_sup_strictLeft` and
     `Papers.arxiv_2509_17090.triZeroAlgEquivLeftFactor : triZeroSubalgebra Φ n R ≃ₐ[Φ] leftFactorSubalgebra Φ n R`
   - `Papers.arxiv_2509_17090.rightFactorSubalgebra_toSubmodule_eq_diag_sup_strictRight` and
     `Papers.arxiv_2509_17090.triZeroOpAlgEquivRightFactor : (triZeroSubalgebra Φ n R)ᵐᵒᵖ ≃ₐ[Φ] rightFactorSubalgebra Φ n R`
   - Factor embeddings `Papers.arxiv_2509_17090.symmDiagLeftIncl` and
     `Papers.arxiv_2509_17090.symmDiagRightIncl` yielding
     `Papers.arxiv_2509_17090.triZeroHomPart` and `Papers.arxiv_2509_17090.triZeroAntiHomPart`
     in Theorem 2.

### Prose Note (Non-Statement Diagram Scope in Proof of Theorem 1)

* **Source location**: `Jordan_hom_triangular_alg.tex`
  (`arXiv:2509.17090v1`), Section 3, lines 425–441 (proof of Theorem 1).
* **Explanation**: The prose writes a diagram through $S\langle A \oplus A^{\mathrm{op}}\rangle \to B$
  before passing to $S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle \to B$, even though
  Proposition 1 only proves $\pi^0: U^0(A) \xrightarrow{\sim} S\langle A^0 \oplus
  (A^0)^{\mathrm{op}}\rangle$ (not $\pi : U(A) \to S\langle A \oplus A^{\mathrm{op}}\rangle$). The
  theorem statement itself (Theorem 1) only asserts standardness on $A^0 = T_n^0(R)$, and
  the formalization (`Papers.arxiv_2509_17090.symmDiagFactorization` in
  `Papers/arxiv_2509_17090/JordanDecomposition.lean`) avoids the intermediate slip by composing
  `UniversalSpecialEnvelope.liftNonUnital Φ φ`, the inclusion $U^0(A) \hookrightarrow U(A)$, and
  $(\pi^0)^{-1}$ directly on $S\langle A^0 \oplus (A^0)^{\mathrm{op}}\rangle$.

## Source & Attribution

- **Title**: *Jordan homomorphisms of triangular algebras over noncommutative algebras*
- **Author(s)**: Oksana Bezushchak
- **Copyright**: Copyright © 2025 Oksana Bezushchak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17090 (`arXiv:2509.17090v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Bridges

Built directly on `Mathlib`, `TauCeti` (`TauCeti.RingTheory.Derivation.Bimodule`,
`TauCeti.RingTheory.TwoSidedIdeal.Quotient`), and `PaperLib`
(`PaperLib.LinearAlgebra.Matrix.TriangularSubring`, `PaperLib.Algebra.NonAssoc.JordanHom`):

- `Papers.arxiv_2509_17090.upperTriangularSubalgebra Φ n R` is defined via Mathlib's
  `Matrix.blockTriangularSubalgebra Φ R id` and agrees as a subring with `PaperLib`'s
  `Matrix.upperTriangularSubring n R` (`toSubring_upperTriangularSubalgebra`).
- Quadratic `NonUnitalJordanAlgHom` (preserving both `a * a` and `a * b * a` in arbitrary
  characteristic) bridges to `PaperLib`'s anticommutator framework via
  `NonUnitalJordanAlgHom.toAntiCommutatorHom` (`AntiCommutator.homEquiv`).
- `UniversalSpecialEnvelope Φ A = TensorAlgebra Φ A ⧸ relIdeal Φ A` formalizes the unital
  quadratic universal special enveloping algebra $U(A) = T(A)/J$ of Section 2 (distinct from
  `PaperLib.Algebra.NonAssoc.SpecialUniversalEnvelope`, which quotients `ReducedTensorAlgebra`
  by the linearized anticommutator relation $xy + yx$).

## Module Architecture

| File | Scope & Key Declarations (in `namespace Papers.arxiv_2509_17090`) |
|:--- |:--- |
| [`Papers/arxiv_2509_17090.lean`](Papers/arxiv_2509_17090/) | Umbrella module `public import`ing all 7 submodules |
| [`Papers/arxiv_2509_17090/TriangularAlgebra.lean`](Papers/arxiv_2509_17090/TriangularAlgebra.lean) | `upperTriangularSubalgebra`, `strictUpperIdeal`, `diagPhiSubalgebra`, `triZeroSubalgebra`, `diagPartZeroAlgHom`, `TriZeroBimodule`, root grading (`rootWeight`, `peircePiece`, `rootPiece`, `RootGrading`), `diagEntryAlgHom`, `topLeftAlgHom` |
| [`Papers/arxiv_2509_17090/JordanHom.lean`](Papers/arxiv_2509_17090/JordanHom.lean) | `NonUnitalJordanRingHom`, `NonUnitalJordanAlgHom`, `symmetricDiagSubalgebra`, `NonUnitalJordanAlgHom.IsStandard`, `UniversalSpecialEnvelope` (`u`, `lift`, `liftNonUnital`, `pi`, `instStarRing`), `BimoduleAntiderivation`, `JordanBimoduleDerivation` |
| [`Papers/arxiv_2509_17090/RootVanishing.lean`](Papers/arxiv_2509_17090/RootVanishing.lean) | Positive roots `positiveRoots`, `u_rootPiece_mul_u_rootPiece_eq_zero` (Lemma 1), `uZeroSubalgebra`, `uZeroSubalgebra_toSubmodule_eq_tripleSpan` (Lemma 2) |
| [`Papers/arxiv_2509_17090/UniversalEnvelopeIso.lean`](Papers/arxiv_2509_17090/UniversalEnvelopeIso.lean) | `piZero`, `piZero_bijective` (Proposition 1), `piZeroSymm`, `piZeroRingEquiv`, `piZeroLinearEquiv`, noncommutative `T_2(M_2(ℤ))` witness |
| [`Papers/arxiv_2509_17090/JordanDecomposition.lean`](Papers/arxiv_2509_17090/JordanDecomposition.lean) | `jordanAlgHom_triZero_isStandard` (Theorem 1), Eqs. (1)–(3), `triZeroAlgEquivLeftFactor`, `triZeroOpAlgEquivRightFactor`, `symmDiag_semidirect_decomp`, `jordanAlgHom_triZero_existsUnique_decomposition` (Theorem 2) |
| [`Papers/arxiv_2509_17090/JordanDerivations.lean`](Papers/arxiv_2509_17090/JordanDerivations.lean) | `strictUpperCommutatorSubmodule`, `triZeroDerivationPart`, `triZeroAntiderivationPart`, `jordanBimoduleDerivation_triZero_exists_derivation_add_antiderivation` (Theorem 3) |
| [`Papers/arxiv_2509_17090/Counterexamples.lean`](Papers/arxiv_2509_17090/Counterexamples.lean) | `ExtTwoInt`, Remark 1 (`jordanAlgHom_topLeft_comp_not_exists_algHom_add_anti`, `rem_triTwo_extTwoInt_witness`), joint non-vacuity witnesses, formalization notes disproofs |
| [Formalization Notes](#formalization-notes) | Formalization notes log, compiling disproofs, adjusted formulations, and proof-diagram note |

## Source Correspondence

All declarations below live in `namespace Papers.arxiv_2509_17090`.

| Source Location (`Jordan_hom_triangular_alg.tex`, `arXiv:2509.17090v1`) | Formalization Declaration(s) | Status |
|:--- |:--- |:--- |
| Sec. 1 (lines 70–75, Jordan hom def) | `NonUnitalJordanRingHom`, `NonUnitalJordanAlgHom` | Repaired (`Φ`-linearity added; see `## Formalization Notes` #1) |
| Sec. 1 (lines 78–95, anti-hom & standard) | `symmetricDiagSubalgebra`, `symmDiagMap`, `NonUnitalJordanAlgHom.IsStandard`, `IsStandard.existsUnique` | Faithful |
| Sec. 1 (lines 100–135, `T_n, S_n, Diag, T_n^0`) | `upperTriangularSubalgebra`, `strictUpperIdeal`, `diagPhiSubalgebra`, `triZeroSubalgebra`, `diagPartZeroAlgHom` | Faithful (general finite linear order `n`) |
| Sec. 1, Theorem 1 (lines 145–147, 422–442) | `jordanAlgHom_triZero_isStandard`, `jordanAlgHom_triZero_existsUnique_factorization` | Generalizes (`n` arbitrary finite linear order) & Repaired (`NonUnitalJordanAlgHom`) |
| Sec. 1 (lines 159–163, semidirect splitting) | `symmDiagToDiagAlgHom`, `symmDiagOfDiagAlgHom`, `symmDiagStrict{Left,Right}{Ideal,RingEquiv}`, `symmDiag_semidirect_decomp` | Faithful |
| Sec. 1, Theorem 2 (lines 168–173, 444–496) | `jordanAlgHom_triZero_existsUnique_decomposition`, `triZeroHomPart`, `triZeroAntiHomPart`, `eq_triZero{,Anti}HomPart_of_decomposition` | Generalizes (`n` arbitrary finite linear order) & Repaired (`NonUnitalJordanAlgHom`) |
| Sec. 1, Theorem 3 (lines 185–217) | `BimoduleAntiderivation`, `JordanBimoduleDerivation`, `strictUpperCommutatorSubmodule`, `jordanBimoduleDerivation_triZero_exists_derivation_add_antiderivation` | Generalizes (`n` arbitrary finite linear order) |
| Sec. 2 (lines 221–248, `U(A), u, π, U^0(A)`) | `UniversalSpecialEnvelope`, `UniversalSpecialEnvelope.u`, `lift`, `liftNonUnital`, `pi`, `instStarRing`, `uZeroSubalgebra`, `piZero` | Faithful (under `Φ`-linear `NonUnitalJordanAlgHom`) |
| Sec. 2, Proposition 1 (lines 251–253, 376–417) | `piZero_injective`, `piZero_bijective`, `piZeroRingEquiv`, `piZeroLinearEquiv` | Generalizes (`n` arbitrary finite linear order) |
| Sec. 2, Lemma 1 (lines 276–360) | `positiveRoots`, `u_rootPiece_mul_u_rootPiece_eq_zero` | Generalizes (`n` arbitrary finite linear order) |
| Sec. 2, Lemma 2 (lines 365–371) | `uZeroSubalgebra_toSubmodule_eq_tripleSpan`, `eq_sum_u_triple_of_mem_uZeroSubalgebra`, `add_star_mem_u_triZero_of_mem_uZeroSubalgebra` | Generalizes (`n` arbitrary finite linear order) |
| Sec. 3, Eq. (1) (lines 446–450) | `symmetricDiagSubalgebra_toSubmodule_eq_diag_sup_strictLeft_sup_strictRight`, `existsUnique_decomp_of_mem_symmetricDiagSubalgebra` | Faithful |
| Sec. 3, Eq. (2) (lines 472–475) | `leftFactorSubalgebra_toSubmodule_eq_diag_sup_strictLeft`, `triZeroAlgEquivLeftFactor` | Repaired (`≃ₐ[Φ] T_n^0(R)`, not `S_n(R)`; see `## Formalization Notes` #2) |
| Sec. 3, Eq. (3) (lines 476–479) | `rightFactorSubalgebra_toSubmodule_eq_diag_sup_strictRight`, `triZeroOpAlgEquivRightFactor` | Repaired (`≃ₐ[Φ] (T_n^0(R))^{\mathrm{op}}`, not `S_n(R)^{\mathrm{op}}`; see `## Formalization Notes` #2) |
| Sec. 3, Remark 1 (lines 498–506) | `jordanAlgHom_topLeft_comp_not_exists_algHom_add_anti`, `jordanAlgHom_topLeft_comp_not_exists_ringHom_add_anti`, `rem_triTwo_extTwoInt_witness` | Faithful (with explicit witness under standard Lean axioms on `T_2(\Lambda(\mathbb{Z}^2))`) |

## Joint Intended-Domain Non-Vacuity Witnesses

- **`Papers.arxiv_2509_17090.noncomm_fin_two_matrix_int_witness`** (`Papers/arxiv_2509_17090/TriangularAlgebra.lean`) and
  **`Papers.arxiv_2509_17090.universalEnvelopeProp_fin_two_matrix_int_witness`**
  (`Papers/arxiv_2509_17090/UniversalEnvelopeIso.lean`): verify noncommutativity of $R = M_2(\mathbb{Z})$, strict inclusions
  $\mathrm{Diag}(\mathbb{Z}) < T_2^0(R) < T_2(R)$, nontrivial root square vanishing
  $u(e_{01}(1))^2 = 0$, and bijectivity of $\pi^0$.
- **`Papers.arxiv_2509_17090.theorems_one_two_noncomm_witness`** (`Papers/arxiv_2509_17090/Counterexamples.lean`):
  constructs the canonical Jordan homomorphism $\varphi: T_2(M_2(\mathbb{Z})) \to
  T_2(M_2(\mathbb{Z})) \times T_2(M_2(\mathbb{Z}))^{\mathrm{op}}$ over noncommutative
  $R = M_2(\mathbb{Z})$ and proves noncommutativity, strict algebra chain, and unique Theorem 1 /
  Theorem 2 decomposition $(\psi_1, \psi_2)$ with both components nonzero, distinct, $\psi_1$ not an
  antihomomorphism, and $\psi_2$ not a homomorphism.
- **`Papers.arxiv_2509_17090.theorem_three_noncomm_witness`** (`Papers/arxiv_2509_17090/Counterexamples.lean`): over
  $R = T_2(\mathbb{Z})$ (noncommutative) and $n = \mathrm{Fin}\,3$ (so $[S_3(R), S_3(R)] \neq \perp$),
  constructs a nontrivial Jordan derivation $d : T_3(R) \to T_3(R) \times \mathrm{IntDiagShiftBimodule}$
  whose every Theorem 3 splitting pair $(d_1, d_2)$ has **both** $d_1 \neq 0$ and $d_2 \neq 0$.
- **`Papers.arxiv_2509_17090.rem_triTwo_extTwoInt_witness`** (`Papers/arxiv_2509_17090/Counterexamples.lean`): constructs
  the noncommutative exterior algebra $\Lambda(\mathbb{Z}^2)$ (`ExtTwoInt`) and its degree-$2$
  truncation `ExtTwoInt.truncHom`, proving under standard Lean axioms that
  $\psi \circ p : T_2(\Lambda(\mathbb{Z}^2)) \to \Lambda(\mathbb{Z}^2)$ is a Jordan homomorphism
  that cannot be represented as the sum of a ring homomorphism and a ring antihomomorphism.
