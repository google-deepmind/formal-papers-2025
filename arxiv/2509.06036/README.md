# Equivariant Modular Functions and Quantizations of Continued Fractions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Mustafa Topkara and A. Muhammed Uludağ, *"Equivariant Modular
Functions and Quantizations of Continued Fractions"* (`arXiv:2509.06036v1`, 2025), proved
completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero custom axioms.

## Formalization Notes

All notes below refer to the compiled LaTeX source (`readytogo.tex`)
of Mustafa Topkara and A. Muhammed Uludağ, *"Equivariant Modular Functions and Quantizations of
Continued Fractions"*, `arXiv:2509.06036v1` (2025). Each item is accompanied in the Lean 4
formalization (inside `namespace Papers.arxiv_2509_06036`) by a compiling disproof on the paper's
canonical carriers together with a sharp amended statement.

---

### 1. Section 2 (line 180): `{U, T}` presentation of `PGL(2, ℤ)`

- **Source statement**: In Section 2 (line 180), `PGL(2, ℤ)` is written with generators `U` and `T`
  and relations `U² = (U T U⁻²)² = (U T U T⁻¹)³ = 1`.
- **Note**: In any group where `U² = 1`, one has `U⁻² = 1`, so `(U T U⁻²)² = (U T)²`. In
  `PGL(2, ℤ)`, `U T = V K` has infinite order (sending `x ↦ 1 / (1 + x)`), so
  `(U T U⁻²)² = (U T)² ≠ 1`. A complete set of defining relations for `PGL(2, ℤ)` on `{U, T}` is
  `U² = 1`, `(U T U T⁻¹)³ = L³ = 1`, `(U T U T⁻¹ U T)² = V² = 1`, and
  `(T U T⁻¹ U T)² = S² = 1`.
- **Lean 4 counterexample and formalization**: `ModularGroup.pglU_mul_pglT_sq_ne_one` in
  `Papers/arxiv-2509.06036/ModularPresentation.lean` proves `(U * T * U ^ (-2 : ℤ)) ^ 2 ≠ 1` in
  `PGL(2, ℤ)`.
- **Formalization**: `ModularGroup.pgl2zLiftUT` and
  `ModularGroup.existsUnique_monoidHom_pgl2z_of_U_T` in `Papers/arxiv-2509.06036/DyerJimm.lean`
  prove the universal property of `PGL(2, ℤ)` on `{U, T}` under `u² = 1`,
  `(u * t * u * t⁻¹)³ = 1`, `(u * t * u * t⁻¹ * u * t)² = 1`, and `(t * u * t⁻¹ * u * t)² = 1`.

---

### 2. Section 2, Theorem 2.1 (lines 230–280): Classification of `PSL(2, ℤ)` representations with `Ψ(𝒯) = 𝒯_q`

- **Source statement**: Theorem 2.1 in Section 2 (lines 230–280) asserts that
  there are exactly three representations `Ψ : PSL(2, ℤ) → PGL(2, ℂ(q))` sending `𝒯` to `𝒯_q`,
  namely `Ψ`, `Ψ^+`, and `Ψ^-`.
- **Note**: Solving the `PSL(2, ℤ)` defining relations `𝒮² = (𝒯 𝒮)³ = 1` with `Ψ(𝒯) = 𝒯_q`
  yields Case I (`A = D = 0`, producing `Ψ`) and Case II (`A = 1, D = -1`, `𝒮 = [[1, B], [C, -1]]`).
  In Case II, `(𝒯 𝒮)³ = 1` reduces to `u² - u + 1 + v = 0` where `u = q + C` and
  `v = C(q B - 1)`. The proof of Theorem 2.1 concludes `u² - u + 1 = 0` and `v = 0` (giving `Ψ^+`
  and `Ψ^-`), but `v ≠ 0` is also possible: taking `C = 1` and `B = -(q + 1)` gives
  `v = -(q² + q + 1) ≠ 0` and `𝒮' = [[1, -(q + 1)], [1, -1]]`, which satisfies
  `(𝒮')² = (𝒯_q 𝒮')³ = 1` and defines a fourth representation distinct from `Ψ`, `Ψ^+`, and `Ψ^-`.
- **Lean 4 counterexample and formalization**: `ModularGroup.mgoConjTPSLRep` and
  `ModularGroup.mgoConjTPSLRep_ne_three` in
  `Papers/arxiv-2509.06036/RepresentationClassification.lean` construct this representation and
  prove it is distinct from `mgoPSLRep`, `conjPSLRepPlus`, and `conjPSLRepMinus`.
- **Formalization**: `ModularGroup.pslT_eq_quantT_iff` characterizes all `PSL(2, ℤ)`
  representations with `Ψ(𝒯) = 𝒯_q`, and
  `ModularGroup.eq_mgoPSLRep_or_conjPSLRep_of_pslT_eq_quantT_of_upperRight_eq_inv` proves that
  adding the Case-II condition `RatFunc.X * B - 1 = 0` (`q B - 1 = 0`, forcing `v = 0`) singles out
  `Ψ`, `Ψ^+`, and `Ψ^-` uniquely.

---

### 3. Section 2 (lines 620–628 & Table 1, lines 719–725): Sign and exponent in the displayed matrix for `U^±`

- **Source statement**: Lines 620–628 (and Table 1, lines 719–725) display `𝒰^± = Ψ^±(U)` with
  bottom-left `(2, 1)`-entry `q² ω² - q` (with `+` and `-` both printed with `ω²` and `-q`).
- **Note**: In `PGL(2, ℂ(q))`, `𝒰^±` must satisfy `(𝒰^±)² = 1`, `𝒰^± 𝒯_q 𝒰^± = 𝒯_q⁻¹`, and
  `𝒰^± 𝒮_q^± 𝒰^± = (𝒮_q^±)⁻¹`. With `(2, 1)`-entry `q² ω² - q`, `(𝒰^+)² ≠ 1` and
  `𝒰^+ 𝒯_q 𝒰^+ ≠ 𝒯_q⁻¹`. The consistent `(2, 1)`-entry is `q² ω^{±2} + q`.
- **Lean 4 counterexample and formalization**: `ModularGroup.quantUPlus_ne_mkFinTwo_sub` in
  `Papers/arxiv-2509.06036/QuantizationRepresentations.lean` proves that `quantUPlus` is distinct
  from the projective class of `[[q - ω, ω + 1], [q² ω² - q, -q + ω]]`.
- **Formalization**: `ModularGroup.quantUPlus_def` and `ModularGroup.quantUMinus_def` define `𝒰^±`
  with `(2, 1)`-entry `q² ω^{±2} + q`, and `ModularGroup.conjPGLRepPlus` /
  `ModularGroup.conjPGLRepMinus` verify the full `PGL(2, ℤ)` relations.

---

### 4. Section 2, Table 1 (lines 652–761): Projective determinants of `V` and `V^±`

- **Source statement**: Table 1 (lines 726–740) lists projective determinants
  `pdet(𝒱) = -q² + q - 1` and `pdet(𝒱^±) = q² - q + 1` in `ℂ(q)ˣ / (ℂ(q)ˣ)²`.
- **Note**: Because `𝒱 = 𝒰 𝒮` and `𝒱^± = 𝒰^± 𝒮^±` satisfy `pdet(𝒮) = pdet(𝒮^±) = [q]`,
  `pdet(𝒰) = [-q² + q - 1]`, and `pdet(𝒰^±) = [q² - q + 1]` in `ℂ(q)ˣ / (ℂ(q)ˣ)²`, one has
  `pdet(𝒱) = [q] · [-q² + q - 1]` and `pdet(𝒱^±) = [q] · [q² - q + 1]`, which differ from
  `[-q² + q - 1]` and `[q² - q + 1]` by the non-square class `[q]`.
- **Lean 4 counterexample and formalization**: `ModularGroup.detClass_quantV_ne_detClass_quantU` in
  `Papers/arxiv-2509.06036/RepresentationClassification.lean` proves `detClass quantV ≠ detClass quantU`
  in `RatFunc ℂˣ ⧸ (MonoidHom.range (powMonoidHom 2))`.
- **Formalization**: `ModularGroup.detClass_quantV`, `ModularGroup.detClass_quantVPlus`, and
  `ModularGroup.detClass_quantVMinus` establish the exact projective determinant classes in
  `ℂ(q)ˣ / (ℂ(q)ˣ)²`.

---

### 5. Section 2, Remark (line 648): Exceptional parameters preventing `PGL(2, ℤ)` extension

- **Source statement**: The remark following Table 1 (line 648) notes that the `PGL(2, ℤ)`
  extensions fail when `q` is specialized to `0` or `±ω`.
- **Note**: For `r = -ω`, `r² - r + 1 = ω² + ω + 1 = 2ω ≠ 0`, so `Ψ_{-ω}` and `Ψ_{-ω}^±` do
  extend to `PGL(2, ℤ)`. The obstruction in the denominators of `U` and `U^±` is `r² - r + 1 = 0`,
  whose roots are the primitive sixth roots of unity `r = ω` and `r = ω⁻¹` (`ω̄ = -ω²`).
- **Lean 4 counterexample and formalization**: `ModularGroup.neg_sixthRootOmega_sq_sub_add_one_ne_zero` in
  `Papers/arxiv-2509.06036/Specializations.lean` proves `(-ω)² - (-ω) + 1 ≠ 0` (so the `PGL(2, ℤ)`
  specializations exist at `r = -ω`).
- **Formalization**: `ModularGroup.not_exists_pgl2z_extension_mgoSpecPSLRep`,
  `ModularGroup.not_exists_pgl2z_extension_conjSpecPSLRepPlus`, and
  `ModularGroup.not_exists_pgl2z_extension_conjSpecPSLRepMinus` prove that no `PGL(2, ℤ)` extension
  exists precisely when `r ∈ {ω, ω⁻¹}` (`r² - r + 1 = 0`).

---

### 6. Section 4 (line 1218): Finiteness of `PSL₂(ℤ, q = exp(2πi / k))` for `k < 6`

- **Source statement**: Line 1218 states that `PSL₂(ℤ, q = exp(2πi / k))` is finite for `k < 6`,
  and solvable when `k = 6`.
- **Note**: For `k = 1` (`q = 1`), `PSL₂(ℤ, q = 1)` is isomorphic to `PSL(2, ℤ)` and hence
  infinite (the implicit lower bound `k ≥ 2` is omitted in line 1218). For `2 ≤ k ≤ 5`
  (`k ∈ {2, 3, 4, 5}`), `Ψ_r(𝒮)² = 1`, `Ψ_r(𝒯)^k = 1`, and `Ψ_r(𝒯 𝒮)³ = 1`, so
  `PSL₂(ℤ, q = exp(2πi / k))` is a quotient of the finite spherical triangle group
  `Δ(2, 3, k) ∈ {S₃, A₄, S₄, A₅}` (of orders `6, 12, 24, 60`) and is indeed finite.
- **Lean 4 counterexample and formalization**: `ModularGroup.mgoSpecPSLImageOneEquiv` in
  `Papers/arxiv-2509.06036/Specializations.lean` proves `PSL₂(ℤ, q = 1) ≃* PSL(2, ℤ)`, which is
  infinite.
- **Formalization**: `ModularGroup.finite_mgoSpecPSLImage_exp_two_pi_mul_I_div` in
  `Papers/arxiv-2509.06036/SpecializationKernels.lean` proves finiteness for all `2 ≤ k ≤ 5`, and
  `ModularGroup.isSolvable_mgoSpecPSLImage_sixthRootOmega` proves solvability at `k = 6`.

---

### 7. Section 5.1, Proof of Theorem 5.2 (line 1402): Matrix for `A := T S T S T⁻¹`

- **Source statement**: Line 1402 writes `A := T S T S T⁻¹ = [[-1, 2], [-2, 3]]` in `PSL(2, ℤ)`.
- **Note**: Direct matrix multiplication gives `T S T S T⁻¹ = [[0, 1], [-1, 2]]` (which
  satisfies `A(1) = 1` and `A(x) = x / (-x + 2)`), whereas `[[-1, 2], [-2, 3]]` is `A²`.
- **Lean 4 counterexample and formalization**: `ModularGroup.pslStabOneGen_ne_mk_sq` in
  `Papers/arxiv-2509.06036/DyerJimm.lean` proves `pslStabOneGen ≠ mkFinTwo (-1) 2 (-2) 3`.
- **Formalization**: `ModularGroup.pslStabOneGen_def`, `ModularGroup.dyerPSLRep_pslStabOneGen`, and
  `ModularGroup.dyerPSLRep_pslStabOneGen_sq` establish the exact matrices for `A` and `A²` and
  their images under the Dyer outer automorphism.

---

### 8. Section 5.1, Theorem 5.3 Parts 2 & 3 (lines 1478–1484, 1501–1507): Conjugating matrices for `Ψ_r^±`

- **Source statement**: Parts 2 and 3 of Theorem 5.3 display four fractional linear transformations
  `M(x) = (x - ω^{±1}) / ((1 + φ̄ ω^{±1}) x - ...)` (and with `φ`) conjugating `Ψ_r^±(g)` to
  `α(g)` at `r ∈ {-φ², -φ̄²}` and intertwining `J_♯` and `J_♭`.
- **Note**: None of the four displayed matrices conjugates `U_r^±` to `U` (the involution
  generator of `PGL(2, ℤ)`), and when corrected so that `M U_r^± M⁻¹ = U` and `M T_r M⁻¹ = T`, the
  conjugators map the `J_♯` fixed-point set to `J_♭` and vice versa (interchanging `♯` and `♭`
  relative to the `Ψ_r` case in Part 1).
- **Lean 4 counterexample and formalization**: `ModularGroup.paperErratumConjPlusSharp_not_conj_specUPlus`,
  `ModularGroup.paperErratumConjPlusFlat_not_conj_specUPlus`,
  `ModularGroup.paperErratumConjMinusSharp_not_conj_specUMinus`, and
  `ModularGroup.paperErratumConjMinusFlat_not_conj_specUMinus` in
  `Papers/arxiv-2509.06036/GoldenSpecializations.lean` prove that none of the four displayed
  matrices conjugates `U_r^±` to `U`.
- **Formalization**: `ModularGroup.conj_conjSpecPGLRepPlus_eq_dyerPGLRep_generators_iff`,
  `ModularGroup.conj_conjSpecPGLRepMinus_eq_dyerPGLRep_generators_iff`, and
  `ModularGroup.goldenConjSharp_mul_specNPlus_smul_eq_jimmFlatComplex` (with its `Flat` and
  `Minus` counterparts) characterize all valid conjugators and establish the exact intertwining
  identities.

---

### 9. Section 5.1 (lines 1601–1605): Generators of `Ψ_{-φ²}(Γ)`

- **Source statement**: Lines 1601–1605 list `[[1, -1], [0, 1]]` among the generators of
  `Ψ_{-φ²}(Γ) ⊂ PSL(2, ℝ)`.
- **Note**: In `PSL(2, ℝ)`, `[[1, -1], [0, 1]]` is parabolic (trace squared `4`), whereas
  `Ψ_{-φ²}(Γ)` is generated by `Ψ_{-φ²}(L) = [[1, -1], [1, 0]]` and
  `Ψ_{-φ²}(S L S) = [[0, φ⁻²], [-φ², 1]]`, and `[[1, -1], [0, 1]]` does not lie in the image
  `Ψ_{-φ²}(PSL(2, ℤ))`.
- **Lean 4 counterexample and formalization**: `ModularGroup.mkFinTwo_one_neg_one_zero_one_notMem_range_mgoSpecPSLRepReal` in
  `Papers/arxiv-2509.06036/GoldenSpecializations.lean` proves that the projective class of
  `[[1, -1], [0, 1]]` is not in `(mgoSpecPSLRepReal (-φ²) _).range`.
- **Formalization**: `ModularGroup.map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhi_sq` and
  `ModularGroup.map_dyerSubgroup_mgoSpecPSLRepReal_neg_goldenPhiConj_sq` establish the exact
  `SL(2, ℝ)` generators of `Ψ_r(Γ)` at `r = -φ²` and `r = -φ̄²`.

## Source & Attribution

- **Title**: Equivariant Modular Functions and Quantizations of Continued Fractions
- **Authors**: Mustafa Topkara, A. Muhammed Uludağ
- **Copyright**: Copyright © 2025 Mustafa Topkara and A. Muhammed Uludağ, retained under the
  Creative Commons Attribution 4.0 International License.
- **Source**: `arXiv:2509.06036v1` (submitted 2025-09-07), `https://arxiv.org/abs/2509.06036`
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  `https://creativecommons.org/licenses/by/4.0/` (legal code:
  `https://creativecommons.org/licenses/by/4.0/legalcode`)
- **Disclaimer of Warranties**: Provided without warranties in accordance with Section 5 of the
  Creative Commons Attribution 4.0 International License.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv-2509.06036.lean`,
  `Papers/arxiv-2509.06036/*.lean`, `Papers/arxiv-2509.06036/README.md`, and
  `## Formalization Notes`) is an AI-generated adapted work translating and formalizing
  the mathematical definitions, propositions, theorems, and proofs of the preprint into Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

Every declaration in `Papers/arxiv-2509.06036/` is isolated inside `namespace Papers.arxiv_2509_06036`
and re-exported by `Papers/arxiv-2509.06036.lean`. The formalization covers the entire compiled
mathematical text of `readytogo.tex` (`arXiv:2509.06036v1`, Sections
1–5), excluding only Figure 1 (an illustrative plot of the involution `J_♯` on `[0, 1]` that is
not needed for any proof). Nine source statement discrepancies identified during formalization are
both shown not to hold as stated via counterexample on the paper's canonical carriers and proved in sharp
amended form; see `## Formalization Notes`.

### Module Map

- **`Papers/arxiv-2509.06036/EquivariantPair.lean`**:
  Section 1.1 & Section 3, Lemma 3.1 (lines 1028–1033). Defines equivariant
  pairs (`MulAction.IsEquivariantPair`), the induced equivariant map
  (`MulAction.inducedEquivariantMap`), and the bijection between equivariant maps and fixed points
  (`MulAction.equivariantMapEquivFixedPoint`).
- **`Papers/arxiv-2509.06036/CyclotomicGolden.lean`**:
  Algebraic infrastructure for the primitive sixth root of unity `ω = exp(iπ / 3)`
  (`Complex.sixthRootOmega`), the Eisenstein ring `ℤ[ω]` (`Complex.eisensteinSubring`),
  non-squareness of `q² - q + 1` in `ℂ(q)` (`RatFunc.not_isSquare_X_sq_sub_X_add_one`), the
  golden ratio `φ` and conjugate `φ̄` (`Real.goldenPhi`, `Real.goldenPhiConj`), and `2 × 2`
  projective matrix constructors and trace-squared-over-determinant invariants
  (`Matrix.ProjGenLinGroup.mkFinTwo`, `traceSqDivDet`).
- **`Papers/arxiv-2509.06036/ModularPresentation.lean`**:
  Generators, presentations, Möbius actions on `ℙ¹(K)`, and point stabilizers of `PSL(2, ℤ)` and
  `PGL(2, ℤ)` (`pslS`, `pslT`, `pslL`, `pglU`, `pglV`, `pglK`), the Dyer outer automorphism `α`
  (`dyerAut`), its index-2 fixed subgroup `Γ` (`dyerSubgroup`), and the jimm action on positive
  rationals (`jimmPosRat`).
- **`Papers/arxiv-2509.06036/DyerJimm.lean`**:
  Repaired `{U, T}` presentation and universal property of `PGL(2, ℤ)` (`pgl2zLiftUT`),
  Section 5.1, Eqs. (9)–(11) (lines 1334–1381), and Theorem 5.2 (lines 1383–1390) constructing
  `J_♯` and
  `J_♭` on `ℝ \ ℚ` and `ℂ` (`jimmSharpReal`, `jimmFlatReal`, `jimmSharpComplex`,
  `jimmFlatComplex`), proving the `α`-equivariance functional equations, preservation of quadratic
  irrationality, and golden-ratio orbit evaluation.
- **`Papers/arxiv-2509.06036/QuantizationAlgebra.lean`**:
  Parametric `PGL(2, F)` matrices (`ModularGroup.QuantAux`) over an arbitrary field `F` with
  `q ≠ 0` and `q² - q + 1 ≠ 0` and verification of the `PSL(2, ℤ)` and `PGL(2, ℤ)` relations.
- **`Papers/arxiv-2509.06036/QuantizationRepresentations.lean`**:
  Section 2 quantized representations `Ψ`, `Ψ^+`, and `Ψ^-` of `PSL(2, ℤ)` and `PGL(2, ℤ)` over
  `ℂ(q)`, `ℚ(q)`, and `ℤ[q, q⁻¹]` (`mgoPSLRep`, `mgoPGLRep`, `mgoPSLRepRat`, `mgoPGLRepRat`,
  `mgoPSLRepLaurent`, `conjPSLRepPlus/Minus`, `conjPGLRepPlus/Minus`), explicit conjugating
  matrices `N^±` (`conjNPlus`, `conjNMinus`), and disproof of the `𝒰^±` sign typo.
- **`Papers/arxiv-2509.06036/QuantizationSpecializations.lean`**:
  Complex (`r ≠ 0`, `r² - r + 1 ≠ 0`) and real (`r ≠ 0`) specializations of `Ψ`, `Ψ^+`, and `Ψ^-`
  (`mgoSpecPSLRep`, `mgoSpecPGLRep`, `conjSpecPSLRepPlus/Minus`, `conjSpecPGLRepPlus/Minus`,
  `mgoSpecPSLRepReal`).
- **`Papers/arxiv-2509.06036/RationalQuantizations.lean`**:
  Section 1.2 & Section 3, Propositions 3.2 and 3.3 (lines 1038–1040 and 1110–1112): generator
  characterizations of equivariance, `PGL(2, ℤ)` fixed-point obstructions at
  `∞`, existence and uniqueness of the `q`-deformed continued fraction maps `ℚ_♯`, `ℚ_♭`,
  `ℚ_♯^±`, and `ℚ_♭^±` (`mgoQuantSharp/Flat`, `conjQuantPlusSharp/Flat`,
  `conjQuantMinusSharp/Flat`), `ℙ¹(ℤ[q])` polynomial integrality, and complex specializations.
- **`Papers/arxiv-2509.06036/RepresentationClassification.lean`**:
  Section 2, Theorem 2.1 (lines 230–280), Table 1 (lines 652–761), and Proposition 2.2
  (lines 869–885): full parameterization of `PSL(2, ℤ)` representations with
  `Ψ(𝒯) = 𝒯_q`, counterexample `mgoConjTPSLRep`, unique `PGL(2, ℤ)` extension, projective
  determinant classes in `ℂ(q)ˣ / (ℂ(q)ˣ)²`, image subgroups `PSL₂(ℤ, q)` and `PGL₂(ℤ, q)`, and
  injectivity of `Ψ`, `Ψ^+`, and `Ψ^-`.
- **`Papers/arxiv-2509.06036/GoldenSpecializations.lean`**:
  Section 5.1, Theorem 5.3 (lines 1448–1514) Parts 1, 2, and 3: conjugators between `Ψ_r` / `Ψ_r^±` and
  the Dyer outer automorphism `α` at `r ∈ {-φ², -φ̄²}`, disproof of the four displayed matrices
  for `Ψ_r^±` and sharp repaired conjugators intertwining `J_♯` and `J_♭`, the exact sequence
  `1 → Ψ_r(Γ) → Ψ_r(PSL(2, ℤ)) → ℤˣ → 1`, explicit `SL(2, ℝ)` generators of `Ψ_r(Γ)`, and
  disproof of `[[1, -1], [0, 1]] ∈ Ψ_{-φ²}(PSL(2, ℤ))`.
- **`Papers/arxiv-2509.06036/Specializations.lean`**:
  Section 2 Remark (lines 646–649), `r = 1` specialization isomorphisms (`MulEquiv`), specialized
  image subgroups `PSL₂(ℤ, q = r)` and `PGL₂(ℤ, q = r)`, surjective specialization homomorphisms
  from `PSL₂(ℤ, q)`, and Section 4 Proposition (lines 1191–1198) proving injectivity of `Ψ_r` and
  `Ψ_r^±` when `r` is transcendental over `ℚ`.
- **`Papers/arxiv-2509.06036/SpecializationKernels.lean`**:
  Section 4, Proposition 4.2 (lines 1205–1209) characterizing `T_r^m = 1` via
  roots of unity, `PSL₂(ℤ, q = -1) ≃* S₃`, finiteness of `PSL₂(ℤ, q = exp(2πi / k))` for
  `2 ≤ k ≤ 5` (via explicit coset closures of the spherical triangle groups `Δ(2, 3, k)`), and
  solvability at `k = 6` (via the normal abelian translation subgroup of `Δ(2, 3, 6)`).
- **`Papers/arxiv-2509.06036/SpecializationExamples.lean`**:
  Section 4 Examples 1 and 2 (lines 1224–1280) constructing non-cyclotomic unit-circle and
  palindromic specializations where `Ψ_r` has non-trivial kernel yet infinite image
  (`PSL₂(ℤ, q = r)` is infinite whenever `r` is not a root of unity).
