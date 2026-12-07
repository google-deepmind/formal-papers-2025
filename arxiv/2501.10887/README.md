# `arxiv-2501.10887` — Computational Methods for Biderivations of 4-Dimensional Nilpotent Complex Leibniz Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` `sorry`,
`0` custom axioms, `0` megatheorems) in Lean 4 (`v4.36.0`, `module` system) of:

> Ahmed Zahari Abdou and Bouzid Mosbahi,
> *Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz algebras*
> (`arXiv:2501.10887`, math.RA, 2025).

## Source & Attribution

- **Title**: *Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz algebras*
- **Author(s)**: Ahmed Zahari Abdou, Bouzid Mosbahi
- **Copyright**: Copyright © 2025 Ahmed Zahari Abdou, Bouzid Mosbahi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.10887 (`arXiv:2501.10887v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope & Overview

This formalization covers all definitions, algebraic structures, linear-system characterizations,
basis-computation proofs, classification tables, and dimension-range corollaries in
`main.tex` (`arXiv:2501.10887`), strictly inside
`namespace Papers.arxiv_2501_10887` on top of canonical shared `Mathlib` and `PaperLib`
carriers (`RightLeibnizRing`, `RightLeibnizAlgebra`, `RightLeibnizHom`, `RightLeibnizEquiv`,
`RightLeibnizDerivation`, `RightLeibnizRightSlotAntiDerivation`,
`RightLeibnizLeftCompatBiderivation`, and `LinearMap.BilinLie`).

- **Definitions & algebraic structures**: Lie and right Leibniz algebras, homomorphisms,
  nilpotency, derivations, antiderivations, biderivations (with their right Leibniz algebra
  structure and isomorphism functoriality), inner biderivations on Lie algebras, and all 21
  listed 4-dimensional non-Lie nilpotent families `L₁`–`L₂₁`.
- **Linear-system algorithms**: Exact basis matrix equations `derEq`, `antiDerEq`, and `compatEq`
  with kernel equivalences, rank-nullity dimension formulas, and explicit parametric linear
  equivalences for every family `L₁`–`L₂₁` across Tables 1, 2, and 3 (including the omitted
  parameter branches at `L₄(1)`, `L₁₃(1)`, `L₁₄(±i)`, `L₁₄(0)`, and `L₂₀(-1)`).
- **Truthful scope & repaired statements**: The source classification theorem lists only the 21
  non-Lie families `L₁`–`L₂₁` and omits 4-dimensional nilpotent Lie algebras, split non-Lie
  algebras, and at least one indecomposable non-Lie algebra (`AbelianFour`, `SplitFour`,
  `IndecompOmittedFour`), while several printed matrix entries, dimensions, inner-biderivation
  claims, and Corollary 5.1 dimension bounds contain discrepancies against the right Leibniz
  axioms. All exact values, sharp repaired dimension ranges (`[3, 7]` for `Der`, `[3, 9]` for
  `AntiDer`, `[3, 12]` for `BiDer` on `L₁`–`L₂₁`), and compiling counterexamples are proved under
  standard Lean axioms and documented in [Formalization Notes](#formalization-notes).

---

## Module Map (`Papers/arxiv_2501_10887.lean` + 17 Leaf Modules)

| Module | Scope & Key Declarations |
| :--- | :--- |
| `Papers/arxiv_2501_10887.lean` | Public re-export umbrella for `Papers.arxiv_2501_10887`. |
| `Algebras.lean` | Canonical 4D carrier `Alg4`, coordinate basis `basis4`, structure constants `gamma1`–`gamma21` and `gammaAbelian`, `RightLeibnizAlgebra` instances, nilpotency classes, and non-Lie witnesses (`L1`–`L21`, `AbelianFour`). |
| `SystemAlgorithm.lean` | Matrix builders (`row4`, `mat4`, `linMat4`), linear equations (`derEq`, `antiDerEq`, `compatEq`), rank-nullity dimension formulas (`finrank_*_alg4`), Lie inner biderivation homomorphism (`innerBiderivationHomOfLie`), and `L₁` equation/inner-biderivation counterexamples. |
| `DerivationsPart1.lean` | Explicit `derivEquivL1`–`derivEquivL5`, `*_toMatrix` (`L4(1)` split), and exact `finrank_derivation_L1`–`L5`. |
| `DerivationsPart2.lean` | Explicit `derivEquivL6`–`derivEquivL11`, `*_toMatrix`, and exact `finrank_derivation_L6`–`L11`. |
| `DerivationsPart3.lean` | Explicit `derivEquivL12`–`derivEquivL16`, `*_toMatrix` (`L13(1)` and `L14` splits), and exact `finrank_derivation_L12`–`L16`. |
| `DerivationsPart4.lean` | Explicit `derivEquivL17`–`derivEquivL21`, `*_toMatrix`, and exact `finrank_derivation_L17`–`L21`. |
| `Derivations.lean` | `L₁` basis checks (`L1_deriv_e1_e1`–`e3_e1`), Table 1 counterexamples, and re-exports of `DerivationsPart1`–`4`. |
| `AntiDerivationsPart1.lean` | Explicit `antiDerivEquivL1`–`antiDerivEquivL8` and exact `finrank_antiDerivation_L1`–`L8`. |
| `AntiDerivationsPart2.lean` | Explicit `antiDerivEquivL9`–`antiDerivEquivL16` and exact `finrank_antiDerivation_L9`–`L16`. |
| `AntiDerivationsPart3.lean` | Explicit `antiDerivEquivL17`–`antiDerivEquivL21` and exact `finrank_antiDerivation_L17`–`L21`. |
| `AntiDerivations.lean` | `L₁` basis checks (`L1_antiDeriv_e1_e1`–`e3_e1`), Table 2 counterexamples, and re-exports of `AntiDerivationsPart1`–`3`. |
| `BiderivationsPart1.lean` | Explicit `biderivEquivL1`–`biderivEquivL8`, `_toMatrix_{fst,snd}`, and exact `finrank_biderivation_L1`–`L8` (`3, 5, 6, 5, 7, 5, 7, 6`). |
| `BiderivationsPart2.lean` | Explicit `biderivEquivL9`–`biderivEquivL12`, `biderivEquivL13{NeOne,One}`, and exact `finrank_biderivation_L9`–`L13` (`6, 6, 8, 8`, and `8`/`12` for `L13`). |
| `BiderivationsPart3.lean` | Explicit `biderivEquivL14{NeSqNegOne,SqNegOne}`, `biderivEquivL15`–`L17`, and exact `finrank_biderivation_L14`–`L17` (`7`/`9` for `L14`, and `7, 7, 10`). |
| `BiderivationsPart4.lean` | Explicit `biderivEquivL18`, `biderivEquivL19`, `biderivEquivL20{NeNegOne,NegOne}`, `biderivEquivL21`, and exact `finrank_biderivation_L18`–`L21` (`11, 12`, `10`/`10` for `L20`, and `9`). |
| `OmittedAlgebras.lean` | Omitted 4D nilpotent algebras `AbelianFour` (`Der=16`, `AntiDer=16`, `BiDer=32`), `SplitFour` (`[e₁,e₁]=e₂`, `Der=10`, `AntiDer=10`, `BiDer=19`), and indecomposable `IndecompOmittedFour` (`[e₁,e₂]=e₄`, `[e₂,e₃]=e₄`, `indecomposable_indecompOmittedFour`, `Der=6`, `AntiDer=9`). |
| `Biderivations.lean` | `IsIsoToListedRepresentative`, `L₁` biderivation checks, Table 3 counterexamples/witnesses, sharp dimension bounds `[3, 7]`, `[3, 9]`, `[3, 12]`, extremal witnesses, and Corollary 5.1 counterexamples. |

---

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2501_10887` / Upstream) |
| :--- | :--- |
| Sec. 2 Def. (Lie algebra, lines 144–151) | `LieRing`, `LieAlgebra ℂ`, `RightLeibnizAlgebra.isLieAlgebra_of_lieRing` |
| Sec. 2 Def. (Leibniz algebra, lines 153–162) | `RightLeibnizRing`, `RightLeibnizAlgebra`, `LinearMap.IsRightLeibnizBilin` |
| Sec. 2 Def. (`\ref{d1}`, morphisms, lines 164–166) | `RightLeibnizHom`, `RightLeibnizEquiv` |
| Sec. 2 Def. (nilpotent Leibniz algebra, lines 168–170) | `RightLeibnizAlgebra.lowerCentralSeries`, `RightLeibnizAlgebra.IsNilpotent`, `RightLeibnizAlgebra.nilpotencyClass` |
| Sec. 2 Def. (derivations & Lie bracket, lines 172–179) | `RightLeibnizDerivation`, `RightLeibnizDerivation.instLieAlgebra` |
| Sec. 2 Def. (`\ref{d2}`, antiderivations, lines 182–188) | `RightLeibnizRightSlotAntiDerivation` |
| Sec. 2 Def. (`\ref{B1}`, biderivations & bracket, lines 190–198) | `RightLeibnizLeftCompatBiderivation`, `RightLeibnizLeftCompatBiderivation.instRightLeibnizAlgebra` |
| Sec. 2 Def. (`\ref{B1}`, inner biderivations, lines 199–208) | `innerBiderivationHomOfLie`, `not_isDerivation_leftMul_L1`, `not_exists_biderivation_toDeriv_eq_rightMul_L1` |
| Sec. 2 Thm. (classification `L₁`–`L₂₁`, lines 211–325) | `L1`–`L21`, `isNilpotent_L1`–`L21`, `nilpotencyClass_L1`–`L21`, `IsIsoToListedRepresentative`, `not_isIsoToListedRepresentative_*` |
| Sec. 3 Algorithm (structure constants & derivation system, lines 329–352) | `RightLeibnizAlgebra.structureConstant`, `derEq`, `mem_derivationSubmodule_alg4_iff`, `finrank_derivation_alg4` |
| Sec. 3 Table 1 & `L₁` proof (lines 355–595) | `derivEquivL1`–`L21`, `finrank_derivation_L1`–`L21`, `L1_deriv_e1_e1`–`e3_e1`, `table1_*` |
| Sec. 4 Algorithm (antiderivation system, lines 597–620) | `antiDerEq`, `mem_antiDerivationSubmodule_alg4_iff`, `finrank_antiDerivation_alg4`, `section4_paper_eq_mismatch_L1` |
| Sec. 4 Table 2 & `L₁` proof (lines 623–855) | `antiDerivEquivL1`–`L21`, `finrank_antiDerivation_L1`–`L21`, `L1_antiDeriv_e1_e1`–`e3_e1`, `table2_*` |
| Sec. 5 Algorithm (biderivation system, lines 857–883) | `compatEq`, `biderivation_compat_alg4_iff`, `finrank_biderivation_alg4`, `section5_paper_eq_mismatch_L1` |
| Sec. 5 Table 3 & `L₁` proof (lines 886–1301) | `biderivEquivL1`–`L21`, `finrank_biderivation_L1`–`L21`, `L1_bideriv_e1_e1`–`e3_e1`, `table3_*`, `paperInner*` |
| Sec. 5 Cor. (dimension bounds, lines 1304–1310) | `finrank_*_mem_Icc_of_isIsoToListedRepresentative`, `listedRepresentative_dimension_extrema`, `corollary_*_counterexample_*` |

---

## Verification

All declarations across `PaperLib.Algebra.NonAssociative.Leibniz.{Biderivation,LeftCompatBiderivation,StructureConstants}`
and `Papers.arxiv_2501_10887` compile cleanly under standard Lean axioms (`[propext,
Classical.choice, Quot.sound]`), pass `lake exe runLinter`, `lake exe module-system`, and static
hygiene checks with zero warnings, errors, or `sorry`.

## Formalization Notes

Source file: `main.tex` (Ahmed Zahari Abdou & Bouzid Mosbahi,
*Computational Methods for Biderivations of 4-dimensional nilpotent complex leibniz algebras*,
`arXiv:2501.10887`, math.RA, 2025).

During the formalization of `arXiv:2501.10887` under standard Lean axioms, a number of statement
discrepancies, omitted parameter branches, and index/sign typos were identified between the
compiled source preprint and the defining right Leibniz algebra axioms. Each discrepancy is
documented below alongside its compiling Lean counterexample and sharp repaired statement inside
`namespace Papers.arxiv_2501_10887`.

---

### 1. Section 2 Classification Scope (`main.tex:211–325`)

1. **Source location**: Section 2, Theorem (`main.tex:211–325`).
2. **Discrepancy**: The theorem states that every 4-dimensional nilpotent complex Leibniz algebra is
   isomorphic to one of the 21 families `L₁`–`L₂₁`. Every algebra in `L₁`–`L₂₁` is non-Lie
   (`exists_lie_self_ne_zero_L1`–`L21` in `Algebras.lean`), so the list omits:
   - all 4-dimensional nilpotent complex Lie algebras (such as the 4-dimensional abelian algebra
     `AbelianFour`);
   - decomposable/split 4-dimensional nilpotent non-Lie right Leibniz algebras (such as `SplitFour`
     with `⁅e₁, e₁⁆ = e₂`, isomorphic to `W(ℂ) ⊕ ℂ²` of nilpotency class `2`); and
   - at least one indecomposable 4-dimensional nilpotent non-Lie right Leibniz algebra of class `2`,
     namely `IndecompOmittedFour` (`⁅e₁, e₂⁆ = e₄`, `⁅e₂, e₃⁆ = e₄`).

   Minor presentation notes in Section 2: `main.tex:222` prints `\rrbracket e_3,e_1\rrbracket = e_4`
   in `L₂`; `main.tex:232` prints `\llbracket e_2,e_1\llbracket = e_3` in `L₄(α)`; and `L₂₀(α)`
   specifies `α ∈ ℂ \ {1}` (enforced directly via `hα : α ≠ 1` in `gamma20`, `L20`,
   `gamma20_apply`, and all `L₂₀(α)` theorems).
3. **Compiling Lean counterexamples (`Biderivations.lean`, `OmittedAlgebras.lean`)**:
   - `not_isIsoToListedRepresentative_abelianFour` (with `isAbelian_abelianFour`,
     `isNilpotent_abelianFour`, `nilpotencyClass_abelianFour = 1`).
   - `not_isIsoToListedRepresentative_splitFour` (with `exists_lie_self_ne_zero_splitFour`,
     `isNilpotent_splitFour`, `nilpotencyClass_splitFour = 2`).
   - `not_isIsoToListedRepresentative_indecompOmittedFour` (with `isNilpotent_indecompOmittedFour`,
     `nilpotencyClass_indecompOmittedFour = 2`, and `indecomposable_indecompOmittedFour` proving
     that `IndecompOmittedFour` admits no nontrivial direct-sum decomposition into two-sided
     ideals).
4. **Sharp repaired framing**: All 21 listed families are packaged as `IsIsoToListedRepresentative`,
   under which all classification-level bounds are sharply proved.

---

### 2. Section 2 & Section 5 Inner Biderivations (`main.tex:199–208, 1282–1299`)

1. **Source location**: Section 2, Definition `\ref{B1}` (`main.tex:199–208`), and Section 5 proof
   (`main.tex:1282–1299`).
2. **Discrepancy**: The source states that for any right Leibniz algebra `L`, `x ↦ (-ad_x, Ad_x)`
   defines a Leibniz algebra morphism `L → BiDer(L)`, and prints an explicit `(a₁, a₂)` matrix pair
   as the inner biderivations of `L₁` (`main.tex:1284–1297`). On Lie algebras this construction
   indeed yields a right Leibniz homomorphism (`innerBiderivationHomOfLie`), whereas on non-Lie
   right Leibniz algebras such as `L₁`:
   - `RightLeibnizAlgebra.leftMul ℂ L1 e₁` is not a derivation (`⁅e₁, ⁅e₁, e₁⁆⁆ = 0 ≠ e₃`);
   - no nonzero multiple of `rightMul ℂ L1 e₁` is compatible with any multiple of
     `RightLeibnizAlgebra.leftMul ℂ L1 e₁` at `(e₂, e₁)`, and neither `rightMul ℂ L1 e₁` nor
     `-rightMul ℂ L1 e₁` can occur as `b.toDeriv` for any
     `b : RightLeibnizLeftCompatBiderivation ℂ L1`;
   - the printed matrix `paperInnerDerivL1` fails `derEq gamma1` at `(a₁, a₂) = (1, 0)` and `(0, 1)`,
     and `paperInnerAntiDerivL1` fails `antiDerEq gamma1` at `(1, 0)`.
3. **Compiling Lean counterexamples & repair (`SystemAlgorithm.lean`)**:
   - Counterexamples: `not_isDerivation_leftMul_L1`, `not_bideriv_compat_right_left_L1`,
     `not_exists_biderivation_toDeriv_eq_rightMul_L1`, `paperInnerDerivL1_not_derEq_one_zero`,
     `paperInnerDerivL1_not_derEq_zero_one`, and `paperInnerAntiDerivL1_not_antiDerEq`.
   - Sharp positive theorem on Lie algebras: `innerBiderivationHomOfLie`
     (`RightLeibnizHom R L (RightLeibnizLeftCompatBiderivation R L)` whenever `[LieRing L] [LieAlgebra R L]`).

---

### 3. Section 4 & Section 5 Matrix Equations (`main.tex:615, 880`)

1. **Source location**: Section 4 (`main.tex:615`) and Section 5 (`main.tex:880`).
2. **Discrepancy**:
   - Line `615` writes the right-hand side of the antiderivation equation as
     `∑_k (d_{ki} γ^t_{kj} - d_{kj} γ^t_{ik})` instead of `∑_k (d_{kj} γ^t_{ik} - d_{ki} γ^t_{jk})`.
   - Line `880` writes the compatibility equation as `∑_k γ^t_{ij} d_{ki} = ∑_k γ^t_{ij} D_{ki}`
     (dropping the summation index `k` from `γ^t_{kj}`), which compares traces `∑_k d_{ki}` and
     `∑_k D_{ki}` instead of `[d(e_i), e_j] = [D(e_i), e_j]`.
3. **Compiling Lean counterexamples & repair (`SystemAlgorithm.lean`)**:
   - `section4_paper_eq_mismatch_L1` and `section5_paper_eq_mismatch_L1`.
   - Exact characterizations: `antiDerEq`, `compatEq`, `mem_antiDerivationSubmodule_alg4_iff`, and
     `biderivation_compat_alg4_iff`.

---

### 4. Table 1 — Derivations (`main.tex:364–558`)

Nine entries in Table 1 differ from the derivation space `Der(Lₘ)` (`derEq`):

1. **`L₁` (`main.tex:369`)**: Table 1 prints `(4, 2) = d₄₁` instead of `d₃₁` (whereas line `569` of
   the Section 3 proof prints `d₃₁ e₄`). Refuted by `table1_L1_not_derEq`; repaired in
   `derivEquivL1`.
2. **`L₂` (`main.tex:376`)**: Row 3 is printed as `(d₃₁, d₃₁, d₃₁, 0)` instead of
   `(d₃₁, d₃₁ + d₂₁, d₂₁, 0)`. Refuted by `table1_L2_not_derEq`; repaired in `derivEquivL2`.
3. **`L₄(α)` (`main.tex:388–394`)**: Omits the parameter `α ∈ {0, 1}`; Table 1 (`dim = 3`) holds for
   `α ≠ 1` (`finrank_derivation_L4_ne_one`), whereas at `α = 1` the dimension is `4` with free
   parameters `(d₁₁, d₃₁, d₄₁, d₄₂)` and `d₂₁ = d₁₁`, `d₂₂ = 2d₁₁`, `d₃₂ = d₃₁`, `d₃₃ = 3d₁₁`,
   `d₄₃ = d₃₁ + d₁₁`, `d₄₄ = 4d₁₁` (all other entries `0`). Refuted by
   `table1_L4_one_finrank_ne_three`; repaired by `derivEquivL4NeOne` (`dim = 3`) and
   `derivEquivL4One` (`dim = 4`).
4. **`L₅` (`main.tex:401`)**: Entry `(4, 4)` is printed as `2d₁₁` instead of `3d₁₁`. Refuted by
   `table1_L5_not_derEq`; repaired in `derivEquivL5`.
5. **`L₇` (`main.tex:412–418`)**: Entry `(4, 2)` is printed as `d₄₁` with `dim = 5` instead of an
   independent free parameter `d₄₂` with `dim = 6`. Refuted by `table1_L7_finrank_ne_five` and
   `table1_L7_d42_witness`; repaired in `derivEquivL7` and `finrank_derivation_L7`.
6. **`L₈` (`main.tex:438`)**: Entry `(4, 3)` is printed as `d₃₁` instead of `d₃₂`. Refuted by
   `table1_L8_not_derEq`; repaired in `derivEquivL8`.
7. **`L₁₁` (`main.tex:460`)**: Row 2 is printed as `(0, 0, d₁₁, 0)` instead of `(0, d₁₁, 0, 0)`.
   Refuted by `table1_L11_not_derEq`; repaired in `derivEquivL11`.
8. **`L₁₃(α)` (`main.tex:473–479`)**: Omits the parameter `α ∈ ℂ`; Table 1 (`dim = 5`) holds for
   `α ≠ 1` (`finrank_derivation_L13_ne_one`), whereas at `α = 1` the dimension is `7` with free
   parameters `(d₁₁, d₁₂, d₂₁, d₃₁, d₃₂, d₄₁, d₄₂)` and `d₂₂ = d₁₁ + d₁₂ - d₂₁`,
   `d₃₃ = 2d₁₁ - d₂₁`, `d₃₄ = d₁₂`, `d₄₃ = d₂₁`, `d₄₄ = 2d₁₁ + d₁₂ - 2d₂₁` (all other entries
   `0`). Refuted by `table1_L13_one_finrank_ne_five`; repaired by `derivEquivL13NeOne` (`dim = 5`)
   and `derivEquivL13One` (`dim = 7`).
9. **`L₁₄(α)` (`main.tex:481–487`)**: Printed matrix omits skew-symmetry at `(2, 1) = -d₁₂` and
   sets `(4, 3) = 0`, failing `derEq (gamma14 α)` for all `α ∈ ℂ` (`table1_L14_not_derEq`); the
   true dimension is `5` for `α ≠ 0` (`table1_L14_ne_zero_finrank_ne_four`) and `7` for `α = 0`
   (`table1_L14_zero_finrank_ne_four`). Repaired in `derivEquivL14NeZero` and `derivEquivL14Zero`.

---

### 5. Table 2 — Antiderivations (`main.tex:623–854`)

Nine entries in Table 2 differ from `AntiDer(Lₘ)` (`antiDerEq`), and the accompanying `L₁` proof
text has typographical slips:

1. **`L₂` (`main.tex:645`)**: Row 3 prints `(d₃₁, D₃₁, 0, 0)` (coupling `(3, 2)` to `(3, 1)`),
   whereas `(3, 2) = D₃₂` is an independent free parameter (giving `(D₂₁, D₃₁, D₃₂, D₄₁, D₄₂)`
   of dimension `5`). Refuted by `table2_L2_entry32_independent`; repaired in `antiDerivEquivL2`
   (`dim = 5`).
2. **`L₄(α)` (`main.tex:660`)**: Prints `(2, 2) = D₂₁ / α`, undefined at `α = 0` where `D₂₁ = 0` and
   `D₂₂` is free. Witnessed by `table2_L4_zero_param_witness`; repaired uniformly for all `α : ℂ` via
   `(2, 1) = α * D₂₂` in `antiDerivEquivL4` (`dim = 5`).
3. **`L₇` (`main.tex:687`)**: Prints dimension `7` for a 6-parameter matrix; actual dimension is `6`.
   Refuted by `table2_L7_dim_ne_seven`; repaired in `finrank_antiDerivation_L7`.
4. **`L₈` (`main.tex:703–708`)**: Prints `(2, 2) = -D₁₁` instead of `(2, 2) = -2D₁₁`
   (meanwhile `antiDerivEquivL8` parameterizes the valid constraint `D₄₃ - D₃₂ = 2D₁₁` by `D₄₃`,
   giving `(3, 2) = -2D₁₁ + D₄₃` and `(4, 3) = D₄₃`, equivalent to Table 2's `D₃₂`
   parameterization `(4, 3) = 2D₁₁ + D₃₂`). Refuted by `table2_L8_not_antiDerEq`; repaired in
   `antiDerivEquivL8` (`dim = 6`).
5. **`L₁₁` (`main.tex:727–732`)**: Prints a 7-parameter family with independent `(D₁₁, D₁₂)`; the
   true space is 6-dimensional with `(1, 1) = -2D₂₁ - D₂₂` and `(1, 2) = D₂₁`. Refuted by
   `table2_L11_not_antiDerEq` and `table2_L11_dim_ne_seven`; repaired in `antiDerivEquivL11`.
6. **`L₁₄(α)` (`main.tex:753`)**: Prints `(2, 2) = D₁₁ - (D₁₂ + D₂₁) / α`, dividing by `α` with
   wrong signs; uniformly for all `α : ℂ`, `(2, 1) = D₁₂ + α(D₁₁ + D₂₂)`. Refuted by
   `table2_L14_not_antiDerEq`; repaired in `antiDerivEquivL14` (`dim = 9`).
7. **`L₁₆` (`main.tex:769`)**: Prints `(2, 2) = -D₁₁ + D₁₂` instead of `-D₁₁ - D₁₂`. Refuted by
   `table2_L16_not_antiDerEq`; repaired in `antiDerivEquivL16`.
8. **`L₂₀(α)` (`main.tex:813`)**: Prints `(2, 2) = ((α + 1) / (α - 1)) D₁₁` with opposite sign to
   `((1 + α) / (1 - α)) D₁₁`. Refuted by `table2_L20_not_antiDerEq`; repaired in `antiDerivEquivL20`.
9. **`L₂₁` (`main.tex:819–824`)**: Prints `dim = 10` with `(2, 3) = D₂₃` and `(3, 2) = -D₁₃`; the
   true space has `dim = 9` with `(1, 3) = -D₃₂`, `(2, 3) = D₃₁`, and `(3, 2) = D₃₂`. Refuted by
   `table2_L21_not_antiDerEq` and `table2_L21_dim_ne_ten`; repaired in `antiDerivEquivL21`.
10. **`L₁` proof text (`main.tex:835–841`)**: Twice writes "derivation" for "antiderivation" and
    expands `⟦e₁, D(e₁)⟧` as `D₂₁ e₂` rather than `0` (`L1_antiDeriv_e1_e1`–`e3_e1` in
    `AntiDerivations.lean` verify the valid identities).

---

### 6. Table 3 — Biderivations (`main.tex:890–1256`)

Seven entries in Table 3 differ from `BiDer(Lₘ)`:

1. **`L₃` (`main.tex:928–942`)**: Lists 6 free parameters `(d₁₁, d₃₁, d₄₁, d₄₂, D₄₁, D₄₂)` yet
   prints `dim BiDer(L₃) = 5`; the true dimension is `6`. Refuted by `table3_L3_finrank_ne_five`;
   repaired in `biderivEquivL3` (`dim = 6`).
2. **`L₇` (`main.tex:992–1006`)**: Prints `(3, 2) = d₃₁` in `d` (creating inconsistency with `(4, 3)
   = d₃₂`) and `dim = 5`; the true space has independent `(3, 2) = d₃₂` in both `d` and `D`, giving
   `dim = 7`. Refuted by `table3_L7_finrank_ne_five`, `table3_L7_not_derEq`, and
   `table3_L7_entry32_witness`; repaired in `biderivEquivL7` (`dim = 7`).
3. **`L₁₀` (`main.tex:1053–1067`)**: Prints `(3, 2) = d₃₁` instead of `d₃₂` in the antiderivation
   matrix `D`. Refuted by `table3_L10_not_antiDerEq` and `table3_L10_not_compatEq`; repaired in
   `biderivEquivL10` (`dim = 6`).
4. **`L₁₂` (`main.tex:1085–1099`)**: Prints `(3, 2) = d₃₁` instead of `d₃₂` in the derivation
   matrix `d`. Refuted by `table3_L12_entry32_independent`; repaired in `biderivEquivL12`
   (`dim = 8`).
5. **`L₁₃(α)` (`main.tex:1101–1115`)**: Omits the parameter `α ∈ ℂ` and the special branch `α = 1`;
   Table 3 (`dim = 8`) holds for `α ≠ 1` (`finrank_biderivation_L13_ne_one`), whereas at `α = 1`
   the biderivation space has dimension `12`. Refuted by `table3_L13_one_finrank_ne_eight`;
   repaired in `biderivEquivL13One` (`dim = 12`).
6. **`L₁₄(α)` (`main.tex:1117–1131`)**: Omits the parameter `α`, prints zeros throughout the upper
   `3 × 3` blocks and `(4, 3)`–`(4, 4)` entries, and lists `dim = 4`; in fact `D₃₃` generates a
   nonzero upper `3 × 3` block and `(d₄₃, D₄₃)` are free, yielding `dim = 7` for `α² + 1 ≠ 0` and
   `dim = 9` for `α² + 1 = 0` (`α = ±i`). Refuted by `table3_L14_finrank_ne_four` and
   `table3_L14_upper_block_witness`; repaired in `biderivEquivL14NeSqNegOne` and
   `biderivEquivL14SqNegOne`.
7. **`L₂₀(α)` (`main.tex:1223–1237`)**: Prints `(1, 1) = ((α - 1) / (α + 1)) d₂₂` with opposite
   numerator sign to `((1 - α) / (1 + α)) d₂₂` and omits the `α = -1` branch (where `d₂₂ = 0` and
   `d₁₁ = D₁₁ = d₄₄` is free, still with `dim = 10`). Refuted by `table3_L20_not_derEq`,
   `table3_L20_not_antiDerEq`, and `table3_L20_neg_one_d11_witness`; repaired in
   `biderivEquivL20NeNegOne` and `biderivEquivL20NegOne`.

---

### 7. Section 5 Corollary 5.1 Dimension Ranges (`main.tex:1304–1310`)

1. **Source location**: Section 5, Corollary (`main.tex:1304–1310`).
2. **Discrepancy**:
   - The corollary states that the antiderivation dimension ranges between `3` and `10` (inherited
     from the Table 2 `L₂₁` figure `10`). Across all 21 listed families `L₁`–`L₂₁`
     (`IsIsoToListedRepresentative`), the true range of `dim AntiDer` is `[3, 9]` and `10` is
     never attained (`finrank_antiDerivation_ne_ten_of_isIsoToListedRepresentative`), while `dim Der`
     sharply spans `[3, 7]` and `dim BiDer` sharply spans `[3, 12]`
     (`listedRepresentative_dimension_extrema`).
   - Over unrestricted 4-dimensional nilpotent complex right Leibniz algebras (even restricted to
     non-Lie algebras), the upper bounds `(7, 10, 12)` are exceeded by omitted algebras: `AbelianFour`
     has `(16, 16, 32)` and non-Lie `SplitFour` has `(10, 10, 19)`.
3. **Compiling Lean counterexamples & sharp repaired theorems (`Biderivations.lean`)**:
   - Counterexamples: `finrank_antiDerivation_ne_ten_of_isIsoToListedRepresentative`,
     `corollary_unrestricted_counterexample_abelianFour`, and
     `corollary_nonLie_counterexample_splitFour`.
   - Sharp repaired theorems: `finrank_derivation_mem_Icc_of_isIsoToListedRepresentative` (`[3, 7]`),
     `finrank_antiDerivation_mem_Icc_of_isIsoToListedRepresentative` (`[3, 9]`),
     `finrank_biderivation_mem_Icc_of_isIsoToListedRepresentative` (`[3, 12]`), and
     `listedRepresentative_dimension_extrema`.
