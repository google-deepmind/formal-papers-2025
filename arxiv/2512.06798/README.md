# Formalization of `arXiv:2512.06798`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Related Hom-rhizaform algebras and Rota-Baxter Operators, Hom-Rhizaform
Family Algebras* (`arXiv:2512.06798v1`).

## Formalization Notes

All references below refer to `HomRhizaformAlgebras.tex`
(`arXiv:2512.06798v1`, 2025-12-07). Every item is accompanied by compiling Lean 4 counterexamples
and repaired positive statements inside `namespace Papers.arxiv_2512_06798`.

### Section 2: Sign Typo, Inner Derivations, and Dual Bimodules

1. **Associated Hom-pre-Jacobi-Jordan product sign (Theorem at L233–290, `Basic.lean`)**
   - *Discrepancy*: Part (ii) of the statement (L240) defines `x ∘ y = x ≻ y - y ≺ x`, whereas
     the proof's verification of part (iii) (L283) uses `x ∘ y = x ≻ y + y ≺ x`. With `-`, the
     Hom-pre-Jacobi-Jordan identity fails even on an untwisted 4-dimensional rhizaform `ℚ`-algebra.
   - *Counterexample*: `not_isHomPreJacobiJordan_minusVariant` on `fourDimWitness`.
   - *Repaired formalization*: `HomSplitAlgebra.preJJMagma` defines `x ∘ y = x ≻ y + y ≺ x`, for
     which `HomSplitAlgebra.isHomPreJacobiJordan_preJJMagma` and
     `HomSplitAlgebra.subAdjacentMagma_preJJMagma` hold over any commutative ring `R`.

2. **Inner-derivation candidates (`Definition` at L292–296 and `Proposition` at L299–329, `Basic.lean`)**
   - *Discrepancy*: None of `ad_z(x) = z * x - x * z` (L293, including `z ≻ x - x ≻ z`),
     `ad_z(x) = z ≺ x - x ≻ z` (L300), or the proof-text variant `ad_z(x) = z ≻ x - x ≺ z`
     (L310, L323) is an `α`-derivation in general for Hom-rhizaform algebras (even when `α = id`).
   - *Counterexamples*: `not_isAlphaDerivation_adTotal` (3-dimensional `ℚ`-algebra),
     `not_isAlphaDerivation_adDiff` (`fourDimWitness`), and `not_isAlphaDerivation_adSuccPrec`
     (`fourDimWitness`).
   - *Positive formalization*: `isAlphaDerivation_adDiff_iff` gives the exact characterizing
     equations, and `isAlphaDerivation_adDiff_of_vanish_triple` verifies the identity when `α = id`
     and all 3-fold products vanish.

3. **Dual of a Hom-anti-associative bimodule (`Lemma` at L352–440, `Basic.lean`)**
   - *Discrepancy*: For a general Hom-anti-associative bimodule `(V, l, r, β)` over `(A, *, α)`,
     the dual map `r*(a)(u*)(v) = u*(r(v)(a))` fails equivariance
     `β*(r*(a)(u*)) = r*(α(a))(β*(u*))` unless `α` is involutive (`α ∘ α = id`, or satisfies
     compatible adjointness relations). When `α ∘ α = id`, `(V*, r*, l*, β*)` forms a
     Hom-anti-associative bimodule for an arbitrary module twist `β`.
   - *Counterexample*: `not_isHomAntiAssocBimodule_dual` on the 3-dimensional twisted
     Hom-anti-associative `ℚ`-algebra `threeDimTwistedAntiAssoc` with the regular bimodule.
   - *Repaired formalization*: `isHomAntiAssocBimodule_dual` proves the dual bimodule theorem
     under `H.twist.comp H.twist = LinearMap.id` with arbitrary `M.twist` (witnessed with
     `α ≠ id` and non-involutive `β` by `isHomAntiAssocBimodule_dual_witness`), and
     `isHomAntiAssocBimodule_dual_untwisted` specializes it to `H.twist = LinearMap.id` and
     `M.twist = LinearMap.id`.

### Section 4: Splitting from Nondegenerate Connes Cocycles

4. **Skew-symmetry and untwistedness hypotheses (`Theorem` at L603–669, `OOperatorsAndConnes.lean`)**
   - *Discrepancy*: The splitting `B(x ≻ y, z) = B(y, z * x)` and `B(x ≺ y, z) = B(x, y * z)`
     requires both skew-symmetry `B(x, y) = -B(y, x)` and untwistedness `α = id`:
     - If `B` is symmetric (even with `α = id`), the Connes cocycle relation gives
       `B(x * y, z) = -(B(y, z * x) + B(x, y * z))` with the opposite sign.
     - If `α ≠ id` (even with skew-symmetric `B` satisfying `B(α x, α y) = B(x, y)` and
       `B(α x, y) = B(x, α y)`), the cocycle condition relates products paired with `α(c)` rather
       than `c`.
   - *Counterexamples*: `not_thm42_symmetric` and `not_thm42_twisted` (both 4-dimensional `ℚ`-algebras).
   - *Repaired formalization*: `homRhizaform_of_skew_connesCocycle_equiv` (over any commutative ring
     `R` given a linear isomorphism `A ≃ₗ[R] Module.Dual R A` induced by `B`) and
     `homRhizaform_of_skew_connesCocycle` (over any field `F` in finite dimensions for
     nondegenerate skew-symmetric `B` with `α = id`), instantiated on `fourDimSkewCocycleWitness_spec`.

### Section 5: Nilpotency Series and Surjectivity

5. **Left series recurrence, series inclusions, and nilpotency equivalence (L671–716, `Nilpotency.lean` and `NilpotencyCounterexamples.lean`)**
   - *Discrepancy*:
     1. `Definition` at L689 prints `A^{{k+1}} = A ◇ A^{{k+1}}`; we formalize the intended
        inductive recurrence `A^{{k+1}} = A ◇ A^{{k}}` (`HomSplitAlgebra.leftSeries`).
     2. `Lemma` at L696–702: `A^g ◇ A^h ⊆ A^{g+h}` holds (`HomSplitAlgebra.diamond_powerSeries_le`),
        whereas `A^{⟨g⟩} ◇ A^{⟨h⟩} ⊆ A^{⟨g+h⟩}` fails in general even for untwisted rhizaform
        `ℚ`-algebras (`not_diamond_rightSeries_le`).
     3. `Lemma` at L703–709: the inclusions `A^{⟨g⟩} ⊆ A^g` and `A^{\{g\}} ⊆ A^g` hold
        (`HomSplitAlgebra.rightSeries_le_powerSeries`, `HomSplitAlgebra.leftSeries_le_powerSeries`),
        hence `IsNilpotent → IsRightNilpotent` and `IsNilpotent → IsLeftNilpotent`
        (`HomSplitAlgebra.IsNilpotent.isRightNilpotent`, `HomSplitAlgebra.IsNilpotent.isLeftNilpotent`),
        whereas `A^{⟨g⟩} = A^{\{g\}} = A^g` fails in general (`not_leftSeries_le_rightSeries`,
        `not_rightSeries_le_leftSeries`), and right nilpotency, left nilpotency, and overall
        nilpotency are not equivalent in general (`not_isLeftNilpotent_of_isRightNilpotent`,
        `not_isRightNilpotent_of_isLeftNilpotent`).
     4. `Theorem` at L710–716: nilpotency of `(A, ≻, α)` and `(A, ≺, α)` does not imply
        nilpotency of `(A, ≻, ≺, α)` when `α` is non-surjective (`not_isNilpotent_of_succ_prec_nilpotent`
        with `α = 0`), because mixed products of the form `(x_1 ≻ x_2) ≺ α(x_3)` vanish for
        `α = 0` without forcing `(A, ≻, ≺, α)` to be nilpotent; the equivalence holds when
        `Function.Surjective α` (`HomSplitAlgebra.isNilpotent_iff_succ_and_prec_of_surjective`).

### Section 6: Hom-Rhizaform Family Algebras

6. **Untwisted Hom-anti-associative family remark (`Remark` at L778–780, `FamilyAlgebras.lean`)**
   - *Discrepancy*: `Remark` at L778–780 states that `α = id` reduces a Hom-anti-associative
     family algebra to a family of classical associative algebras; because of the negative sign in
     `(x *_{λ,ω} y) *_{λω,γ} α(z) = -α(x) *_{λ,ωγ} (y *_{ω,γ} z)`, `α = id` yields an
     `Ω`-graded anti-associative family rather than an associative one
     (`not_associative_of_untwisted_isHomAntiAssocFamily`).
   - *Notation clarifications*: `Definition` at L809–813 writes `f ∘ R_λ = R_λ ∘ f` for
     `f ∘ T₁ λ = T₂ λ ∘ f` (`RotaBaxterFamilyHom.map_rb`); `Proposition` at L781–787 writes
     `*_{λ,Ω}` for `*_{λ,ω}`; `Definition` at L749–759 uses `(x ≺_λ y) ≺_ω α(z)` (matched in
     `HomSplitFamilyAlgebra.IsWeakHomRhizaformFamily`).

### Section 7: Basis Equations, Low-Dimensional Classification, and 3D Connes Cocycles

7. **Basis structure-constant equations (L872–888, `Classification2D.lean`)**
   - *Discrepancy*: The printed basis multiplicativity equations swap `α_{pj}` to `α_{jp}`
     (`not_source_basis_mult_eq`), and the printed basis Hom-rhizaform equations transpose/omit
     `γ`/`δ` factors (`not_source_basis_rhizaform_eqs`,
     `not_weakHomRhizaform_of_source_basis_rhizaform_eqs`). Exact equivalences are given in
     `isMultiplicativeSplit_basis_iff` and `isWeakHomRhizaform_basis_iff`.

8. **2-dimensional classification (`Theorem` at L890–977, `Classification2D.lean`)**
   - *Discrepancy*: `twoDimA4` prints `e₂ ≺ e₁ = e₁` twice and is labeled `(nm)`, whereas `twoDimA4`
     is multiplicative (`instIsHomRhizaform_twoDimA4`); `twoDimA5` and `twoDimA6` are isomorphic via
     swapping `e₀ ↔ e₁` (`twoDimA5EquivTwoDimA6`) and satisfy `IsWeakHomRhizaform` without
     `IsMultiplicativeSplit` (`twoDimA5_not_isMultiplicativeSplit`,
     `twoDimA6_not_isMultiplicativeSplit`); and the list omits genuine multiplicative 2D
     Hom-rhizaform algebras such as `twoDimExtraUntwisted` and `twoDimExtraZeroTwist`
     (`twoDimExtraUntwisted_not_equiv_classified`, `twoDimExtraZeroTwist_not_equiv_classified`).

9. **3-dimensional classification (`Theorem` at L979–1219, `Classification3D.lean`)**
   - *Discrepancy*: Six of the sixteen listed representatives (`A₁(m)`, `A₃(nm)`, `A₄(nm)(η)`,
     `A₅(nm)`, `A₁₀(nm)`, `A₁₄(nm)`) fail both `IsWeakHomRhizaform` and `IsMultiplicativeSplit`
     for all fields `F` and parameters `η : F` (`threeDimA{1,3,4,5,10,14}_not_isWeakHomRhizaform`,
     `threeDimA{1,3,4,5,10,14}_not_isMultiplicativeSplit`), with `A₁(m)` additionally mislabeled
     `(m)`. The remaining ten (`A₂, A₁₆` multiplicative; `A₆, A₇, A₈, A₉, A₁₁, A₁₂, A₁₃, A₁₅`
     non-multiplicative) are pairwise non-isomorphic over characteristic-`0` fields
     (`threeDimValid_pairwise_nonEquiv`, parameter uniqueness `threeDimA{6,7,9}_equiv_iff`). The
     list also omits untwisted multiplicative examples such as `threeDimExtraUntwisted`
     (`threeDimExtraUntwisted_not_equiv_classified`).

10. **3-dimensional vector-valued Connes cocycles (`Theorem` at L1275–1404, `Classification3DCocycles.lean` and `Classification3DCocyclesExtra.lean`)**
    - *Discrepancy*:
      1. Among the ten valid 3D Hom-rhizaform representatives over characteristic-`0` fields
         (`Classification3DCocycles.lean`), three tables (`A₆(η)`, `A₁₅`, `A₁₆`) match the full
         cocycle spaces (`isVectorConnesCocycle_threeDimA6_iff`,
         `isVectorConnesCocycle_threeDimA15_iff`, `isVectorConnesCocycle_threeDimA16_iff`), while
         seven tables omit valid cocycle parameters (and `A₁₁`, `A₁₂` additionally print
         `c₃₂³ e₂` instead of `c₃₂² e₂`):
         - `A₂`: `7`-dimensional space rather than `3` (`threeDimA2_missing_cocycle_witness`);
         - `A₇(η)`: `8`-dimensional space (all `η`) rather than `0` (`threeDimA7_nonzero_cocycle_witness`);
         - `A₈`: `3`-dimensional space rather than `0` (`threeDimA8_nonzero_cocycle_witness`);
         - `A₉(η)`: `9`-dimensional space (all `η`) rather than `5` (`threeDimA9_missing_cocycle_witness`);
         - `A₁₁`: `9`-dimensional space (`c₂₁², c₂₃²` omitted, plus index typo `c₃₂³`) rather than
           the `7` printed parameters (`threeDimA11_missing_cocycle_witness`);
         - `A₁₂`: `11`-dimensional space (`c₁₁¹, c₁₁³, c₁₃¹, c₁₃³` omitted, plus index typo `c₃₂³`)
           rather than the `7` printed parameters (`threeDimA12_missing_cocycle_witness`);
         - `A₁₃`: `7`-dimensional space rather than `3` (`threeDimA13_missing_cocycle_witness`).
      2. Among the six invalid listed 3D algebras (`Classification3DCocyclesExtra.lean`), `A₅` and
         `A₁₄` match the printed 3-parameter cocycle spaces on `totalMagma`
         (`isVectorConnesCocycle_threeDimA5_iff`, `isVectorConnesCocycle_threeDimA14_iff`),
         whereas `A₁`, `A₃`, `A₄(η)`, and `A₁₀` omit valid cocycle parameters (`4`-, `6`-, `4`-,
         and `7`-dimensional spaces respectively; `threeDimA{1,4,10}_missing_cocycle_witness`,
         `threeDimA3_cocycle_errata_witness`), and the printed formula for `A₃` includes a
         non-equivariant term `c₃₁¹ e₂` in `ω(e₃, e₂)` that violates twist equivariance whenever
         `c₃₁¹ ≠ 0` (`threeDimA3_cocycle_errata_witness`).

## Source & Attribution

- **Title**: *Related Hom-rhizaform algebras and Rota-Baxter Operators, Hom-Rhizaform Family Algebras*
- **Author(s)**: Imed Basdouri, Mariem Jendoubi, Ahmed Zahari Abdou Damdji
- **Copyright**: Copyright © 2025 Imed Basdouri, Mariem Jendoubi, Ahmed Zahari Abdou Damdji (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.06798 (`arXiv:2512.06798v1`, 2025-12-07); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes Sections 2 through 7 of `HomRhizaformAlgebras.tex`
  (compiled TeX up to `\end{document}`), covering general Hom-rhizaform algebras over an arbitrary
  commutative ring `R`, $\mathcal{O}$-operators and weight-$0$ Rota-Baxter operators, scalar Connes
  cocycles, nilpotency series, Hom-rhizaform family algebras over an arbitrary semigroup `Ω`, and
  the 2- and 3-dimensional classifications of Hom-rhizaform algebras and vector-valued Connes
  cocycles over fields of characteristic `0`.
- **Statement discrepancies**: Where definitions or theorems in the preprint contain sign typos,
  omitted hypotheses, misclassified representatives, or missing classification/cocycle cases, the
  exact discrepancy is documented in `## Formalization Notes` alongside compiling counterexamples
  and repaired positive theorems.

## Reused Upstream Carriers

- `PaperLib.Algebra.HomAlgebra.Basic`: `HomModule`, `HomModuleHom`, `HomModuleEquiv`,
  `HomAlgebra`, `HomAlgebraHom`.
- `PaperLib.Algebra.HomAlgebra.Bimodule`: `HomAlgebra.LeftAction`, `HomAlgebra.RightAction`,
  `HomAlgebra.BimoduleAction`, `HomAlgebra.BimoduleAction.regular`.
- `Mathlib`: `LinearMap.BilinForm`, `MonoidAlgebra`, `TensorProduct`, `Module.Basis`,
  `Module.Dual`, `Submodule.map₂`.

## Module Structure & Source Mapping

| Paper Section | Module | Summary of Contents |
|:--- |:--- |:--- |
| Root entry | [Papers/arxiv_2512_06798.lean](Papers/arxiv_2512_06798/) | Re-exports all nine modules |
| Section 2 | [Basic.lean](Papers/arxiv_2512_06798/Basic.lean) | Split Hom-algebras, Hom-rhizaform/dendriform/pre-Jacobi-Jordan/anti-associative definitions, Theorem 2.9 (`totalMagma`, repaired `preJJMagma`, shared `subAdjacentMagma`), Proposition 2.11 derivation counterexamples & characterization, Hom-anti-associative bimodules, dual counterexample, involutive dual repair (`α ∘ α = id`, arbitrary `β`) & untwisted specialization, bimodule characterization |
| Sections 3–4 | [OOperatorsAndConnes.lean](Papers/arxiv_2512_06798/OOperatorsAndConnes.lean) | $\mathcal{O}$-operators and weight-$0$ Rota-Baxter operators, Theorem 3.2 (including range structure without injectivity), Corollary 3.3, Theorem 3.4, scalar Connes cocycles, counterexamples to symmetric and twisted splitting, sharp untwisted skew-symmetric splitting theorems |
| Section 5 (part 1) | [Nilpotency.lean](Papers/arxiv_2512_06798/Nilpotency.lean) | Right, left, and power nilpotency series, valid inclusions, nilpotency equivalence under surjective `α`, Proposition 5.6 ($2$-nilpotency) |
| Section 5 (part 2) | [NilpotencyCounterexamples.lean](Papers/arxiv_2512_06798/NilpotencyCounterexamples.lean) | Counterexamples to Lemma 5.2 right-series product inclusion, Lemma 5.3 series equalities and nilpotency equivalences, and Theorem 5.4 for `α = 0` |
| Section 6 | [FamilyAlgebras.lean](Papers/arxiv_2512_06798/FamilyAlgebras.lean) | Hom-rhizaform and Hom-anti-associative family algebras over `Ω`, `Unit` specializations, Proposition 6.3, Rota-Baxter families & morphisms, tensor-product lift `A ⊗ R[Ω]` (`IsRotaBaxterOp`), Proposition 6.6 & concrete `ℚ`/`Multiplicative ℕ` witness |
| Section 7 (part 1) | [Classification2D.lean](Papers/arxiv_2512_06798/Classification2D.lean) | Basis structure-constant equations & counterexamples, 2D algebras `A₁ .. A₇`, `A₅ ≃ A₆`, pairwise non-isomorphism, incompleteness witnesses, and exact 2D vector-valued Connes cocycle characterizations |
| Section 7 (part 2) | [Classification3D.lean](Papers/arxiv_2512_06798/Classification3D.lean) | All sixteen 3D algebras `A₁ .. A₁₆`, disproofs of invalid entries (`A₁, A₃, A₄, A₅, A₁₀, A₁₄`), validity/multiplicativity of the remaining ten, pairwise non-isomorphism, parameter uniqueness (`A₆, A₇, A₉`), and incompleteness witness |
| Section 7 (part 3) | [Classification3DCocycles.lean](Papers/arxiv_2512_06798/Classification3DCocycles.lean) | Exact characterizations of vector-valued Connes cocycles on all ten valid 3D Hom-rhizaform algebras (`A₂, A₆, A₇, A₈, A₉, A₁₁, A₁₂, A₁₃, A₁₅, A₁₆`) over characteristic-`0` fields, plus missing-cocycle witnesses for seven tables |
| Section 7 (part 4) | [Classification3DCocyclesExtra.lean](Papers/arxiv_2512_06798/Classification3DCocyclesExtra.lean) | Exact characterizations of vector-valued Connes cocycles on the remaining six listed 3D algebras (`A₁, A₃, A₄(η), A₅, A₁₀, A₁₄`) and discrepancy witnesses |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2512_06798
lake exe axioms --module Papers.arxiv_2512_06798
```
