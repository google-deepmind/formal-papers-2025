# Composition Operators on Some Semi-Hilbert Spaces (`arXiv:2508.05042v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Y. Estaremi and M. S. Al Ghafri, *Composition operators on some semi-Hilbert spaces* (`arXiv:2508.05042v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Composition operators on some semi-Hilbert spaces*
- **Author(s)**: Y. Estaremi, M. S. Al Ghafri
- **Copyright**: Copyright © 2025 Y. Estaremi, M. S. Al Ghafri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.05042 (`arXiv:2508.05042v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, theorem, lemma, corollary, remark, and example in the compiled source `e.a.tex` (`arXiv:2508.05042v1`) is formalized inside `namespace Papers.arxiv_2508_05042` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Semi-Hilbertian Operators and `L²(μ)` Calculus)**:
  - Semi-inner product `⟪ξ, η⟫_A = ⟪ξ, A η⟫`, seminorm `‖ξ‖_A = ‖A^{1/2} ξ‖`, operator seminorm `‖T‖_A`, `A`-orthogonal complements `L^{\perp_A}`, Douglas's range inclusion theorem and reduced solutions (`douglas_range_inclusion_tfae`, `existsUnique_reduced_solution`), and the Moore–Penrose formula `T^{\sharp_A} = A^\dagger T^* A` (`semiAdjoint_eq_moorePenrose_comp`).
  - Multiplication operators `M_u`, non-singular composition operators `C_φ`, Radon–Nikodym densities `h_φ = d(μ ∘ φ⁻¹)/dμ`, Doob–Dynkin quotients `E^φ(f) ∘ φ⁻¹`, and weighted composition operators `W_{u, φ} = M_u ∘L C_φ` together with their adjoint, Gram, co-Gram, and modulus formulas.
- **Section 2 (Main Characterizations)**:
  - Equivalence between `M_u`-self-adjointness of `C_φ` and Hilbert-space self-adjointness of `W_{u, φ}`, Campbell–Jamison's self-adjointness theorem on general `σ`-finite and countably separated spaces, and the resulting characterization of `M_u`-self-adjoint composition operators (`isSemiSelfAdjoint_realMulOp_compOp_tfae`, `isSelfAdjoint_weightedCompOp_real_iff`, `isSelfAdjoint_weightedCompOp_real_iff_countablySeparated`, `isSemiSelfAdjoint_realMulOp_compOp_iff_countablySeparated`).
  - Pointwise formulas for `C_φ^{\sharp_{M_u}}` and characterizations of `M_u`-normality, `M_u`-quasinormality, `M_u`-isometries, `M_u`-partial isometries (with `\mathcal{N}_{M_u}(C_φ) = L²(X \setminus S_J)` and `\mathcal{N}_{M_u}(C_φ)^{\perp_{M_u}} = (u L²(X \setminus S_J))ᗮ`), and `M_u`-unitarity, plus range inclusion `ran M_u ≤ ran C_φ ≤ L²(φ⁻¹(Σ))` and Douglas factorization `C_φ ∘L C = M_u` (`isSemiNormal_realMulOp_compOp_iff`, `isSemiQuasinormal_realMulOp_compOp_iff`, `isSemiIsometry_realMulOp_compOp_iff`, `semiKer_realMulOp_compOp`, `semiOrthogonal_semiKer_realMulOp_compOp`, `isSemiPartialIsometry_realMulOp_compOp_iff`, `isSemiUnitary_realMulOp_compOp_iff_unpacked`, `range_realMulOp_le_range_compOp_of_isSemiUnitary`).
  - Reduction `C_ψ = |C_ψ| = M_{√h_ψ}` and `C_ψ^{1/2} = M_{h_ψ^{1/4}}` for positive composition operators `C_ψ`, the resulting characterizations of `C_ψ`-self-adjointness, `C_ψ`-isometries, `C_ψ`-partial isometries, `C_ψ`-unitarity, and pull-back `σ`-algebra inclusion `ψ⁻¹(Σ) ⊆ φ⁻¹(Σ)` modulo `μ`-null sets (`compOp_eq_realMulOp_sqrt_of_nonneg`, `sqrt_compOp_eq_realMulOp_rpow_quarter`, `isSemiSelfAdjoint_compOp_compOp_iff_countablySeparated`, `isSemiIsometry_compOp_compOp_iff`, `isSemiPartialIsometry_compOp_compOp_iff`, `isSemiUnitary_compOp_compOp_iff_unpacked`, `comap_le_null_of_isSemiUnitary_compOp`, `not_isSemiUnitary_compOp_of_not_comap_le_null`), plus counterexamples and non-degenerate witnesses (`exists_not_isSemiUnitary_compOp_of_coGram_eq_nat`, `exists_compOp_semiSelfAdjoint_and_semiUnitary_witness`, `exists_not_comap_le_null_not_isSemiUnitary_witness`).
- **Section 3 (Examples on `([0, 1], volume)` and Operator-Class Witnesses)**:
  - Explicit Radon–Nikodym densities (`h_φ = 1` a.e.), conditional-expectation formulas, `M_u`-isometry characterizations (`u ≡ 1` witnesses), non-vacuous symbol-equation specializations (`doublingMap_normal_symbol_eq_iff`, `doublingMap_unitary_symbol_eq_iff`, `tentMap_normal_symbol_eq_iff`, `tentMap_unitary_symbol_eq_iff`), exact `M_u`-unitarity characterizations (`isSemiUnitary_realMulOp_compOp_doublingMap_iff_ae_zero`, `isSemiUnitary_realMulOp_compOp_tentMap_iff_ae_zero`), and `M_u`-normality / `M_u`-unitarity counterexamples (including `u(x) = e^x`, `u ≡ 1`, and arbitrary `0 <ᵐ[volume] u`) for the doubling map and the tent map on `[0, 1]`, together with non-degenerate finite-space witnesses (`exists_isSemiSelfAdjoint_ne_semiAdjoint`, `exists_realMulOp_compOp_all_classes_witness`).

Where statements in `arXiv:2508.05042v1` omit hypotheses or require minor corrections (such as complex conjugation for complex weights, countably separated measurability for pointwise period-two conditions, `A`-self-adjointness `A T = T^* A` vs `T = T^\sharp`, `M_u`-adjoint existence and conditional-expectation conditions, the co-Gram-only line in Theorem 2.10(c), or modulo-null-set inclusion of pull-back `σ`-algebras), both the refined theorems and explicit counterexamples to the unrefined forms are formalized; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2508_05042.lean`](Papers/arxiv_2508_05042/) | Root export module importing all six formalization modules |
| [`Preliminaries.lean`](Papers/arxiv_2508_05042/Preliminaries.lean) | Section 1 semi-Hilbertian operator theory, Douglas's theorem, Section 2 operator classes, and `L²(μ)` composition/multiplication foundations |
| [`WeightedOperators.lean`](Papers/arxiv_2508_05042/WeightedOperators.lean) | Weighted Radon–Nikodym calculus, pointwise `M_u`-adjoints, and `M_u`-self-adjointness / Campbell–Jamison theorems (Theorems 2.1–2.2, Corollary 2.3) |
| [`IntervalMaps.lean`](Papers/arxiv_2508_05042/IntervalMaps.lean) | Doubling map and tent map on `([0, 1], volume)`: measure preservation, `h_φ = 1` a.e., and conditional expectations |
| [`MultiplicationWeight.lean`](Papers/arxiv_2508_05042/MultiplicationWeight.lean) | `M_u`-normality, `M_u`-quasinormality, `M_u`-isometries, `M_u`-partial isometries, and `M_u`-unitarity of `C_φ` (Theorems 2.4–2.8, Lemma 2.6) |
| [`CompositionWeight.lean`](Papers/arxiv_2508_05042/CompositionWeight.lean) | `C_ψ`-self-adjointness, `C_ψ`-isometries, `C_ψ`-partial isometries, `C_ψ`-unitarity, pull-back `σ`-algebra inclusion, and non-degenerate witnesses (Theorems 2.9–2.10, Remark 2.11, Corollary 2.12) |
| [`Examples.lean`](Papers/arxiv_2508_05042/Examples.lean) | Section 3 Examples 3.1 and 3.2 on `([0, 1], volume)` and finite-space operator-class witnesses |

## Formalization Notes

All items below refer to the compiled preprint `e.a.tex` (`arXiv:2508.05042v1`). Each entry records the exact location, a formalized counterexample under the paper's standing assumptions, and the repaired statement proved in Lean.

1. **Double `A`-orthogonal complement (`e.a.tex`, Section 1, line 103)**:
   - *Source statement*: For `L ⊆ H` and `0 ≤ A`, the text states `(L^{\perp_A})^{\perp_A} = L^{\perp_A} ∩ R(A)^⊥`.
   - *Counterexample* (`Papers.arxiv_2508_05042.exists_double_semiOrthogonal_ne_inf_orthogonal_range`): On `H = ℂ²` with `A = 1` and `L = ⊤`, `(⊤^{\perp_1})^{\perp_1} = ⊤`, whereas `⊤^{\perp_1} ∩ ran(1)^⊥ = ⊥`.
   - *Repaired statement* (`Papers.arxiv_2508_05042.semiOrthogonal_semiOrthogonal_eq`): For any submodule `L : Submodule ℂ H` and `0 ≤ A`, `(L^{\perp_A})^{\perp_A} = A⁻¹(\overline{A(L)})`.

2. **Factor ordering in Douglas's range inclusion theorem (`e.a.tex`, Section 1, Theorem 1.1 / `\label{t1.1}`, line 117)**:
   - *Source statement*: Item (2) of Douglas's theorem states `B^* B ≤ λ A A^*` as equivalent to `R(B) ⊆ R(A)`.
   - *Counterexample* (`Papers.arxiv_2508_05042.exists_range_le_not_adjoint_comp_self_le`): On `H = ℂ²` with `A = diag(1, 0)` and `B(z₀, z₁) = (z₁, 0)`, `ran(B) ≤ ran(A)`, whereas `B^* B = diag(0, 1)` cannot satisfy `B^* B ≤ λ A A^* = diag(λ, 0)` for any `λ > 0`.
   - *Repaired statement* (`Papers.arxiv_2508_05042.douglas_range_inclusion_tfae`): Item (2) is `B ∘L B^* ≤ λ • (A ∘L A^*)`.

3. **Complex conjugation in weighted composition operator adjoint, Gram, co-Gram, and modulus formulas (`e.a.tex`, Section 1, lines 202, 206, 210, 214)**:
   - *Source statement*: For `u : X → ℂ` and `W = M_u C_φ`, the formulas write `u` and `u^2` without complex conjugation (`W^* f = h_φ E(u · f) ∘ φ⁻¹`, `W^* W f = h_φ E(u^2) ∘ φ⁻¹ · f`, `W W^* f = u · (h_φ ∘ φ) E(u f)`, `|W| f = \sqrt{h_φ E(u^2) ∘ φ⁻¹} · f`).
   - *Counterexample* (`Papers.arxiv_2508_05042.exists_weightedCompOp_complex_unconjugated_formulas_false`): On `(Fin 2, Measure.count)` with `φ = id` and constant weight `u ≡ i`, `W^* 1 = -i ≠ i = h_φ E(u · 1) ∘ φ⁻¹` and `W^* W 1 = 1 ≠ -1 = h_φ E(u^2) ∘ φ⁻¹ · 1`.
   - *Repaired statements* (`coeFn_adjoint_weightedCompOp`, `adjoint_weightedCompOp_comp_weightedCompOp`, `coeFn_weightedCompOp_comp_adjoint_weightedCompOp`, `modulus_weightedCompOp`): Replace `u` inside the conditional expectation by `\overline{u}` (`star u`) and `u^2` by `|u|^2` (`‖u x‖ ^ 2`).

4. **Complex conjugation and countably separated measurability in the Campbell–Jamison self-adjointness criterion (`e.a.tex`, Section 2, Theorem 2.2 / `\label{t1.3}`, lines 273–279, and Corollary 2.3 / `\label{c1}`, lines 282–285)**:
   - *Source statement*: Theorem 2.2 states that `W = M_u C_φ` is self-adjoint on `L²(μ)` if and only if `φ|_{S_J}` is periodic of period `2` and `J := h_φ · E(u) ∘ φ⁻¹ = u`.
   - *Counterexamples*:
     - (`exists_selfAdjoint_weightedCompOp_complex_ne_jacobian`): For complex weights, `u` inside `J` must be conjugated: on `(Fin 2, Measure.count)` with `φ = Equiv.swap 0 1` and `u = ![i, -i]`, `W_{u, φ}` is self-adjoint (`W^* = W`), yet `weightedJacobianComplex μ φ u = ![-i, i] ≠ u`, whereas `weightedJacobianComplex μ φ (star u) = u`.
     - (`exists_selfAdjoint_weightedCompOp_indiscrete_not_period_two`): Without countably separated measurability, period-two invariance holds at the `σ`-algebra level (`φ(φ(x)) ∈ s ↔ x ∈ s` a.e. on `S_J`) rather than pointwise (`φ(φ(x)) = x` a.e. on `S_J`): on `Fin 2` with the indiscrete `σ`-algebra `⊥` and counting measure, `φ ≡ 0`, and `u ≡ 1`, `W_{1, φ} = I` on `L²(Fin 2, ⊥)` is self-adjoint with `J = 1` everywhere, yet `φ(φ(1)) = 0 ≠ 1`.
   - *Repaired statements* (`isSelfAdjoint_weightedCompOp_iff_complex`, `isSelfAdjoint_weightedCompOp_iff_complex_countablySeparated`, `isSemiSelfAdjoint_realMulOp_compOp_iff`, `isSemiSelfAdjoint_realMulOp_compOp_iff_countablySeparated`): Conjugate `u` to `star u` in `J` for complex weights, state period-two invariance via measurable sets in general, and recover `∀ᵐ x ∂μ, J x ≠ 0 → φ (φ x) = x` under `[MeasurableSpace.CountablySeparated X]`.

5. **`M_u`-adjoint existence and conditional-expectation / non-injectivity conditions in `M_u`-normality and `M_u`-quasinormality (`e.a.tex`, Section 2, Theorem 2.4 / `\label{t15}`, lines 291–366)**:
   - *Source statement*: Theorem 2.4(a) characterizes `M_u`-normality of `C_φ` by the scalar equation `((u⁻¹ χ_{S(u)} h_φ) ∘ φ) · u = u⁻¹ χ_{S(u)} J` (line 297), and Theorem 2.4(b) characterizes `M_u`-quasinormality by `u⁻¹ χ_{S(u)} J h_φ = (u⁻¹ χ_{S(u)} J) ∘ φ⁻¹ · h_φ` (line 303).
   - *Counterexamples*:
     - (`exists_not_isSemiNormal_of_ae_eq_finTwo`, `exists_not_isSemiQuasinormal_of_ae_eq_finTwo`): Neither condition implies `C_φ ∈ \mathcal{B}_{M_u}(L²(μ))`: on `(Fin 2, Measure.count)` with `u = ![1, 0]` and `φ ≡ 1`, both scalar equations hold everywhere (`0 = 0`), yet `C_φ` admits no `M_u`-adjoint and is neither `M_u`-normal nor `M_u`-quasinormal.
     - (`not_isSemiNormal_realMulOp_one_compOp_doublingMap`): Even when `C_φ` admits an `M_u`-adjoint and `M_u` has closed range, line 297 drops `E^φ(u f)` from line 320: on `(I, volume)` with `u ≡ 1` and `φ = doublingMap`, line 297 holds identically (`1 = 1`), yet `E^φ ≠ I`, so `C_φ` is not `M_1`-normal.
     - (`exists_hasSemiAdjoint_not_isSemiQuasinormal_section_finTwo`): When `φ` is not injective, `a · (f ∘ φ) = (a ∘ φ) · (f ∘ φ)` is not equivalent to `a · h_φ = (a ∘ φ⁻¹) · h_φ`: on `(Fin 2, Measure.count)` with `u = ![1, 1]`, `φ ≡ 1`, and right-inverse section `s ≡ 1` on `ran φ`, `C_φ` admits an `M_u`-adjoint and `a · h_φ = (a ∘ s) · h_φ` holds everywhere, yet `a ∘ φ ≠ a` and `C_φ` is not `M_u`-quasinormal.
   - *Repaired statements* (`isSemiNormal_realMulOp_compOp_iff`, `isSemiQuasinormal_realMulOp_compOp_iff`): Require `(realMulOp μ u hu).HasSemiAdjoint (compOp μ φ hφ)` together with `(u⁻¹ χ_{S(u)} J) · f =ᵐ ((u⁻¹ χ_{S(u)} h_φ) ∘ φ) · E^φ(M_u f)` for `M_u`-normality and `(u⁻¹ χ_{S(u)} J) · (f ∘ φ) =ᵐ ((u⁻¹ χ_{S(u)} J) ∘ φ) · (f ∘ φ)` for `M_u`-quasinormality.

6. **Conditional-expectation condition, co-Gram-only equivalence, and Douglas factorization direction in `M_u`-unitarity, `C_ψ`-unitarity, and Examples 3.1–3.2 (`e.a.tex`, Section 2, Theorem 2.8 / `\label{t1.6}`, lines 490–532, Theorem 2.10(c) / `\label{t1.10}`, lines 583–590, and Section 3, lines 658–676 & 716–734)**:
   - *Source statement*: Theorem 2.8 (line 493), Theorem 2.10(c) (line 585), and Examples 3.1–3.2 (lines 658–661, 673–676, 716–722, 730–733) state scalar equations for `M_u`-unitarity, `C_ψ`-unitarity, and `M_u`-normality without retaining `u · E^φ f = u · f` (line 512) or `√h_ψ · E^φ f = √h_ψ · f` (line 589). Conversely, Theorem 2.10(c) line 589 states `((√h_ψ · h_φ) ∘ φ) · E^φ(f) = √h_ψ · f` (`∀ f ∈ L²(μ)`) alone as equivalent to `C_ψ`-unitarity without retaining the `C_ψ`-isometry condition `√h_ψ = J`. Additionally, lines 527–531 assert `L²(φ⁻¹(Σ)) = R(C_φ)` and `∃ C, M_u C = C_φ`.
   - *Counterexamples*:
     - (`not_isSemiUnitary_realMulOp_one_compOp_doublingMap`, `not_isSemiUnitary_id_doublingMap`, `not_isSemiNormal_realMulOp_compOp_doublingMap_of_ae_pos`, `not_isSemiUnitary_realMulOp_compOp_doublingMap_of_ae_pos`, `not_isSemiNormal_realMulOp_one_compOp_tentMap`, `not_isSemiUnitary_realMulOp_one_compOp_tentMap`, `tentMap_one_satisfies_scalar_eqs`): On `(I, volume)` with `u ≡ 1` (or `ψ = id`) and `φ = doublingMap` or `tentMap`, all scalar equations hold identically while `E^φ ≠ I`, so `C_φ` is neither `M_1`-normal nor `M_1`-unitary (nor `C_{id}`-unitary).
     - (`Papers.arxiv_2508_05042.exists_not_isSemiUnitary_compOp_of_coGram_eq_nat`): On `(ℕ, Measure.count)` with `ψ = id` (`0 ≤ C_{id} = I`) and the backward shift `φ(n) = n + 1`, line 589 holds for every `f ∈ L²(ℕ)` (since `h_φ(n + 1) = 1` and `E^φ = I`), yet `h_φ(0) = 0 ≠ 1`, so `C_φ` is neither a `C_{id}`-isometry nor `C_{id}`-unitary.
     - (`exists_lpMeas_not_le_range_compOp`, `exists_isSemiUnitary_not_exists_realMulOp_comp_eq_compOp`): On `ℤ` with `w(n) = 4^{-n²}` (`n ≥ 0`), `w(n) = 4^{-|n|}` (`n < 0`), and `φ(n) = n - 1`, `L²(φ⁻¹(Σ)) = L²(μ)` strictly contains `ran(C_φ)`. On `(Fin 2, Measure.count)` with `u = ![1, 0]` and `φ = id`, `C_{id}` is `M_u`-unitary and `ran(M_u) ≤ ran(C_{id})` yields `C_{id} ∘L C = M_u`, whereas no `C` satisfies `M_u ∘L C = C_{id}`.
   - *Repaired statements* (`isSemiUnitary_realMulOp_compOp_iff_unpacked`, `isSemiUnitary_compOp_compOp_iff`, `isSemiUnitary_compOp_compOp_iff_unpacked`, `isSemiUnitary_realMulOp_compOp_doublingMap_iff_ae_zero`, `isSemiUnitary_realMulOp_compOp_tentMap_iff_ae_zero`, `range_realMulOp_le_range_compOp_of_isSemiUnitary`): Retain both `J =ᵐ u` and `u · E^φ f =ᵐ[μ] u · f` (respectively `J =ᵐ √h_ψ` and `√h_ψ · E^φ f =ᵐ[μ] √h_ψ · f`) for all `f ∈ L²(μ)`, characterize `M_u`-unitarity for the doubling and tent maps exactly as `u =ᵐ[volume] 0`, and state the Douglas factorization as `∃ C, C_φ ∘L C = M_u`.

7. **Pull-back `σ`-algebra inclusion modulo `μ`-null sets (`e.a.tex`, Section 2, Remark 2.11 / `\label{rem1.12}`, lines 597–610, and Corollary 2.12, lines 614–620)**:
   - *Source statement*: Remark 2.11 and Corollary 2.12 state that `C_ψ`-unitarity of `C_φ` implies `ψ⁻¹(Σ) ⊆ φ⁻¹(Σ)` as a strict inclusion of `σ`-algebras.
   - *Counterexample* (`Papers.arxiv_2508_05042.exists_isSemiUnitary_compOp_not_comap_le`): On `(Fin 2, Measure.dirac 0)` with `ψ = id` and `φ = fun _ ↦ 0`, `C_ψ = I` is positive and `C_φ = I` is `C_ψ`-unitary, yet `{0} ∈ ψ⁻¹(Σ)` while `φ⁻¹(Σ) = ⊥`, so `ψ⁻¹(Σ) ⊈ φ⁻¹(Σ)`.
   - *Repaired statements* (`comap_le_null_of_isSemiUnitary_compOp`, `not_isSemiUnitary_compOp_of_not_comap_le_null`): `C_ψ`-unitarity of `C_φ` implies `ψ⁻¹(Σ) ⊆ φ⁻¹(Σ)` modulo `μ`-null sets: every `A ∈ ψ⁻¹(Σ)` agrees `μ`-almost everywhere with some `C ∈ φ⁻¹(Σ)`.

8. **Tent-map conditional expectation formula on `(1/2, 1]` (`e.a.tex`, Section 3, Example 3.2, line 709)**:
   - *Source statement*: Line 709 writes `E(f)(x) = \frac{1}{2}\{f(-x) + f(x)\}` for `x ∈ (1/2, 1]`.
   - *Counterexample* (`Papers.arxiv_2508_05042.tentMap_condExp_neg_counterexample`): Evaluating `(E(f) ∘ φ⁻¹)(y) = \frac{1}{2}\{f((1 - y)/2) + f((1 + y)/2)\}` at `y = φ(x) = 2x - 1` for `x ∈ (1/2, 1]` yields `(1 - (2x - 1))/2 = 1 - x`, not `-x`; for `f = 1_{[0, 1]}`, `E(1_{[0, 1]}) = 1` almost everywhere on `[0, 1]`, whereas `\frac{1}{2}\{1_{[0, 1]}(-x) + 1_{[0, 1]}(x)\} = 1/2` on `(1/2, 1]`.
   - *Repaired statements* (`condExpL2Op_tentMap_ae_eq`, `condExpL2Op_tentMap_ae_eq_symm`): `E(f)(x) = (f(x) + f(1 - x)) / 2` almost everywhere on `[0, 1]`.

9. **Introductory parenthetical `T = T^\sharp` vs `A`-self-adjointness `A T = T^* A` (`e.a.tex`, Section 1, line 229 vs Section 2, Theorem 2.1, lines 251–269)**:
   - *Source statement*: Section 1 (line 229) writes "`A`-selfadjointness (`T = T^\sharp`)", whereas Theorem 2.1 (lines 252–269) defines and uses `M_u`-self-adjointness as `⟨C_φ f, g⟩_{M_u} = ⟨f, C_φ g⟩_{M_u}`, i.e., `M_u C_φ = C_φ^* M_u`.
   - *Counterexample* (`Papers.arxiv_2508_05042.exists_isSemiSelfAdjoint_ne_semiAdjoint`): On `(Fin 2, Measure.count)` with `u = ![1, 0]` (`0 ≤ M_u`) and `φ = id`, `C_{id}` admits an `M_u`-adjoint and is `M_u`-self-adjoint (`M_u C_{id} = C_{id}^* M_u`), yet `M_u.semiAdjoint C_{id} = M_u ≠ C_{id}`.
   - *Repaired statement* (`isSemiSelfAdjoint_realMulOp_compOp_tfae`, `isSemiSelfAdjoint_realMulOp_compOp_iff_deformedInner`): Throughout Section 2, `A`-self-adjointness is `A ∘L T = T.adjoint ∘L A` (equivalently `IsSelfAdjoint (A ∘L T)`), matching Theorem 2.1.
