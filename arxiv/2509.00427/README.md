# A New Approach in Constructing Isogenies of Elliptic Curves in Characteristic Three

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Marius Băloi's preprint *A new approach in constructing isogenies of elliptic curves in characteristic three* (`arXiv:2509.00427v1`, submitted 2025-08-30).

## Source & Attribution

- **Title**: *A new approach in constructing isogenies of elliptic curves in characteristic three*
- **Author(s)**: Marius Băloi
- **Copyright**: Copyright © 2025 Marius Băloi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.00427 (`arXiv:2509.00427v1`, 2025-08-30); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source scope**: Covers the complete compiled body of `art_MB.tex` (lines 1–719, up to `\end{document}`; uncompiled draft material after `\end{document}` and `%`-commented blocks are excluded; the source contains no figures).
- **Statement refinements**: Several formulas and remarks in `art_MB.tex` require minor algebraic or domain corrections (for example, `k^3 + A k = c^2 B α_1^2 - B` in Theorem 2.1(a), `β ∈ V₂ ∩ (1 / X) K[[X]]` and the `β_{-1} = 0` branch in Theorem 2.1(b), and `c_0^3 + c_0 = 0` / `c_0^3 + c_0 = 1` in Examples 1 and 4). All repaired statements are proved in `FormalEndomorphisms.lean` and `WorkedExamples.lean`, and compiling counterexamples to the unedited statements on genuine elliptic-curve, isogeny, and Laurent-series carriers are proved in `Errata.lean` and documented under `## Formalization Notes` below.

## Formalization Notes

Every discrepancy below is backed by a compiling counterexample on canonical elliptic-curve, isogeny, rational-function, and Laurent-series carriers in `Papers/arxiv_2509_00427/Errata.lean` (`art_MB.tex`, `arXiv:2509.00427v1`, lines 1–719):

1. **Pole Order of Separable Isogenies at `X = 0` (`art_MB.tex` Section 1, L194)**:
   - *Source statement*: After writing a separable isogeny in affine coordinates as `(η(x), c y η'(x))`, `art_MB.tex` L194 states that if `η` is a separable isogeny, "it is unramified everywhere, hence in particular it must have at most poles of order at most one", and defines a formal isogeny as a solution `η ∈ (1 / X) K[[X]]` of Eq. (4).
   - *Mathematical analysis*: For a separable isogeny, the finite poles of `η(x)` occur at the `x`-coordinates of affine kernel points and have order `1` (at `2`-torsion kernel points) or `2` (at non-`2`-torsion kernel points, which occur in opposite pairs `(x_0, ±y_0)`). Whenever `B ≠ 0`, the affine points `(0, ±√B)` are non-`2`-torsion points on `Y^2 = X^3 + A X + B`; if a separable endomorphism `φ` contains `(0, ±√B)` in its kernel, its `x`-coordinate rational function `η(X)` vanishes in the denominator at `X = 0` with multiplicity `2`, giving a double pole at `X = 0` (`η ∉ (1 / X) K[[X]]`).
   - *Counterexample (`Papers.arxiv_2509_00427.erratum_L194_separable_isogeny_double_pole`)*: Over `K = 𝔽₃` (`ZMod 3`) on `E : Y^2 = X^3 + X + 1` (`A = 1`, `B = 1 ≠ 0`, `IsElliptic`), for `π = frobeniusIsogeny E`, `φ = π - 1` is a nonzero separable isogeny with `φ.xRatFunc = (X^4 + X^3 + X^2 + 2 X + 2) / (X^3 + 2 X^2)`, whose Laurent expansion at `X = 0` has coefficient `1 ≠ 0` at `X⁻²`, so `φ.xRatFunc ∉ (1 / X) 𝔽₃[[X]]`.
   - *Formalization treatment*: `IsSeparableFormalEndomorphism` (`Defs.lean`) retains `IsInPoleOneSubmodule η` (`η ∈ (1 / X) K[[X]]`) faithfully as part of the definition of a separable formal endomorphism, and `isSeparableFormalEndomorphism_of_isogeny` explicitly includes the hypothesis `IsInPoleOneSubmodule (φ.xRatFunc : K⸨X⸩)`.

2. **Compatibility Condition in Theorem 2.1(a) for `B ≠ 0` (`art_MB.tex` L340 & L425)**:
   - *Source statement*: For `B ≠ 0`, Theorem 2.1(a) (`art_MB.tex` L340; repeated in the proof at L425) states the compatibility condition as `∃ k ∈ K, k^3 + k = c^2 B α_1 - B`, where `α = α_1 X + α_4 X^4 + …`.
   - *Mathematical analysis*: In Eq. (19) (`art_MB.tex` L422), `ψ = c^2 (X^3 + A X + B) ((α - β) / X)^2 - α^3 - β^3 - A α - A β - B`. Since `α ∈ X K[[X]]` and `β ∈ X^2 K[[X]]`, evaluating at `X = 0` gives `((α - β) / X)(0) = α_1` and therefore `ψ(0) = c^2 B α_1^2 - B`. By Lemma 1.1 (Eq. (9), L277), `γ^3 + A γ = ψ` has a solution in `V₀ ∩ K[[X]]` if and only if `k^3 + A k = ψ(0) = c^2 B α_1^2 - B` has a solution `k ∈ K`. Both the factor `A` on `k` and the square on `α_1` were omitted in the printed statement.
   - *Counterexamples (`Papers.arxiv_2509_00427.erratum_L340_paper_compat_necessity` and `Papers.arxiv_2509_00427.erratum_L340_paper_compat_sufficiency`)*: Over `K = 𝔽₉` with `A = 1`, `B ∈ 𝔽₉ \ 𝔽₃` (`B ≠ 0`), `c = 1`, `α = 2 X`, the repaired condition `k^3 + k = 4 B - B = 0` holds at `k = 0`, whereas `k^3 + k = 2 B - B = B` has no solution in `𝔽₉`. Conversely, over `K = 𝔽₃` with `A = 2`, `B = 1`, `c = 1`, `α = 0`, `k^3 + k = 2` holds at `k = 1`, whereas `k^3 + 2 k = 2` has no root in `𝔽₃`.
   - *Formalization treatment*: `CompatCondBNeZero` (`FormalEndomorphisms.lean`) states `∃ k : K, k ^ 3 + A * k = c ^ 2 * B * (α.coeff 1) ^ 2 - B`.

3. **Domain of `β` and Omitted `β_{-1} = 0` Branch in Theorem 2.1(b) (`art_MB.tex` L343 & L448)**:
   - *Source statement*: For `B = 0`, Theorem 2.1(b) (`art_MB.tex` L343) requires `β ∈ (1 / X) V₂`, and its proof at L448 deduces from `c^2 A β_{-1}^2 - β_{-1}^3 = 0` (Eq. (21)) and `β_{-1} = A / c^2 - A α_1` (Eq. (20)) that `β_{-1} = c^2 A` and `α_1 = (c^4 - 1) / (2 c^2)` (with `a_2` written for `β_2` in Eq. (23) at L453).
   - *Mathematical analysis*: Multiplying `V₂` by `1 / X` shifts exponents by `-1` into `V₁` rather than intersecting `V₂` with `(1 / X) K[[X]]`, and for `A, c ≠ 0`, `c^2 A β_{-1}^2 - β_{-1}^3 = 0` has two roots: `β_{-1} = c^2 A` and `β_{-1} = 0` (`α_1 = c⁻²`), realized in Worked Example 2.
   - *Counterexamples (`Papers.arxiv_2509_00427.erratum_L343_invX_V2_not_V2` and `Papers.arxiv_2509_00427.erratum_L448_missing_zero_branch`)*: Verify `X⁻¹ · X^2 = X ∉ V₂`, `X⁻¹ ∈ V₂ \ (1 / X) V₂`, and that Example 2 (`A = -1`, `B = 0`, `c = 1`, `η = X`) is a separable formal endomorphism with `β_{-1} = 0 ≠ c^2 A`.
   - *Formalization treatment*: `space_part_b_forward`, `space_part_b_backward`, and `space_part_b_construct` (`FormalEndomorphisms.lean`) use `β ∈ subspaceV2 K ∧ IsInPoleOneSubmodule β`, state `CompatC4` with `β.coeff 2`, and establish the full two-branch equivalence `compatC2_iff_branch`.

4. **Initial-Condition Sign in Worked Examples 1 and 4 (`art_MB.tex` L600, L610–L611 & L692)**:
   - *Source statement*: In Example 1 (`Y^2 = X^3 + X + 1` over `𝔽₃`, `A = B = 1`, `α = X`, `c = 1`), `art_MB.tex` L600 writes `c_0^3 - c_0 = 0` and concludes at L610–L611 that `(x, y) ↦ (x + c_0, y)` for `c_0 ∈ {0, 1, 2}` are formal and actual isogenies; in Example 4 (`Y^2 = X^3 + X + 2` over `𝔽₉`, `A = 1`, `B = 2`, `c = 1`), L692 similarly writes `c_0^3 - c_0 = 0` before choosing `c_0 = 2`.
   - *Mathematical analysis*: Since `A = 1`, Eq. (9) gives `c_0^3 + c_0 = ψ(0)`: in Example 1 (`ψ(0) = 0`), `c_0^3 + c_0 = 0` holds in `𝔽₃` only for `c_0 = 0` (the identity map), while over `𝔽₉` it holds for `c_0 ∈ {0, ±i}` (`i^2 = -1`); in Example 4 (`ψ(0) = -2 = 1`), `c_0^3 + c_0 = 1` holds for `c_0 = 2` (and `2 ± i` in `𝔽₉`), not `c_0 ∈ {0, 1}`.
   - *Counterexamples (`Papers.arxiv_2509_00427.erratum_L600_example1_c0_one_two` and `Papers.arxiv_2509_00427.erratum_L692_example4_c0_zero_one`)*: Prove that `X + 1` and `X + 2` on `Y^2 = X^3 + X + 1` over `𝔽₃` are neither separable formal endomorphisms nor `x`-coordinates of isogenies, and that `c_0 ∈ {0, 1}` in Example 4 yield no separable formal endomorphism with `α`-part `X^{10} / (X^9 + X^3 - 1)`.

5. **Rational Curve Morphisms vs. Isogenies in Worked Example 3 (`art_MB.tex` L677)**:
   - *Source statement*: In Example 3 (`Y^2 = X^3 - X` over `𝔽₃`, `β = -1 / X`, `c = 1`, `η = -1 / X + c_0`), `art_MB.tex` L677 states that `(x, y) ↦ (-1 / x + c_0, y / x^2)` "are also rational isogenies".
   - *Mathematical analysis*: While `(x, y) ↦ (-1 / x + c_0, y / x^2)` satisfies `Y^2 = X^3 - X` on `x ≠ 0` (`example3_rational_morphism` in `WorkedExamples.lean`), it sends the point at infinity `Ω = [0 : 1 : 0]` to `(c_0, 0)` rather than `Ω` (for `c_0 = 0`, it is translation by `(0, 0)`), so it is a rational morphism of curves rather than a group-homomorphism isogeny (`deg(num(x_φ)) ≤ 1 = deg(denom(x_φ))`).
   - *Counterexample (`Papers.arxiv_2509_00427.erratum_L677_example3_not_isogeny`)*: Proves that for every `c_0 ∈ 𝔽₃`, `-1 / X + c_0 ≠ φ.xRatFunc` for any `φ : TauCeti.Isogeny E₂ E₂`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_00427.lean` | Umbrella module exporting all submodules below |
| `Papers/arxiv_2509_00427/Defs.lean` | Characteristic-3 Weierstrass normal forms (`WNF1` and `WNF2`), `RatFunc.deriv` / `LaurentSeries.derivative` compatibility, separable isogeny coordinates `(η(x), c y η'(x))` and functional equation Eq. (4), `(1 / X) K[[X]]`, `IsSeparableFormalEndomorphism`, and `IsPlaneCubicPoint` (`E_c`) |
| `Papers/arxiv_2509_00427/LaurentSplitting.lean` | Subspaces `V₀`, `V₁`, `V₋₁` (`V₂`), direct-sum decomposition `K((X)) = V₁ ⊕ V₋₁ ⊕ V₀`, explicit derivative projections Eq. (7) and rationality equivalence, Hensel lemma (Lemma 1.1), and Remarks 1 and 2 |
| `Papers/arxiv_2509_00427/FormalEndomorphisms.lean` | Section 2.1 Lemma 2.1 / Eq. (16) (`V₁ ↔ V₂`), Section 2.2 `ψ`-series derivative identity (`ψ ∈ V₀`), Theorem 2.1 parts (a) (`B ≠ 0`) and (b) (`B = 0`, compatibility relations Eqs. (20)–(23)), and the Section 2.3 constructive algorithm |
| `Papers/arxiv_2509_00427/WorkedExamples.lean` | Section 3 Worked Examples 1–4 over `𝔽₃` (`ZMod 3`) and `𝔽₉` (`GaloisField 3 2`), including `𝔽₉` automorphisms in Example 1, Artin–Schreier translations via `variableChangeIsogeny` in Example 2, rational morphism identities in Example 3, and identification of Example 4 with `[2]` (`mulByIntIsogenyOfNeZero`) |
| `Papers/arxiv_2509_00427/Errata.lean` | Compiling counterexamples on canonical carriers for statement discrepancies in `art_MB.tex` |

## Statement Correspondence

All declarations live in `namespace Papers.arxiv_2509_00427`:

- **Section 1 (`WNF1`, `WNF2`, separable isogenies, formal endomorphisms; `art_MB.tex` L155–L195)**:
  - `shortCurve_Δ_of_char_three`, `isElliptic_shortCurve_iff_of_char_three`, `wnf2Curve_j_ne_zero_of_char_three` (`Defs.lean`)
  - `coe_ratFunc_deriv`, `separable_isogeny_coords_and_eq`, `IsInPoleOneSubmodule`, `IsSeparableFormalEndomorphism`, `isSeparableFormalEndomorphism_of_isogeny` (`Defs.lean`)
- **Section 1.1 (Eqs. (5)–(7), rationality equivalence; `art_MB.tex` L235–L268)**:
  - `subspaceV0`, `subspaceV1`, `subspaceV2`, `alphaPart`, `betaPart`, `gammaPart`, `alphaPart_add_betaPart_add_gammaPart`, `subspaceV1_sup_subspaceV2_sup_subspaceV0`, `alphaPart_eq_deriv`, `betaPart_eq_deriv`, `gammaPart_eq_deriv`, `isRational_iff_parts_rational` (`LaurentSplitting.lean`)
- **Section 1.2 (Lemma 1.1, Remarks 1 and 2; `art_MB.tex` L270–L313)**:
  - `IsPowerSeries`, `detgammaSeries`, `detgamma_exists_iff`, `detgamma_unique`, `detgamma_unique_of_coeff_zero_eq` (`LaurentSplitting.lean`)
  - `remark1Series`, `remark1Series_equation`, `remark1Series_not_rational`, `remark2_no_laurent_sol` (`LaurentSplitting.lean`)
- **Section 2 & 2.1–2.2 (Theorem 2.1, Lemma 2.1 / Eq. (16), `ψ ∈ V₀`, Eqs. (20)–(23); `art_MB.tex` L326–L456)**:
  - `IsPlaneCubicPoint`, `IsPowerSeriesTriple` (`Defs.lean`)
  - `separableFormalEndomorphism_wond`, `wondBeta`, `wondAlpha`, `wond_beta_of_alpha`, `wond_alpha_of_beta` (`FormalEndomorphisms.lean`)
  - `psiSeries`, `psiSeries_deriv_eq_zero`, `psiSeries_mem_V0`, `planeCubicEq2_iff_psiSeries` (`FormalEndomorphisms.lean`)
  - `CompatCondBNeZero`, `space_part_a_forward`, `space_part_a_backward`, `space_part_a_construct`, `exists_separableFormalEndomorphism_iff_compatCondBNeZero` (`FormalEndomorphisms.lean`)
  - `CompatC1`, `CompatC2`, `CompatC3`, `CompatC4`, `compatC2_iff_branch`, `space_part_b_forward`, `space_part_b_backward`, `space_part_b_construct`, `exists_separableFormalEndomorphism_B_zero_iff` (`FormalEndomorphisms.lean`)
- **Section 2.3 (Constructive algorithm; `art_MB.tex` L562–L579)**:
  - `AlgorithmCompat`, `algorithmEndomorphism`, `algorithmEndomorphism_spec`, `exists_algorithmEndomorphism_of_separableFormalEndomorphism` (`FormalEndomorphisms.lean`)
- **Section 3 (Worked Examples 1–4; `art_MB.tex` L581–L700)**:
  - Example 1: `example1_wond_sol`, `example1_formal_classification_char_three`, `example1_formal_classification`, `example1_galoisField_automorphisms` (`WorkedExamples.lean`)
  - Example 2: `example2_wond_sol`, `example2_formal_endomorphisms`, `example2_actual_isogenies` (`WorkedExamples.lean`)
  - Example 3: `example3_wond_sol`, `example3_formal_endomorphisms`, `example3_rational_morphism` (`WorkedExamples.lean`)
  - Example 4: `example4Beta`, `example4Alpha`, `example4Gamma`, `example4Eta`, `example4_wond`, `example4_gamma_and_eta_sum`, `example4_compat_solutions`, `example4_deriv`, `example4_formal_endomorphism`, `example4_eq_mulByInt_two` (`WorkedExamples.lean`)
