# Moduli Space of Connections on Rational Irregular Curves (`arXiv:2511.04561v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mattia Morbello, *Moduli space of connections on rational irregular curves*
(`arXiv:2511.04561v3`).

## Source & Attribution

- **Title**: *Moduli space of connections on rational irregular curves*
- **Author(s)**: Mattia Morbello
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2511.04561 (`arXiv:2511.04561v3`); arXiv math.AG
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, and corollary in
`main.tex` (up to `\end{document}`) is formalized inside
`namespace Papers.arxiv_2511_04561` and exported by `Papers/arxiv_2511_04561.lean`. Minor sign
and typographical discrepancies verified in `main.tex` are documented with machine-checked
counterexamples and repaired theorems in `## Formalization Notes` below.

## Module Overview

| Module | Paper Section | Key Contents & Declarations |
| :--- | :--- | :--- |
| `RationalCalculus.lean` | §§1.3, 2.2 | `SpectralData`, `benchmarkSpectralData`, `ModuliCurveM`, `GenericPVParams`, `hatK`, `pvOmegaZero`, `ratFuncDeriv`, `gaugeTransform`, `apparentGauge`, `connDiscriminant`, `doublePole_laurent_discriminant_eq`, `formresspec_sign_and_factor_counterexample` |
| `Jets.lean` | §§3, 3.1 | `RJetOnP1`, `rJetChartEquiv`, `rJetOneEquivTangentBundle`, `instMulActionPGLRJetOnP1`, `smul_rJetMk`, `rJetOne_smul_snd` |
| `ResidueCalculus.lean` | §§1.3, 2.2 | `ratFuncOneForm`, `connResAt`, `connDoublePoleAt`, `connAtInfty`, `pvOmegaZero_res_{zero,one,q,infty}`, `pvOmegaZero_doublePole_one` |
| `Connections.lean` | §1.1 | `LineBundleP1`, `Rank2BundleP1`, `Rank2MeromorphicConnection`, Proposition 1.1 (`covariantDeriv_cocycle_compat`, `gaugeTransform_eq_of_covariantDeriv_compat`), Birkhoff–Grothendieck (`Rank2BundleP1.exists_splitBundle_iso`, `LineBundleP1.isIso_of_degree_eq`) |
| `HorizontalSections.lean` | §1.2 | `IsHorizontalSectionOn`, `IsFundamentalMatrixOn`, Theorem 1.2 (`exists_fundamentalMatrixOn_starConvex`, `solutionMatrix_eq_mul_const_of_isPreconnected`), monodromy factorization (`exists_puncturedDisk_monodromy_factorization`, `exists_logarithmic_meromorphic_factorization`), Stokes sectors (`stokes_order_two_model`) |
| `ConnectionGauge.lean` | §1.3 | `HolomorphicGaugeEquiv`, `MeromorphicGaugeEquivConn`, Example 1 (`example_1_7_doublePole_gauge`, `exists_doublePole_principalPart_diag`), elementary transformations (`elmPlusMatrix`, `diagRatioPlus`), Proposition 1.3 (`prop_1_8_elmPlus`, `prop_1_8_elmMinus`) |
| `ConnectionFuchs.lean` | §1.3 | Residual spectral data (`IsGenericConnSpectralData`, `Rank2MeromorphicConnection.IsIrreducible`), Fuchs' relation (`fuchs_relation`), splitting gap bound (`splitting_gap_le_polarDegree_sub_two`, `splitBundle_classification_deg_four`) |
| `ConnectionSplitting.lean` | §1.3 | Parity-flip elementary transformations, Proposition 1.4 (`prop_1_13_exists_meromorphicGaugeEquiv_O_neg_one_O`: every meromorphic connection on `ℙ¹` with nonempty polar divisor is meromorphically gauge equivalent to one on `𝒪(-1) ⊕ 𝒪`) |
| `PVNormalForm.lean` | §§2.1–2.2 | Connections of `PV` type, Riccati foliation, Ohyama–Okamoto coordinate remark, apparent singularities, normal form `pvConnO0O2` |
| `PVConfluence.lean` | §2.3 | Riccati foliation (`riccatiForm`, `riccati_of_horizontal`), Okamoto divisor `okamotoDivisorPV`, Theorem 2.2 (`confl_zero_tendsto_iff`, `confl_one_tendsto_iff`, `confl_infty_tendsto_iff`, `confl_one_paper_typo_counterexample`) |
| `OkamotoSurface.lean` | §2.3 | Genuine 8-point blow-up `Bl8F2` of `HirzebruchSurface 2`, Okamoto divisor locus `okamotoDivisorSet`, Corollary 2.3 (`OkamotoModuliSpace`, `okamotoModuliSpaceEquiv`, `okamotoConnection`, `okamotoConnection_injective_of_isGeneric`, `corollary_2_3_okamotoModuliSpace`) |
| `MobiusAction.lean` | §3 | `mobiusPullback`, `pglPullback`, Lemma 3.1 (`pglPullback_pvOmegaZero`, `mobiusPullback_pvOmegaZero`) |
| `IrregularCurves.lean` | §3.1 | Definition (`IrregularCurve`), Remarks (`RationalIrregularCurve41`), `autO0O2Subgroup`, Proposition 3.2 (`openmodEquiv`, `openmodEquivCurve`) |
| `ConicModuli.lean` | §4.1 | `OpenModuliConicC`, `MarkedConic`, `pgl3_rigidity_fixing_ABC_tangentVec`, Lemma 4.1 (`openModuliConicC_equiv_markedConics`) |
| `BirationalCurvePhi.lean` | §4.1 | `P1ProdP1`, `OpenModuliCurveM`, rational map `φ` and `φ⁻¹`, Lemma 4.2 (`phiRestrict_iso_M`, `phiSchemeIso`) |
| `CurveBlowups.lean` | §4.1 | Blowups `X = Bl_{A,B,C,D}(ℙ²)` and `M̃ = Bl_{Q⁰∩B₀¹, Q¹∩B₀¹}(ℙ¹×ℙ¹)`, Lemmas 4.3–4.4 (`modC`, `lemma3`), `delPezzoForm 4` Picard lattice, `E_B`/`E_C` table swap verification |
| `CurveCompactification.lean` | §4.1 | Theorem 4.5 (`compbasis`), contraction `M̃ → M̄` of `A_∞`, chart isomorphism onto the affine quadric `xy = z²` |
| `CurveCompactificationA1.lean` | §4.1, Intro | Proposition 4.6 (`Msing`: `A₁` Du Val singularity and discrepancy `α = 0`), Introduction Theorem A (`intro_theorem_A`) |
| `StableNodalCurves.lean` | §4.2 | `IrregularCurve.IsStable`, `NodalCurve` (`TauCeti.NodalGluing`), branch-preserving `Aut` decomposition, `IrregularNodalCurve`, Example 2, all 8 boundary Möbius limits (`A₀, Q⁰, Q¹, Q^∞, B₀¹, B_∞⁰, B_∞^∞, Ā_∞`) |
| `BoundaryConnectionsZero.lean` | §4.3 | Boundary connection limits, constant-diagonal gauge normalizations, and nodal spectral data along `A₀`, `Q⁰`, `Q^∞`, and `B₀¹` |
| `BoundaryConnectionsInfty.lean` | §4.3 | Boundary connection limits, gauge normalizations, and nodal spectral data along `Q¹`, `B_∞⁰`, `B_∞^∞`, and `A_∞` (`±` branches), plus `A_∞` coordinate relations |
| `ExtensionBundle.lean` | §4.4, Intro | Extension divisor `D` on `M̃`, triviality on `Q⁰, Q¹, A_∞, Q^∞`, canonical contraction of `𝒜_∞` (`α = 0`), Introduction Theorem B (`intro_theorem_B`) |
| `ThreefoldContraction.lean` | §§4.4–4.5 | Contraction morphism `CompactThreefoldX → ContractedThreefoldXHat`, local `A₁ × 𝔸¹` chart ring isomorphism (`barMThreefoldChartRingEquiv`, `prop_4_24_contract_AInf_full`), `HirzebruchSurface n`, cocycle-derived `𝔽₁` and `𝔽₂` isomorphisms inside `CompactThreefoldX` (`surfaceA0EquivHirzebruch1`, `surfaceB01EquivHirzebruch1`, `surfaceBInf0EquivHirzebruch1`, `surfaceBInfInfEquivHirzebruch1`, `surfaceGenericTEquivHirzebruch2`) |
| `Symmetries.lean` | §4.6 | Order-16 Bäcklund symmetry group `D₄ × ℤ/2ℤ` generated by `Φ_{0,∞}, Ψ₀, Ψ₁, Ψ_∞`, Proposition 4.26, and Ohyama-conjugated Diarra–Loray symmetries |
| `BlowupSurfacesF1.lean` | §4.5, Intro | Genuine 4-point blow-up `Bl4F1` and 2+2 infinitely near blow-up `Bl2InfNearF1` of `HirzebruchSurface 1` (`𝔽₁`), blow-down projections `bl4F1Proj` / `bl2InfNearF1Proj`, and canonical surjectivity/injectivity away from centers |
| `ThreefoldBlowup.lean` | §4.5, Intro | Unpunctured 7-chart blow-up `BlowupThreefoldXTilde` of `CompactThreefoldX` along the closed special sections in `𝒬⁰, 𝒬¹, 𝒬^∞, 𝒜_∞` (2-stage on `𝒬¹`), blow-down `xTildeProj`, strict-transform divisor `okamotoThreefoldDivisorSet`, genuine `CompactModuliSpace`, and `moduliFibration` |
| `ThreefoldFibers.lean` | §4.5, Intro | Fiber over `t = 0`: `fiberZero_eq_union`, nonempty intersection `𝒜₀ ∩ ℬ₀¹`, full-preimage surface isomorphisms `xTildeA0EquivBl4F1` (`Bl₄(𝔽₁)`) and `xTildeB01EquivBl2InfNearF1` (`Bl₂₊₂(𝔽₁)`), and surviving exceptional-line witnesses over `A₀ ∩ Q⁰`, `A₀ ∩ Q^∞`, and `B₀¹ ∩ Q¹` |
| `ThreefoldFibersInfty.lean` | §4.5, Intro | Fiber over `t = ∞`: `fiberInfty_eq_union`, all four nonempty boundary intersections `ℬ_∞^{0,∞} ∩ ℱ_∞^±`, full-preimage surface isomorphisms `xTildeBInf0EquivBl4F1` and `xTildeBInfInfEquivBl4F1` (`Bl₄(𝔽₁)`), exceptional ruled surfaces `excFInfPlusEquivP1ProdP1` / `excFInfMinusEquivP1ProdP1`, and surviving exceptional-line witnesses |
| `ModuliCompactification.lean` | §4.5, Intro | Generic fiber isomorphism `fiberOverCStarEquivOkamoto` (`π⁻¹(t) ≃ OkamotoModuliSpace κ t`), Hirzebruch/Okamoto lattice invariants, threefold Okamoto divisor, `theorem_4_25_specialFiber_blowupCount_counterexample`, Introduction Theorems C & D, Theorem 4.25 (`theorem_4_25_fibration`), and joint intended-domain witness `joint_main_theorems_benchmark_witness` |

## Key Formalized Results

- **Introduction Theorem A (`intro_theorem_A`)** & **Theorem 4.5 / Proposition 4.6:** birational
  identification of the open curve moduli space `ℳ` with a blowup of `ℙ¹ × ℙ¹`, compactification
  `M̄` with an isolated strictly canonical `A₁` Du Val singularity (`α = 0`).
- **Introduction Theorem B (`intro_theorem_B`)** & **Section 4.4 Propositions (`prop_4_24_contract_AInf_full`):**
  unique extension of the affine `ℂ`-bundle `Con^V_Θ → ℳ` to a ruled `ℙ¹`-bundle over `M̃`,
  explicit contraction of `𝒜_∞` with local `A₁ × 𝔸¹` chart ring and discrepancy `α = 0`.
- **Corollary 2.3 (`corollary_2_3_okamotoModuliSpace`):** genuine 8-point blow-up
  `Bl₈(𝔽₂) \ Ok^V` (`OkamotoModuliSpace`) parametrizing PV connections at fixed `t ∈ ℂˣ`
  injectively via `okamotoConnection`.
- **Introduction Theorems C & D (`intro_theorem_C`, `intro_theorem_D`)** & **Theorem 4.25
  (`theorem_4_25_fibration`):** unpunctured blown-up threefold `BlowupThreefoldXTilde` over
  `CompactThreefoldX`, compactified moduli space `Con̄^V_Θ = X̃ \ (⋃ Q̃^i ∪ W̃ ∪ Ẽ^± ∪ Ã_∞)` fibered
  over `ℙ¹` with generic fibers isomorphic to `OkamotoModuliSpace` (`Bl₈(𝔽₂) \ Ok^V`), cocycle-derived
  pre-blowup `𝔽₁` and `𝔽₂` identifications in `CompactThreefoldX`, post-blowup full-preimage
  `Bl₄(𝔽₁)` / `Bl₂₊₂(𝔽₁)` and `ℱ_∞^± ≃ ℙ¹ × ℙ¹` identifications in `BlowupThreefoldXTilde`, and
  nonempty special-fiber boundary intersections over `0` and `∞`.
- **Joint Non-Vacuity (`joint_main_theorems_benchmark_witness`):** simultaneous instantiation of
  all headline theorems on `benchmarkSpectralData` at `(t = 1, q = 2, pHat = 0)`.

## Formalization Notes

During formalization of `main.tex` (`arXiv:2511.04561v3`), ten
minor sign, coefficient, blow-up center count, or table-transcription discrepancies were identified,
verified via machine-checked counterexamples under standard Lean axioms, and repaired so all
downstream results are proved cleanly:

1. **Double-pole Laurent discriminant formula (`main.tex:507-510`, `arXiv:2511.04561v3`):**
   Line 507 prints the `(x - a)⁻³` coefficient of `((α₂ (x - a)⁻² + α₁ (x - a)⁻¹ + O(1))²)` as
   `α₁ α₂` (omitting the factor `2`) and line 510 prints `α₁ = -c₃ / (2 √c₄)`. Squaring gives
   `c₄ = α₂²` and `c₃ = 2 α₁ α₂`, hence `α₁ = c₃ / (2 α₂)` and `4 c₄ α₁² = c₃²`.
   - Counterexample: `Papers.arxiv_2511_04561.formresspec_sign_and_factor_counterexample` (`RationalCalculus.lean`)
   - Repaired identity: `Papers.arxiv_2511_04561.doublePole_laurent_discriminant_eq` (`RationalCalculus.lean`)

2. **Riccati matrix-entry typo (`main.tex:575`, `arXiv:2511.04561v3`):**
   Line 575 prints the `2 × 2` connection matrix with `ω₁₂` repeated in the `(2, 1)` and `(2, 2)`
   entries (`[[ω₁₁, ω₁₂], [ω₁₂, ω₁₂]]`) instead of `[[ω₁₁, ω₁₂], [ω₂₁, ω₂₂]]`, whereas the
   adjacent Riccati equation correctly uses `ω₁₂ y² + (ω₁₁ - ω₂₂) y - ω₂₁`. Using the intended
   `[[ω₁₁, ω₁₂], [ω₂₁, ω₂₂]]` matrix and column projectivization `y = y₂ / y₁` for
   `d (y₁, y₂)ᵀ = -Ω (y₁, y₂)ᵀ`, `riccatiForm` matches Proposition 2.1 consistently.
   - Counterexample: `Papers.arxiv_2511_04561.riccati_line575_typo_counterexample` (`PVConfluence.lean`)
   - Repaired statement: `Papers.arxiv_2511_04561.riccati_of_horizontal` (`PVConfluence.lean`)

3. **Okamoto divisor multiplicity on `F̃₁` (`main.tex:676`, `arXiv:2511.04561v3`):**
   Line 676 prints the anticanonical Okamoto divisor on `Bl₈(𝔽₂)` with coefficient `1` on `[F̃₁]`
   instead of `2`, giving self-intersection `-2` rather than `0`. The anticanonical class `-K`
   carries coefficient `2` on `[F̃₁]` (same support).
   - Counterexample: `Papers.arxiv_2511_04561.okamotoDivisorPVPaper_ne_neg_canonical` (`PVConfluence.lean`)
   - Repaired statement: `Papers.arxiv_2511_04561.okamotoDivisorPV_eq_neg_canonical` (`PVConfluence.lean`)

4. **Confluence at `x = 1` in Theorem 2.2 (`main.tex:699-700`, `arXiv:2511.04561v3`):**
   Lines 699–700 write `(β, γ) = (-κ₁, t)` for the second branch as `q → 1`, whereas Figure `F2`
   (`image29.jpeg`) correctly shows slope `[1 : t - κ₁]`. At `(-κ₁, t)` with `t ∈ ℂˣ`,
   `Res_{q=1}(K̂) = -t² ≠ 0`; the exact vanishing locus is `(β, γ) = (0, 0)` or `(t - κ₁, t)`.
   - Counterexample: `Papers.arxiv_2511_04561.confl_one_paper_typo_counterexample` (`PVConfluence.lean`)
   - Repaired statement: `Papers.arxiv_2511_04561.confl_one_tendsto_iff` (`PVConfluence.lean`)

5. **Boundary-curve correspondence table for `E_B` and `E_C` (`main.tex:924-928`, `arXiv:2511.04561v3`):**
   The summary table prints `E_B ⇝ Q^∞` and `E_C ⇝ Q⁰`, swapping the images proved at line 899
   (`φ̃(E_B) = Q⁰`, `φ̃(E_C) = Q^∞`).
   - Counterexamples: `Papers.arxiv_2511_04561.phiTilde_curveEB_ne_mtQInf`, `Papers.arxiv_2511_04561.phiTilde_curveEC_ne_mtQ0` (`CurveBlowups.lean`)
   - Repaired statements: `Papers.arxiv_2511_04561.phiTilde_curveEB_eq_mtQ0`, `Papers.arxiv_2511_04561.phiTilde_curveEC_eq_mtQInf` (`CurveBlowups.lean`)

6. **Example 2 Möbius normalization & `Q⁰` derivative limit (`main.tex:972, 1000`, `arXiv:2511.04561v3`):**
   Line 972 asks for a Möbius map fixing `0`, fixing `1` with unit derivative `Df(1) = 1`, and
   sending `q ↦ ∞` (impossible for `q ∉ {0, 1}`), and line 1000 writes `lim_{q→0} Df_{Q⁰}(1) · t = 1`
   for `f_{Q⁰}(x) = x / (x - q)`, whereas `f'_{Q⁰}(1) · t = -q t / (1 - q)² → 0`.
   - Counterexamples: `Papers.arxiv_2511_04561.example48_no_fix_zero_one_tangent`, `Papers.arxiv_2511_04561.fQ0_deriv_limit_ne_one` (`StableNodalCurves.lean`)
   - Repaired statements: `Papers.arxiv_2511_04561.fQ0_deriv_limit_zero`, `Papers.arxiv_2511_04561.curveOverQ0_isStable` (`StableNodalCurves.lean`)

7. **Boundary connection limit typos on `B₀¹` and `A_∞` (`main.tex:1210, 1323, 1358, 1389`, `arXiv:2511.04561v3`):**
   Line 1210 prints `A / (X - 1)²` for `B / (X - 1)²`; lines 1323 and 1389 carry a sign slip in
   `P_∞⁻` on the `A_∞` `-` branch, and line 1358 prints `κ` for `κ₁`. The repaired coordinate
   `coordPInfMinus` satisfies `pHat = -P_∞⁻ (q - 1)² + q / T - κ₁ (q - 1)`, yielding finite
   pullback limits matching `coord_relations_AInf`.
   - Counterexample: `Papers.arxiv_2511_04561.aInf_minus_paper_typo_counterexample` (`BoundaryConnectionsInfty.lean`)
   - Repaired statements: `Papers.arxiv_2511_04561.tendsto_omegaB01Pullback` (`BoundaryConnectionsZero.lean`), `Papers.arxiv_2511_04561.coordPInfMinus` (`BoundaryConnectionsInfty.lean`)

8. **Extension-bundle divisor arithmetic and canonical class sign (`main.tex:1428, 1449, 1465, 1479`, `arXiv:2511.04561v3`):**
   Line 1428 prints `B₀⁰` for `B₀¹` (self-corrected at line 1435); line 1449 writes
   `(D · Q¹) = -2 + 0 + 0 + 2 = 0` instead of `-1 + 0 + 0 + 1 = 0`; line 1465 writes `P⁰ = -κ₀`
   for `P⁰ = -pHat / (q - 1)²` at `q = 0, pHat = -κ₀` (which evaluates to `+κ₀`); and line 1479
   drops the leading minus sign in `K_{M̃} = -2(Q⁰ + A₀) - B₀¹ - B_∞⁰ + B_∞^∞` (cf. line 936).
   - Counterexamples: `Papers.arxiv_2511_04561.picMTildeCanonical_ne_line1479_typo` (`ExtensionBundle.lean`), `Papers.arxiv_2511_04561.boundaryP0_sign_counterexample` (`Symmetries.lean`)
   - Repaired statements: `Papers.arxiv_2511_04561.picMtAInf_eq_linEquiv`, `Papers.arxiv_2511_04561.picMTildeForm_divRaw_Q1_terms`, `Papers.arxiv_2511_04561.picXIntersectS0Curve_canonical_AInf` (`ExtensionBundle.lean`)

9. **Coordinate-symbol mismatch and stray quantifier in Section 4.6 symmetries (`main.tex:1524-1534`, `arXiv:2511.04561v3`):**
   Lines 1524–1526 write the rational Diarra–Loray Bäcklund symmetries using the symbol `pHat`
   instead of the Ohyama–Okamoto momentum `z = -pHat / (q (q - 1)²)` of Remark line 641; applied
   literally to `pHat`, `Ψ₀` maps `pHat = 0` to `-κ₀ / q` (singular at `q = 0`) instead of
   exchanging `pHat = 0` and `pHat = α q - κ₀`. Also line 1532 appends a stray "for all `a = 0, 1, ∞`".
   Conjugating by `ohyamaCoordEquiv` produces the exact order-16 group `D₄ × ℤ/2ℤ`.
   - Counterexample: `Papers.arxiv_2511_04561.psi0_literal_curve_counterexample` (`Symmetries.lean`)
   - Repaired statements: `Papers.arxiv_2511_04561.psi0DL`, `Papers.arxiv_2511_04561.prop_4_26_symmetry_group` (`Symmetries.lean`)

10. **Special-fiber blow-up center counts in Theorem 4.25 and Introduction Theorem D (`main.tex:296-299, 1505-1508`, `arXiv:2511.04561v3`):**
    Before blowing up, all four boundary surfaces `𝒜₀, ℬ₀¹, ℬ_∞⁰, ℬ_∞^∞` inside
    `X = ℙ(𝒪 ⊕ 𝒪_{M̃}(D))` are isomorphic to `𝔽₁` (`D · C = 1`, `K² = 8`, matching the proof at
    lines 1511–1518). Lines 296–299 and 1505–1508 describe their post-blow-up strict transforms in
    `X̃` as `𝒜₀ ≅ 𝔽₁` and `ℬ₀¹, ℬ_∞⁰, ℬ_∞^∞ ≅ Bl₂(𝔽₁)` (`K² = 6`). In the unpunctured threefold
    blow-up `X̃` along all closed special sections in `𝒬⁰, 𝒬¹, 𝒬^∞` (two-stage on `𝒬¹`) and `𝒜_∞`,
    each of the four surfaces meets four blow-up centers (`K² = 4`): `𝒜₀` meets two sections on
    `𝒬⁰` and two on `𝒬^∞` (`Bl₄(𝔽₁)`), `ℬ₀¹` meets the two two-stage sections on `𝒬¹`
    (`Bl₂₊₂(𝔽₁)`), and `ℬ_∞⁰` (resp. `ℬ_∞^∞`) meets two sections on `𝒬⁰` (resp. `𝒬^∞`) plus two
    on `𝒜_∞` (`Bl₄(𝔽₁)`). Both the pre-blow-up `𝔽₁` isomorphisms in `CompactThreefoldX` and the
    exact post-blow-up `Bl₄(𝔽₁)` / `Bl₂₊₂(𝔽₁)` isomorphisms in `BlowupThreefoldXTilde` are proved.
    - Counterexample: `Papers.arxiv_2511_04561.theorem_4_25_specialFiber_blowupCount_counterexample` (`ModuliCompactification.lean`)
    - Repaired statements: `Papers.arxiv_2511_04561.theorem_4_25_fibration`, `Papers.arxiv_2511_04561.intro_theorem_D` (`ModuliCompactification.lean`)
