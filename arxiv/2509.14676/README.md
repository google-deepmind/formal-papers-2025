# Spectral Barron spaces arising from quantum harmonic analysis

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records one mathematical statement discrepancy and accompanying minor display notes
in the compiled LaTeX source `qBarron_spaces.tex`
(`arXiv:2509.14676v2`), together with the compiling counterexample and amended theorem in Lean 4,
as well as a standing topological hypothesis added for measure-theoretic arguments.

### 1. Section 3 Composition Algebra Estimate Without Subadditivity of `γ` (`qBarron_spaces.tex` lines 308–333)

- **Source location**: Section 3, Theorem 3.8 (composition theorem and proof),
  `qBarron_spaces.tex`, lines 308–333 (`arXiv:2509.14676v2`).
- **Note**: On lines 210–221, the frequency weight $\gamma \colon \widehat{G} \to (0, \infty)$
  is assumed only to be measurable and strictly positive. In the composition theorem on lines
  308–311, it is claimed that for every $s \ge 0$ and all $S, T \in \mathfrak{B}^s_\gamma(H)$,
  $ST \in \mathfrak{B}^s_\gamma(H)$ and
  $$\|ST\|_{\mathfrak{B}^s_\gamma(H)} \le 2^{\frac{s}{2}}\|S\|_{\mathfrak{B}^s_\gamma(H)}\|T\|_{\mathfrak{B}^s_\gamma(H)}.$$
  The proof on line 320 invokes Peetre's inequality to bound
  $(1 + \gamma(\xi)^2)^{s/2} \le 2^{s/2}(1 + \gamma(\eta)^2)^{s/2}(1 + \gamma(\xi - \eta)^2)^{s/2}$,
  which presupposes subadditivity $\gamma(\xi + \eta) \le \gamma(\xi) + \gamma(\eta)$ on
  $\widehat{G}$ (written multiplicatively as $\gamma(\xi \eta) \le \gamma(\xi) + \gamma(\eta)$ on
  `PontryaginDual G`).
  - At $s = 0$, the result holds unconditionally under the standing assumptions
    (`memSpectralBarron_zero_comp`, `spectralBarronZeroMul`, `norm_spectralBarronZeroMul_le`).
  - For $s > 0$, without subadditivity of $\gamma$, the norm inequality fails even under all
    standing hypotheses of the paper. On $G = \mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/3\mathbb{Z}$
    (`QuantumHarmonic.FiniteWeylPhase`) and $H = \mathbb{C}^3$ (`EuclideanSpace ℂ (ZMod 3)`) with
    the discrete clock-and-shift Weyl Heisenberg representation `QuantumHarmonic.clockShiftOp`,
    Plancherel–Weyl dual Haar measure `clockShiftDualMeasure`, $s = 2$, and the measurable strictly
    positive inversion-symmetric weight $\gamma = \mathrm{nonSubadditiveClockShiftWeight}$ taking
    value $10$ at $\xi_{(1, 1)}$ and its inverse $\xi_{(2, 2)}$ and $1$ elsewhere, the normalized
    point-mass shift operators $S = U_{\xi_{(1, 0)}}$ and $T = U_{\xi_{(0, 1)}}$ satisfy
    $\|S\|_{\mathfrak{B}^2_\gamma} = 2$ and $\|T\|_{\mathfrak{B}^2_\gamma} = 2$, whereas
    $ST = c\,U_{\xi_{(1, 1)}}$ ($|c| = 1$) has
    $\|ST\|_{\mathfrak{B}^2_\gamma} = 101 > 8 = 2^{2/2}\|S\|_{\mathfrak{B}^2_\gamma}\|T\|_{\mathfrak{B}^2_\gamma}$.
- **Minor display notes in lines 310 and 330**: Line 310 prints $\|T\|_{\mathfrak{B}^s}$ without
  the subscript `_\gamma(H)`, and line 330 prints $|\mathcal{F}_U(S)(\eta)|$ in place of
  $|\mathcal{F}_U(T)(\eta)|$ in the second integral factor.
- **Lean counterexample and repair (`Papers/arxiv_2509_14676/Embeddings.lean`)**:
  - Counterexample under all standing hypotheses without subadditivity:
    `Papers.arxiv_2509_14676.nonSubadditiveClockShiftWeight`,
    `Papers.arxiv_2509_14676.isBarronWeight_nonSubadditiveClockShiftWeight`, and
    `Papers.arxiv_2509_14676.errata_thm_3_8_counterexample_without_subadditivity`.
  - Repaired composition closure and norm estimate under the explicit subadditivity hypothesis
    `∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η`:
    `Papers.arxiv_2509_14676.memSpectralBarron_comp_of_subadditive`,
    `Papers.arxiv_2509_14676.spectralBarronComp`, and
    `Papers.arxiv_2509_14676.norm_spectralBarronComp_le` (together with unconditional $s = 0$
    composition `spectralBarronZeroMul` and `norm_spectralBarronZeroMul_le`).

### 2. Second-Countability Hypothesis `[SecondCountableTopology G]` in Theorems 3.8, 3.9, and 4.1

- **Scope**: The Lean formalization adds the typeclass hypothesis `[SecondCountableTopology G]`
  on the locally compact abelian phase space `G` in Theorem 3.8 (`Embeddings.lean`), Theorem 3.9
  (`SobolevResolvent.lean`), Theorem 4.1 (`Schrodinger.lean`, via `spectralBarronZeroMul`), and
  the Hilbert–Schmidt/trace-class compatibility lemmas in `Defs.lean`.
- **Rationale**: Second-countability of `G` (and hence of `PontryaginDual G`) supplies the
  sigma-finiteness and product-measurability conditions used in the dual Fubini/Tonelli arguments
  for twisted convolution in Theorem 3.8 (and Theorem 4.1) and for compatibility with the
  Hilbert–Schmidt Plancherel isometry `QuantumHarmonic.quantumFourierPlancherel` in Theorem 3.9.
  All standard locally compact abelian phase spaces (such as $\mathbb{R}^{2n}$, $\mathbb{T}^{2n}$,
  countable discrete groups, and finite abelian groups) satisfy `[SecondCountableTopology G]`.

## Source & Attribution

- **Title**: *Spectral Barron spaces arising from quantum harmonic analysis*
- **Author(s)**: Yaogan Mensah
- **Copyright**: Copyright © 2026 Yaogan Mensah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.14676 (`arXiv:2509.14676`, `arXiv:2509.14676v2`); arXiv math.FA (2026), dated 2026-03-06
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, theorems, corollaries, and proofs across Sections 2–4 of `qBarron_spaces.tex` (`arXiv:2509.14676v2`). (Section 5 is a brief narrative conclusion with no mathematical definitions or claims.)

### Quantum Harmonic Analysis Foundations

Foundational quantum harmonic analysis on projective phase-space representations is formalized in `PaperLib.Analysis.Fourier.QuantumHarmonic.{Basic,Moyal,FourierTransform,Plancherel,InverseTransform,TwistedConvolution,WeylModels}`: Heisenberg multipliers and Pontryagin-dual isomorphism `symplecticEquiv`, Plancherel–Weyl dual Haar measure `plancherelMeasure`, trace-class quantum Fourier transform `quantumFourierOfTraceClass`, weak-operator inverse transform `invQuantumFourier` and its `L¹` extension `invQuantumFourierL1`, compactness of `invQuantumFourier` / `invQuantumFourierL1` (Fulsche–Galke, 2025, Prop. 6.26), unconditional `L¹` inverse injectivity `invQuantumFourierL1_injective` (Fulsche–Galke, 2025, Prop. 3.14 & Cor. 6.25), Hilbert–Schmidt Plancherel isometry `quantumFourierPlancherel : SchattenEnd ℂ H 2 one_le_two ≃ₗᵢ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq)`, `L¹` twisted convolution `twistedConvolution` and trace-class composition identity `quantumFourierOfTraceClass_comp` (Fulsche–Galke, 2025, Cor. 6.24), plus concrete infinite-dimensional discrete-torus and finite clock-and-shift Weyl models (`discreteTorusWeylOp`, `clockShiftOp`) and irreducibility sharpness witnesses.

### Modeling Notes & Statement Discrepancy

- **Extension of `ℱ_U` in Definition 3.1**: In Section 2.3 (`qBarron_spaces.tex:155-159`), `ℱ_U` is defined on trace-class operators `S¹(H)` (`SchattenEnd ℂ H 1 le_rfl`), whereas Definition 3.1 defines `𝔟^s_γ(H)` as operators `T ∈ ℬ(H)` with `(1 + γ²)^{s/2} ℱ_U(T) ∈ L¹`, and Theorem 3.2 takes `W = ℱ_U⁻¹(ψ)` for arbitrary `ψ ∈ L¹` and deduces `ℱ_U(W) = ψ`. Extending `ℱ_U` via the `L¹`-injectivity of `ℱ_U⁻¹` (`QuantumHarmonic.invQuantumFourierL1_injective` in `InverseTransform.lean`), `MemSpectralBarron` characterizes membership as `∃ ψ ∈ L¹(ν_U), invQuantumFourierL1 hm hirr hsq ψ = T ∧ (1 + γ²)^{s/2} ψ ∈ L¹(ν_U)`, and `Defs.lean` proves compatibility with `quantumFourierPlancherel` on `S²(H)` (`memSpectralBarron_iff_of_isHilbertSchmidt`) and `quantumFourierOfTraceClass` on `S¹(H)` (`memSpectralBarron_iff_of_mem_traceClass`).
- **Subadditivity hypothesis for `s > 0` in the algebra bound (Theorem 3.8)**: Without subadditivity `∀ ξ η : PontryaginDual G, γ (ξ * η) ≤ γ ξ + γ η`, the norm bound `‖S ∘L T‖_{𝔟^s} ≤ 2^{s/2} ‖S‖_{𝔟^s} ‖T‖_{𝔟^s}` fails at `s = 2` on the finite clock-and-shift Weyl phase space `QuantumHarmonic.FiniteWeylPhase` / `clockShiftOp` (`errata_thm_3_8_counterexample_without_subadditivity`). Under subadditivity, the full bound holds (`norm_spectralBarronComp_le`), and at `s = 0` it holds unconditionally (`norm_spectralBarronZeroMul_le`). See `## Formalization Notes`.

## Module Overview and Section Mapping

| Paper Section | Module | Key Declarations |
|:--- |:--- |:--- |
| §2.3 Quantum Fourier preliminaries | `Papers/arxiv_2509_14676/Defs.lean` | `fulsche_prop_6_26`, `fulsche_prop_6_26_Lp`, `fulsche_cor_6_24_apply`, `fulsche_cor_6_24`, `fulsche_cor_6_24_schatten` |
| §2.4 Banach contraction principle | `Papers/arxiv_2509_14676/Peetre.lean` | `isFixedPt_iff_eq_apply`, `IsContractionMap`, `isContractionMap_iff_exists_contractingWith`, `banach_contraction_principle`, `banach_contraction_principle_eq` |
| §3 Def. 3.1 Spectral Barron space | `Papers/arxiv_2509_14676/Defs.lean` | `IsBarronWeight`, `IsBarronWeight.pullbackSymplectic`, `barronSymbolWeight`, `MemSpectralBarron`, `SpectralBarronSpace`, `SpectralBarronSpace.fourierSymbol`, `memSpectralBarron_iff_of_isHilbertSchmidt`, `memSpectralBarron_iff_of_mem_traceClass` |
| §3 Thm. 3.2 Completeness of `𝔟⁰_γ` | `Papers/arxiv_2509_14676/Defs.lean` | `spectralBarronZeroEquivL1`, `spectralBarronSpace_zero_completeSpace` |
| §3 Thm. 3.3 & Cor. 3.4 `𝔔_{γ,s}` & `𝔟^s_γ` | `Papers/arxiv_2509_14676/Defs.lean` | `barronTransformer`, `fourierSymbol_barronTransformer`, `norm_barronTransformer`, `barronTransformer_surjective`, `spectralBarronSpace_completeSpace` |
| §3 Thm. 3.5 `𝔔_{γ,s} : 𝔟^{2s}_γ → 𝒦(H)` | `Papers/arxiv_2509_14676/Defs.lean` | `barronTransformerToCompact`, `norm_barronTransformerToCompact_apply_le`, `norm_barronTransformerToCompact_le` |
| §3 Thm. 3.6 Continuous embeddings | `Papers/arxiv_2509_14676/Embeddings.lean` | `spectralBarronInclusionCLM`, `norm_spectralBarronInclusionCLM_le`, `spectralBarron_interpolation_le`, `spectralBarronZeroToCompactCLM`, `norm_spectralBarronZeroToCompactCLM_le` |
| §3 Thm. 3.7 Peetre's inequality | `Papers/arxiv_2509_14676/Peetre.lean` | `peetre_quadratic_step`, `peetre_scalar_ratio_rpow`, `peetre_inequality_seminormed`, `peetre_inequality`, `peetre_subadditive_rpow_le`, `IsSubadditiveSymmetricWeight`, `peetre_mul_subadditive_rpow_le`, `IsMulSubadditiveSymmetricWeight` |
| §3 Thm. 3.8 Composition algebra (`s = 0` & `s ≥ 0`) | `Papers/arxiv_2509_14676/Embeddings.lean` | `memSpectralBarron_zero_comp`, `spectralBarronZeroMul`, `norm_spectralBarronZeroMul_le`, `memSpectralBarron_comp_of_subadditive`, `spectralBarronComp`, `norm_spectralBarronComp_le`, `errata_thm_3_8_counterexample_without_subadditivity` |
| §3 Thm. 3.9 Quantum Sobolev space `ℌ^s_γ` & embedding | `Papers/arxiv_2509_14676/SobolevResolvent.lean` | `MemQuantumSobolev`, `QuantumSobolevSpace`, `quantumSobolevEquivL2`, `quantumSobolevSpace_completeSpace`, `memSpectralBarron_of_memQuantumSobolev`, `quantumSobolevToBarronCLM`, `norm_quantumSobolevToBarronCLM_apply_le`, `norm_quantumSobolevToBarronCLM_le` |
| §3 Thm. 3.10 Laplacian `Δ` & resolvent `𝔔_{γ,α}⁻¹` | `Papers/arxiv_2509_14676/SobolevResolvent.lean` | `quantumLaplacian`, `shiftedBarronTransformer`, `shiftedBarronTransformer_eq_sub_laplacian`, `shiftedBarronResolvent`, `norm_shiftedBarronResolvent_apply_le`, `norm_shiftedBarronResolvent_le` |
| §4 Schrödinger-type equation (Thm. 4.1) | `Papers/arxiv_2509_14676/Schrodinger.lean` | `barronLaplacianTwo`, `schrodingerTransformer`, `barronOpenUnitBall`, `schrodingerOperator`, `IsSchrodingerSolution`, `schrodingerFixedPtMap`, `isContractionMap_schrodingerFixedPtMap`, `schrodinger_existsUnique_solution`, `schrodingerSolution`, `norm_schrodingerSolution_le`, `clockShiftSchrodinger_joint_witness` |
