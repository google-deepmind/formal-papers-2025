# The Rigid Unit Mode Spectrum for Symmetric Frameworks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eleftherios Kastis and Derek Kitson, *The Rigid Unit Mode spectrum for symmetric frameworks* (`arXiv:2503.22457`).

## Source & Attribution

- **Title**: *The Rigid Unit Mode spectrum for symmetric frameworks*
- **Author(s)**: Eleftherios Kastis, Derek Kitson
- **Copyright**: Copyright © 2025 Eleftherios Kastis, Derek Kitson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.22457 (`arXiv:2503.22457v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, examples, and figure-based constructions in the compiled source `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex` (up to `\end{document}`) are formalized in `namespace Papers.arxiv_2503_22457` with zero `sorry`s and proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

General convex-geometry foundations for the Löwner minimal-volume ellipsoid on finite-dimensional real normed spaces and its associated Hilbert space $X_{\mathcal{E}}$ (cited from Thompson's *Minkowski Geometry* in Section 3.1) are formalized as a standalone library module in `PaperLib/Geometry/Convex/LoewnerHilbertSpace.lean` (`namespace Convex`), also proved entirely under standard Lean axioms.

## Module Structure

- `Papers/arxiv_2503_22457.lean` — Top-level export module importing all 13 paper modules.
- `Papers/arxiv_2503_22457/JointSpectrum.lean` — Sections 2.1–2.2: linear-part unitary representations $d\tau$, diagonal representations $\tilde{\tau}$, twist isomorphisms $T_{\tilde{\tau}}$, shift representations $\pi_{X^S}$ and $\pi_{X^S,\tilde{\tau}}$, intertwiners, joint spectrum $\sigma(T)$, maximal ideal space characters $\chi_\lambda$, joint spectral points $\Omega_{js}(\tau)$, and joint orthonormal eigenbases (Lemmas 2.1, 2.3, 2.4, 2.5).
- `Papers/arxiv_2503_22457/GainFramework.lean` — Sections 2.3–2.7: $\Gamma$-gain frameworks on `DirectedMultigraph`, orbit matrices $O_{\mathcal{G}_0}(\chi)$, Figure 1 $\mathbb{Z}_n$-gain examples (Examples 2.6, 2.7), RUM spectrum $\Omega(\mathcal{G}_0)$ (Theorem 2.8, Corollary 2.9), gain framework operator $\tilde{C}(\mathcal{G}_0)$ (Propositions 2.10, 2.11), $\chi$-symmetric vectors and flexes (Lemma 2.13, Proposition 2.14, Corollary 2.15), and joint spectral $\chi$-symmetric vectors spanning the translation space $Z_{\mathcal{G}_0}$ (Lemma 2.17, Theorem 2.18).
- `Papers/arxiv_2503_22457/SymmetricFramework.lean` — Section 3.1: real frameworks $(G, \varphi)$, bar-and-joint frameworks in finite-dimensional real normed spaces via `Convex.LoewnerHilbert`, edge-length-preserving smooth motions, Euclidean bar-and-joint equivalence (Example 3.1), and $\Gamma$-symmetric frameworks (Example 3.2).
- `Papers/arxiv_2503_22457/QuotientGainFramework.lean` — Section 3.2: quotient gain graph and complexified gain framework construction using `TauCeti.Analysis.InnerProductSpace.Complexification`, uniqueness of gain $m_{[e]}$, simple-graph gain properties, covering graph and covering framework reconstruction, real/imaginary part flex closure (Remark 3.3), and isomorphism between bounded real covering flexes and quotient gain-framework flexes.
- `Papers/arxiv_2503_22457/C3hExamples.lean` — Section 3.3: Figure 2 $C_{3h} \cong \mathbb{Z}_2 \times \mathbb{Z}_3$ two-loop gain graph and octahedral covering graph $K_{2,2,2}$, general two-loop $C_{3h}$-gain framework (Example 3.4), and triangular-prism vertex placement.
- `Papers/arxiv_2503_22457/C3hEuclidean.lean` — Section 3.3: Euclidean $C_{3h}$-gain framework, explicit orbit matrices, kernel dimensions, and rotational flexes (Example 3.5).
- `Papers/arxiv_2503_22457/C3hCylindrical.lean` — Section 3.3: cylindrical norm $\ell_{2,\infty}^3$ invariance under $C_{3h}$, cylindrical $C_{3h}$-gain framework, kernel dimensions, and shearing/twisting flexes (Example 3.6).
- `Papers/arxiv_2503_22457/ScalarAlmostPeriodic.lean` — Section 4.1: Bohr compactification $\Gamma_B$, scalar almost periodic functions $\mathrm{AP}(\Gamma, \mathbb{C}) \cong C(\Gamma_B, \mathbb{C})$ (Theorem 4.1), Bohr–Bochner sequences, invariant mean $M$, and character orthogonality (Lemma 4.2).
- `Papers/arxiv_2503_22457/AlmostPeriodic.lean` — Sections 4.2–4.3: vector-valued almost periodic functions $\mathrm{AP}(\Gamma, X)$, mean inner product and convolution, Bohr–Fourier coefficients $\hat{h}(\chi)$ and spectrum $\Lambda(h)$, Bochner–Fejér approximation (Theorem 4.3), and Fourier uniqueness.
- `Papers/arxiv_2503_22457/TwistedIntertwiners.lean` — Sections 4.4–4.5: averaging shift operators $U_X(\chi, H)$ (Lemmas 4.4, 4.5), intertwiner kernel criteria (Lemma 4.6), and twisted almost periodic functions $T_\tau h$ (Lemma 4.7).
- `Papers/arxiv_2503_22457/TwistedAlmostPeriodic.lean` — Section 4.6: Banach space $\mathcal{T}(\mathcal{G}_0)$ of twisted almost periodic flexes, Bohr–Fourier spectrum characterization of $\Omega(\mathcal{G}_0)$ (Theorem 4.8), finite-spectrum dimension formula, characterization of frameworks where every twisted almost periodic flex is a translation (Theorem 4.9), and pure-translation specialization (Remark 4.10).
- `Papers/arxiv_2503_22457/CInftyHExamples.lean` — Section 5.1: $C_{\infty h}$-symmetry ($\Gamma = \mathbb{Z}_2 \times \mathbb{Z}$) with irrational rotation, infinite-dimensional flex space (Example 5.1), density of vertex positions in two radius-$2$ circles, and rotational twisted almost periodic flexes (Example 5.2).
- `Papers/arxiv_2503_22457/FriezeExamples.lean` — Section 5.2: Figure 3 frieze group $p11m$ ($\Gamma = \mathbb{Z} \times \mathbb{Z}_2$), $\ell_q$-norm ($1 < q < \infty$) directional derivatives and equivariant realization, Examples 5.3–5.4 ($\Omega(\mathcal{G}_0) = \{\chi_{1,1}, \chi_{1,-1}, \chi_{-1,1}\}$ and $\dim \mathcal{T}(\mathcal{G}_0) = 3$ via Theorem 4.8), and Example 5.5 ($\Omega(\mathcal{G}_1) = \Omega_{js}(\tau)$ and twisted almost periodic rigidity via Theorem 4.9).

## Key Result Correspondence

| Paper Result | Module | Lean Declaration(s) |
| --- | --- | --- |
| Lemma 2.1 (`l:dt`) | `JointSpectrum` | `dτ`, `dτCLM_mem_unitary` |
| Lemma 2.3 (`l:js`) | `JointSpectrum` | `jointSpectrum_nonempty`, `jointSpectrum_subset_pi_spectrum`, `jointSpectrum_polyEvalTuple` |
| Lemma 2.4 (`lem:char`) | `JointSpectrum` | `jointChar`, `jointSpectralChar` |
| Lemma 2.5 | `JointSpectrum` | `jointSpectralPointsTuple_eq`, `jointSpectralPoints_eq_tuple` |
| Examples 2.6–2.7 (`Ex:loops`, `Ex:parallel`) | `GainFramework` | `zmodLoopsGainFramework`, `zmodParallelGainFramework` |
| Theorem 2.8 (`t:eigen`) | `GainFramework` | `GainFramework.constVec_mem_ker_orbitMatrix_jointSpectralChar`, `GainFramework.jointSpectralPoints_subset_rumSpectrum` |
| Corollary 2.9 (`c:RUM`) | `GainFramework` | `GainFramework.encard_spectrum_dτCLM_le_encard_jointSpectrum`, `GainFramework.encard_jointSpectrum_le_encard_rumSpectrum` |
| Proposition 2.10 (`p:intertwine`) | `GainFramework` | `GainFramework.isIntertwiner_gainFrameworkOp` |
| Proposition 2.11 (`p:orbit`) | `GainFramework` | `GainFramework.gainFrameworkOp_twistIso_charTensor` |
| Lemma 2.13 (`l:kernel`) | `GainFramework` | `GainFramework.isChiSymFlex_iff_mem_rumSpectrum_and_ker` |
| Proposition 2.14 (`l:li`) | `GainFramework` | `GainFramework.linearIndependent_chiSymVec` |
| Corollary 2.15 (`c:infdim`) | `GainFramework` | `GainFramework.not_finite_boundedInfinitesimalFlexSubmodule_of_infinite_rumSpectrum` |
| Lemma 2.17 (`l:trivial`) | `GainFramework` | `GainFramework.isChiSymFlex_jointSpectralChar_constVec`, `GainFramework.chiSymVec_jointSpectralChar_constVec_apply` |
| Theorem 2.18 (`t:transpace`) | `GainFramework` | `GainFramework.span_isJointSpectralChiSymVec_eq_translationSubmodule` |
| Examples 3.1–3.2 (`Ex:frameworkA`, `Ex:frameworkB`) | `SymmetricFramework` | `barJointFramework`, `isRealInfinitesimalFlex_euclidean_iff_barJoint`, `barJointSymmetricFramework` |
| Section 3.2 & Remark 3.3 | `QuotientGainFramework` | `QuotientOrientation.toGainFramework`, `QuotientOrientation.coveringGraphEquiv`, `GainFramework.isBoundedInfinitesimalFlex_realPartVec`, `QuotientOrientation.boundedRealFlexEquiv` |
| Examples 3.4–3.6 (`Ex:2loops`, `Ex:2loopsA`, `Ex:2loopsB`) | `C3hExamples`, `C3hEuclidean`, `C3hCylindrical` | `c3h_rumSpectrum_eq_univ`, `finrank_ker_c3hEuclideanGainFramework_orbitMatrix`, `c3hCylindrical_z10_components` |
| Theorem 4.1 (`t:firstapprox`) | `ScalarAlmostPeriodic` | `isScalarAlmostPeriodic_iff_exists_bohrLift`, `bohrPullbackStarAlgEquiv` |
| Lemma 4.2 (`sumchar`) | `ScalarAlmostPeriodic` | `apMean_charTensor`, `tendsto_bohrBochner_avg_char` |
| Theorem 4.3 (`CesApprox`) | `AlmostPeriodic` | `tendsto_bochnerFejerPoly`, `bohrFourierSpectrum_bochnerFejerPoly_subset` |
| Lemmas 4.4–4.5 (`L0`, `L1`) | `TwistedIntertwiners` | `tendsto_avgShiftOp_charTensor`, `tendsto_avgShiftOp_almostPeriodic` |
| Lemmas 4.6–4.7 (`L2`, `L3`) | `TwistedIntertwiners` | `intertwiner_apply_eq_zero_tfae`, `intertwiner_twisted_apply_eq_zero_tfae` |
| Theorem 4.8 (`t:bohr`) | `TwistedAlmostPeriodic` | `GainFramework.rumSpectrum_eq_iUnion_bohrFourierSpectrum`, `GainFramework.chiSymVec_apFourierCoeff_isBoundedInfinitesimalFlex` |
| Theorem 4.9 (`t:apr`) | `TwistedAlmostPeriodic` | `GainFramework.twistedAPFlex_subset_translation_iff`, `GainFramework.twistedAPFlexSubmodule_eq_translationSubmodule_iff` |
| Examples 5.1–5.2 (`Ex:2loopsinfty`, `Ex:2loopsAinfty`) | `CInftyHExamples` | `cInftyH_not_finite_boundedInfinitesimalFlexSubmodule`, `closure_range_cInftyHPlacement_eq_twoCircles`, `cInftyHEuclidean_z1Eta_components` |
| Examples 5.3–5.5 (`Ex:diamondlattice`, `Ex:diamondlatticeA`, `Ex:diamondppluse3`) | `FriezeExamples` | `hasDerivAt_lqNorm_add_smul`, `friezeLq₀_finrank_twistedAPFlexSubmodule`, `friezeLq₁_twistedAPFlex_isTranslation` |

## Formalization Notes

None.
