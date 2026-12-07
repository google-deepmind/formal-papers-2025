# Operator-isomorphism pairs and Zak transform methods for the study of Gabor systems (`arXiv:2502.08358v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies in `Zak_SampTA_Faulhuber.tex` (`arXiv:2502.08358v2`) were identified and resolved during formalization:

1. **Quasi-periodicity phase sign in Section 5 (unnumbered quasi-periodicity display)**:
   - **Source statement**: With the Zak transform defined in Section 4, Equation (7) as
     $$\mathcal{Z}f(x,\omega) = \sum_{k \in \mathbb{Z}} f(k-x) e^{2\pi i \omega k},$$
     the first unnumbered quasi-periodicity display in Section 5 states $\mathcal{Z}f(x+1,\omega) = e^{-2\pi i \omega}\mathcal{Z}f(x,\omega)$.
   - **Note**: Substituting $x \mapsto x+1$ and reindexing $m = k-1$ yields
     $$\mathcal{Z}f(x+1,\omega) = \sum_{k \in \mathbb{Z}} f(k-1-x) e^{2\pi i \omega k} = e^{+2\pi i \omega} \sum_{m \in \mathbb{Z}} f(m-x) e^{2\pi i \omega m} = e^{+2\pi i \omega}\mathcal{Z}f(x,\omega).$$
   - **Lean counterexample & amended statement**: `Papers.arxiv_2502_08358.not_zak_add_one_left_neg_sign` (`ZakTransform.lean`) proves that for $g = \mathbf{1}_{[0,1)}$ at $(x,\omega) = (0, \tfrac{1}{4})$, $(\mathcal{Z}g)(1, \tfrac{1}{4}) \neq e^{-2\pi i (1/4)}(\mathcal{Z}g)(0, \tfrac{1}{4})$. The repaired quasi-periodicity identity is proved in `Papers.arxiv_2502_08358.zak_add_one_left`.

2. **Poisson summation phase sign and swapped arguments in Section 5, Equation (9)**:
   - **Source statement**: Section 5, Equation (9) writes
     $$\mathcal{Z}f(x,\omega) = e^{-2\pi i x\omega}\mathcal{Z}\widehat{f}(-\omega,x).$$
   - **Note**: Applying Poisson summation $\sum_{k \in \mathbb{Z}} g(k) = \sum_{k \in \mathbb{Z}} \widehat{g}(k)$ to $g(t) = f(t-x) e^{2\pi i \omega t}$ (whose Fourier transform is $\widehat{g}(k) = e^{2\pi i x(\omega - k)}\widehat{f}(k - \omega)$) yields
     $$\mathcal{Z}f(x,\omega) = \sum_{k \in \mathbb{Z}} e^{2\pi i x(\omega - k)}\widehat{f}(k - \omega) = e^{+2\pi i x\omega}\mathcal{Z}\widehat{f}(\omega,-x).$$
   - **Lean counterexample & amended statement**: `Papers.arxiv_2502_08358.not_zak_fourier_source_sign` (`ThetaProof.lean`) proves that for the Gaussian window $g(t) = 2^{1/4} e^{-\pi t^2} \in W_0(\mathbb{R})$ at $(x,\omega) = (\tfrac{1}{4}, \tfrac{1}{4})$, $(\mathcal{Z}g)(\tfrac{1}{4}, \tfrac{1}{4}) \neq e^{-2\pi i (1/4)(1/4)}(\mathcal{Z}\widehat{g})(-\tfrac{1}{4}, \tfrac{1}{4})$. The repaired Poisson summation identity is proved in `Papers.arxiv_2502_08358.zak_fourier`.

3. **Double over-sampling shift exclusion in Subsection 6.3 (unnumbered display)**:
   - **Source statement**: The second unnumbered display in Subsection 6.3 states that when the zeros of $\mathcal{Z}h_2$ are $\mathbb{Z}^2 \cup (\mathbb{Z}+\tfrac{1}{2})^2$, the double over-sampled Gabor system $\mathcal{G}(h_2, \mathbb{Z}^2 \cup (\mathbb{Z}^2 + z))$ is potentially a Gabor frame for $z \notin (\mathbb{Z}+\tfrac{1}{2})^2$.
   - **Note**: If $z \in \mathbb{Z}^2$, then $z \notin (\mathbb{Z}+\tfrac{1}{2})^2$, yet $\mathbb{Z}^2 \cup (\mathbb{Z}^2 + z) = \mathbb{Z}^2$ collapses to a single-density lattice; since $(\mathcal{Z}h_2)(0,0) = 0$, $\mathcal{G}(h_2, \mathbb{Z}^2)$ is not a frame. Excluding the entire zero subgroup $\mathbb{Z}^2 \cup (\mathbb{Z}+\tfrac{1}{2})^2$ ensures both disjoint double over-sampling and absence of common Zak zeros.
   - **Lean counterexample & amended statement**: `Papers.arxiv_2502_08358.not_isSingleGaborFrame_union_zero_hermite_two` (`ThetaProof.lean`) proves that for $z = (0, 0)$, $\mathcal{G}(h_2, \mathbb{Z}^2 \cup (\mathbb{Z}^2 + z))$ is not a Gabor frame. The amended criterion for $z \notin \mathbb{Z}^2 \cup (\mathbb{Z}+\tfrac{1}{2})^2$ is proved in `Papers.arxiv_2502_08358.isSingleGaborFrame_doubleOversampling_of_zeros_subset_quincunx`.

## Source & Attribution

- **Title**: *Operator-isomorphism pairs and Zak transform methods for the study of Gabor systems*
- **Author(s)**: Markus Faulhuber
- **Copyright**: Copyright © 2025 Markus Faulhuber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.08358 (`arXiv:2502.08358v2`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of Markus Faulhuber's preprint *"Operator-isomorphism pairs and Zak transform methods for the study of Gabor systems"* (`arXiv:2502.08358v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All definitions, propositions, lemmas, theorems, and corollaries across Sections 1–6 (including Subsections 6.1, 6.2, and 6.3) are formalized on canonical $L^2(\mathbb{R}, \mathbb{C})$, Schwartz space $\mathcal{S}(\mathbb{R}, \mathbb{C})$, Wiener amalgam space $W_0(\mathbb{R})$, Gabor, fractional Fourier, $2\pi$-normalized Hermite, and Jacobi $\vartheta_3$ carriers:

- **Sections 1–3 (`OperatorPairs.lean`)**: Time-frequency shifts $\pi(x, \omega) = \mathcal{M}_\omega \mathcal{T}_x$, the Weyl commutation relation, the projective Heisenberg group law, single-window and multi-window Gabor systems and frame operators, valid operator-isomorphism pairs $(\mathcal{U}, U)$ intertwining frame operators and preserving exact frame bounds, concrete metaplectic pairs $(\mathcal{D}_a, D_a)$, $(\mathcal{V}_q, V_q)$, and $(\mathcal{F}_r, R_r)$, the Iwasawa decomposition $\mathrm{SL}(2, \mathbb{R}) = R_r V_q D_a$, and shift invariance $S_{\pi(z)g, \Lambda} = S_{g, \Lambda + z}$.
- **Sections 4–5 (`ZakTransform.lean`)**: The pointwise Zak transform $\mathcal{Z}f$ and lattice Zak transform $\mathcal{Z}_a$, the continuous Wiener space $W_0(\mathbb{R})$, joint continuity, quasi-periodicity, time-frequency shift covariance, parity vanishing theorems on $(\mathbb{Z} + \tfrac{1}{2})^2$ and $(\tfrac{1}{2}\mathbb{Z})^2 \setminus (\mathbb{Z} + \tfrac{1}{2})^2$, Poisson summation for $\mathcal{Z}f$, unitary $L^2$ diagonalization of the $\mathbb{Z}^2$ frame operator, and the multi-window and single-window $\mathbb{Z}^2$ Gabor frame criteria.
- **Section 6, Subsections 6.1 & 6.3 (`HermiteGabor.lean`)**: The $2\pi$-normalized Hermite functions $h_n \in W_0(\mathbb{R})$, fractional Fourier eigenfunction laws $\mathcal{F}_r h_n = e^{-i n r} h_n$, vanishing of $(\mathcal{Z}h_n)(0, 0)$ for $4 \nmid n$, an unconditional proof of Lemvig's vanishing identity $\mathcal{Z}(\mathcal{D}_{\sqrt{2}}^{-1} h_{4\ell+2})(\tfrac{1}{4}, \tfrac{1}{2}) = \mathcal{Z}(\mathcal{D}_{\sqrt{2}}^{-1} h_{4\ell+2})(\tfrac{3}{4}, \tfrac{1}{2}) = 0$, unitary equivalence of two-window $\mathbb{Z}^2$ systems with lattice unions, the non-frame theorem for $\mathcal{G}(h_{4\ell+2}, \tfrac{1}{\sqrt{2}}\mathbb{Z}^2)$ and its rotated corollary $\mathcal{G}(h_{4\ell+2}, \tfrac{1}{\sqrt{2}} R_r \mathbb{Z}^2)$, the alternative proof via $\mathcal{G}(h_{4m+2}, \mathbb{Z}^2 \cup (\mathbb{Z} + \tfrac{1}{2})^2)$ together with the converse zero-existence deduction, and the double over-sampling frame criterion on $\Lambda \cup (\Lambda + z)$ (where Subsection 6.3's numerical observation that the zeros of $\mathcal{Z}h_2$ lie in $\mathbb{Z}^2 \cup (\mathbb{Z} + \tfrac{1}{2})^2$ is formalized conditionally on the zero-set locus hypothesis `∀ x ω, zak g x ω = 0 → (x, ω) ∈ latticeZ2 ∪ latticeZ2HalfBoth`).
- **Subsection 6.2 (`ThetaProof.lean`)**: The explicit formula $h_2(t) = 2^{-1/4}(-1 + 4\pi t^2)e^{-\pi t^2}$, the Jacobi theta-3 function $\vartheta_3(z; \tau)$ and $\theta_3(\alpha) = \vartheta_3(0; i\alpha)$, logarithmic differentiation of $\sqrt{\alpha}\,\theta_3(\alpha) = \theta_3(1/\alpha)$ at $\alpha = 1$ proving $\theta_3(1) + 4\theta_3'(1) = 0$ and $(\mathcal{Z}h_2)(0, 0) = 0$, and the independent proof that $\mathcal{G}(h_2, \tfrac{1}{\sqrt{2}} R_r \mathbb{Z}^2)$ is not a Gabor frame.

## Section-to-Module Mapping

| Paper Section | Source Lines (`Zak_SampTA_Faulhuber.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §1 Introduction and Notation | 62–93 | `OperatorPairs.lean`, `HermiteGabor.lean` | `translateOp`, `modulateOp`, `tfShift`, `translateOp_modulateOp_comm`, `gaborFamily`, `hermiteFun` |
| §2 Intertwining of time-frequency shifts | 95–123 | `OperatorPairs.lean` | `multiGaborFamily`, `IsGaborSystemFrame`, `IsSingleGaborFrame`, `multiGaborFrameOp`, `IsOperatorIsoPair`, `IsOperatorIsoPair.frameOp_intertwine`, `IsOperatorIsoPair.isGaborSystemFrame_iff` |
| §3 Valid Operator-isomorphism pairs | 124–207 | `OperatorPairs.lean` | `multiGaborFrameOp_fin_sum`, `isOperatorIsoPair_dilate`, `isOperatorIsoPair_chirp`, `frftOp_translateOp`, `frftOp_modulateOp`, `isOperatorIsoPair_frft`, `exists_iwasawa_sl2`, `isSingleGaborFrame_tfShift_iff`, `singleGaborFrameOp_tfShift_eq` |
| §4 The Zak transform | 211–230 | `ZakTransform.lean` | `zak`, `zakLp`, `zakLp_frameOp_z2_ae`, `isHilbertFrame_multiZ2_iff_zak`, `isGaborFrame_one_one_iff_zak`, `latticeZak`, `latticeZak_eq_zak_dilateInv` |
| §5 Properties of the Zak transform | 233–267 | `ZakTransform.lean` | `InWienerSpace`, `InWienerSpace.continuous_zak`, `zak_add_one_left`, `zak_add_one_right`, `zak_timeFreqShiftFun`, `zak_eq_zero_of_even`, `zak_eq_zero_of_odd`, `zak_fourier` |
| §6 The Zak transform and Hermite functions | 271–327 | `HermiteGabor.lean` | `zak_hermiteFun_zero_zero_of_not_four_dvd`, `zak_dilateInv_sqrtTwo_hermiteFun_quarter_half`, `zak_dilateInv_sqrtTwo_hermiteFun_three_quarters_half`, `not_isSingleGaborFrame_hermite_latticeSqrtTwoInv`, `frftOp_hermiteLp`, `not_isSingleGaborFrame_hermite_rot_latticeSqrtTwoInv` |
| §6.1 An alternative proof of Lemvig's result | 329–363 | `HermiteGabor.lean` | `zak_hermiteFun_four_mul_add_two_zeros`, `not_isSingleGaborFrame_hermite_quincunx`, `rotPlaneClockwise_pi_div_four_latticeSqrtTwoInv`, `exists_zak_zero_half_x_dilateInv_hermite` |
| §6.2 Another proof that $\mathcal{G}(h_2, \tfrac{1}{\sqrt{2}}\mathbb{Z}^2)$ is not a frame | 365–404 | `ThetaProof.lean` | `hermiteFun_two_explicit`, `zak_hermiteFun_two_explicit`, `thetaThree_functional_eq`, `zak_hermiteFun_two_zero_zero_eq_thetaThree`, `logDeriv_thetaThree_functional_eq`, `thetaThree_one_add_four_deriv_eq_zero`, `zak_hermiteFun_two_zero_zero_via_theta`, `not_isSingleGaborFrame_hermite_two_rot_via_theta` |
| §6.3 Gabor frames: an outlook | 406–415 | `HermiteGabor.lean` | `isSingleGaborFrame_doubleOversampling_of_no_common_zak_zero`, `isSingleGaborFrame_doubleOversampling_of_zeros_subset_quincunx`, `isSingleGaborFrame_doubleOversampling_symplectic` |
