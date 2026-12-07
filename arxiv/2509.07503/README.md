# Weaving Information Packets (`arXiv:2509.07503v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies in `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`) were identified and resolved during formalization:

1. **Lower-bound support interval in Example 3.5 (`\label{252001b}`, lines 964–988)**:
   - **Compiled statement**: Given $a > 0$ and $N \in \mathbb{N}$, Example 3.5 assumes a bounded compactly supported window $g \in L^2(\mathbb{R})$ satisfying $|g(x)| \ge \epsilon > 0$ on $[0, aN]$, with $\mathrm{supp}(g) \subseteq I$ and $0 < b \le |I|^{-1}$, and states that for any choice $\ell_n \in \{0, 1, \dots, N-1\}$ ($n \in \mathbb{Z}$) with $\gamma_n := nNa + \ell_n a$, one has $\epsilon^2 \le \sum_{n \in \mathbb{Z}} |g(x - \gamma_n)|^2 \le C$ for $x \in \mathbb{R}$ and $\{E_{mb} T_{\gamma_n} g\}_{m,n \in \mathbb{Z}}$ is a frame for $L^2(\mathbb{R})$.
   - **Note**: For any single fixed residue $\ell \in \{0, \dots, N-1\}$, consecutive shifts $(nN + \ell)a$ have step $aN$, so $|g(x)| \ge \epsilon$ on $[0, aN]$ suffices (`isHilbertFrame_gaborSystemLp_shift_residue` and `isInformationPacket_gaborModulationSubspace_arithProg` in [`GaborWeaving.lean`](Papers/arxiv_2509_07503/GaborWeaving.lean)). However, when $N \ge 2$ and $\ell_n$ varies with $n$, consecutive shifts $\gamma_n = nNa + \ell_n a$ can have step $\gamma_{n+1} - \gamma_n = aN + a(\ell_{n+1} - \ell_n) = a(2N - 1) > aN$ (e.g. when $\ell_n = 0$ and $\ell_{n+1} = N - 1$). Taking $a = 1$, $N = 2$, $b = 1/2$, $I = [0, 2]$, $g = \mathbf{1}_{[0, 2]}$, and $\ell_n = 0$ for $n \le 0$ and $\ell_n = 1$ for $n \ge 1$ satisfies every standing hypothesis of Example 3.5, yet for every $x \in (2, 3)$ and every $n \in \mathbb{Z}$ one has $x - \gamma_n \notin [0, 2]$, so $\sum_{n \in \mathbb{Z}} |g(x - \gamma_n)|^2 = 0$ and $\{E_{mb} T_{\gamma_n} g\}_{m,n \in \mathbb{Z}}$ is not a frame for $L^2(\mathbb{R})$.
   - **Formalized counterexample & repair**: The counterexample is formalized in `counterexample_example_3_5_lower_bound` and `counterexample_example_3_5_not_frame` ([`GaborWeaving.lean`](Papers/arxiv_2509_07503/GaborWeaving.lean)). Strengthening the lower-bound interval from $[0, aN]$ to $[0, a(2N - 1)]$ ensures that the translates $[\gamma_n, \gamma_n + a(2N - 1)]$ cover $\mathbb{R}$ for every $\ell : \mathbb{Z} \to \mathrm{Fin}\, N$, yielding the sharp positive theorems `isHilbertFrame_irregGaborSystemLp_mod_shift` and `areWovenInformationPackets_gaborModulationSubspace` (with concrete witness `gaborRectWindowLp` in `areWovenInformationPackets_gaborRectWindowLp`).

2. **Typographical scaling factor in Example 3.5 (`\label{252001b}`, line 986)**:
   - **Compiled statement**: Line 981 defines $\gamma_n := nNa + \ell_n a$, and line 986 writes $\{E_{mb} T_{\gamma_n a} g\}_{m,n \in \mathbb{Z}} = \{E_{mb} T_{(nNa + \ell_n a)a} g\}_{m,n \in \mathbb{Z}}$.
   - **Resolution**: Consistent with lines 982–983 ($g(x - \gamma_n)$) and line 974 ($E_{mb} T_{(nN + \ell)a} g$), the translation parameter is $\gamma_n = (nN + \ell_n)a$ without a duplicate factor of $a$.

## Source & Attribution

- **Title**: *Weaving Information Packets*
- **Author(s)**: Ole Christensen, Hong Oh Kim, Rae Young Kim
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2509.07503 (`arXiv:2509.07503v1`); DOI: https://doi.org/10.1016/j.exmath.2025.125720; *Expositiones Mathematicae*
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, propositions, theorems, examples, and remarks from `2025Wavelets-arXive-Version.tex` (`arXiv:2509.07503v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2509_07503`.

### Module Map

- [`Papers/arxiv_2509_07503.lean`](Papers/arxiv_2509_07503/): Root umbrella importing all seven submodules.
- [`InformationPackets.lean`](Papers/arxiv_2509_07503/InformationPackets.lean):
  - Fusion frames (`IsFusionFrameWithBounds`, `IsFusionFrame`, Definition 1.1 `\label{251801c}`), generalized-frame equivalence (`isFusionFrame_iff_isGFrame`), bounded bijective fusion frame operator `S`, and unconditional fusion frame decomposition (`IsFusionFrame.hasSum_fusionFrame_decomp`, Eq. (1.1) `\label{241901e}`).
  - Information packets (`IsInformationPacket`, Definition 2.1 `\label{251701d}`), subspace monotonicity (`IsInformationPacket.mono`, Remark 2.2 `\label{251801a}`), covering closed spans of frames (`isInformationPacket_closure_span_cover_of_isHilbertFrame`, Example 2.3 `\label{251801b}`), invariance under bijective bounded linear operators (`IsInformationPacket.map_bijective`, Lemma 2.4 `\label{251801g}`), and inclusion of fusion frames (`IsFusionFrame.isInformationPacket`, Lemma 2.5 `\label{251801f}`).
  - Separation witness on $\ell^2(\mathbb{N}, \mathbb{C})$ (`onbPairSubspace`, `isInformationPacket_onbPairSubspace`, `not_isFusionFrame_onbPairSubspace`, Example 2.6).
  - Woven frames and woven information packets (`AreWovenFrames`, `AreWovenInformationPackets`, Definition 3.1 `\label{241908c}`), pointwise selection characterization (`areWovenInformationPackets_iff_forall_choice`, Remark 3.2 `\label{251901q}`), and positive/negative witnesses on $\ell^2(\mathbb{N}, \mathbb{C})$.
- [`WaveletScaling.lean`](Papers/arxiv_2509_07503/WaveletScaling.lean):
  - Pointwise and unitary $L^2(\mathbb{R}, \mathbb{C})$ wavelet scaling $D_c f(x) = c^{1/2} f(c x)$, Fourier intertwining $\mathcal{F}(D_c f) = D_{c^{-1}}(\mathcal{F} f)$, irregular and standard wavelet systems (`irregWaveletSystemLp`, `waveletSystemLp`), Calderón diagonal/off-diagonal sums (`waveletDiagSum`, `waveletOffDiagSum`), and the periodized Parseval inner-product decomposition on $[0, b^{-1})$.
- [`WaveletCriterion.lean`](Papers/arxiv_2509_07503/WaveletCriterion.lean):
  - Casazza--Christensen irregular wavelet frame criterion (`isHilbertFrame_irregWaveletSystemLp`, Lemma 1.2 `\label{r-1}`), standard dyadic specialization (`isHilbertFrame_waveletSystemLp`), and the concrete Shannon tight wavelet frame witness (`shannonWaveletLp`, `isTightFrame_waveletSystemLp_shannon`).
- [`WaveletWeaving.lean`](Papers/arxiv_2509_07503/WaveletWeaving.lean):
  - Wavelet scale subspaces $V_j = \overline{\mathrm{span}}\{D_{a^j} T_{kb} \psi\}_{k \in \mathbb{Z}}$ (`waveletScaleSubspace`), irregular modulated-shift wavelet frames (`isHilbertFrame_irregWaveletSystemLp_mod_shift`, `isHilbertFrame_wovenWaveletSystemLp`, Proposition 3.4 `\label{240908b}`), $N$-woven wavelet information packets (`areWovenInformationPackets_waveletScaleSubspace`, Theorem 3.3 `\label{251701f}`), simultaneous universal-$N$ splitting from a single fixed wavelet frame (`forall_pos_areWovenInformationPackets_waveletScaleSubspace`, Remark 3.6(i)), and the explicit bandlimited wavelet witness `linearBandlimitedWaveletLp`.
- [`GaborCriterion.lean`](Papers/arxiv_2509_07503/GaborCriterion.lean):
  - Irregular Gabor systems (`irregGaborSystemLp`), Walnut--Casazza--Christensen correlation sums (`irregGaborDiagSum`, `irregGaborOffDiagSum`), Casazza--Christensen irregular Gabor frame criterion (`isHilbertFrame_irregGaborSystemLp`), and painless compact-support Gabor frame criteria (`isHilbertFrame_irregGaborSystemLp_of_support_Icc`, `isGaborFrame_of_support_Icc`).
- [`GaborDensity.lean`](Papers/arxiv_2509_07503/GaborDensity.lean):
  - Commutation of the Gabor frame operator with lattice time-frequency shifts (`gabor_frameCLM_timeFreqShiftLp`), canonical Gabor dual frame (`gabor_dualFamily_apply`), Janssen--Wexler--Raz diagonal trace identity (`inner_gabor_frameEquiv_symm_eq`), and the Gabor frame density theorem (`isGaborFrameLp_mul_le_one`, `isGaborFrame_mul_le_one`: $a b \le 1$).
- [`GaborWeaving.lean`](Papers/arxiv_2509_07503/GaborWeaving.lean):
  - Gabor modulation subspaces $V_n = \overline{\mathrm{span}}\{E_{mb} T_{na} g\}_{m \in \mathbb{Z}}$ (`gaborModulationSubspace`), translation-modulation commutator (`translateLp_timeFreqShiftLp_comm`), arithmetic-progression sub-lattice Gabor frames and information packets (`isHilbertFrame_gaborSystemLp_shift_residue`, `isInformationPacket_gaborModulationSubspace_arithProg`), irregular-shift Gabor frames and $N$-woven Gabor information packets under the sharp lower-bound interval $[0, a(2N - 1)]$ (`isHilbertFrame_irregGaborSystemLp_mod_shift`, `areWovenInformationPackets_gaborModulationSubspace`, Example 3.5 `\label{252001b}`), concrete rectangular window witness (`gaborRectWindowLp`), the compiling counterexample for $[0, aN]$ when $N = 2$ (`counterexample_example_3_5_lower_bound`, `counterexample_example_3_5_not_frame`), the density obstruction to universal-$N$ Gabor splitting (`not_forall_pos_isGaborFrameLp_sublattice`, Remark 3.6(i)), and modulation-partition Gabor weaving via the unitary Fourier transform (`gaborTranslationSubspace`, `areWovenInformationPackets_gaborTranslationSubspace`, Remark 3.6(ii)).
