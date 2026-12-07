# Conjugate Phase Retrieval on Graphs and with Applications in Shift-Invariant Spaces (`arXiv:2507.22468v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to `PW_CPR_ArXiv.tex` (`arXiv:2507.22468v1`).

### 1. Connectivity of $G_{\mathbf{f}}$ on the Distance-2 Circulant Graph Over $\mathbb{Z}/6\mathbb{Z}$ (Theorem 2.5)

- **Source location**: Section 2, Theorem 2.5 (`\label{PW.adj.thm1}`, lines 305–312).
- **Observation**: For the finite cyclic distance-2 circulant graph on $V = \mathbb{Z}/6\mathbb{Z}$ with connection set $Q = \{1, 2\}$, the alternating signal $f_n = 1$ for even $n \bmod 6$ and $f_n = i$ for odd $n \bmod 6$ satisfies $f_n \overline{f_{n+1}} \ne f_{n+1} \overline{f_n}$ for every $n \in \mathbb{Z}/6\mathbb{Z}$. However, $\{0, 2, 4\}$ is a 3-clique in $\mathcal{G}$ whose edges all carry collinear values ($f_0 = f_2 = f_4 = 1$), so $\{0, 2, 4\}$ is an isolated vertex of the auxiliary triangle graph $\mathcal{G}_{\mathbf{f}}$ (which has $8$ triangles covering all $6$ vertices) and $\mathcal{G}_{\mathbf{f}}$ is disconnected.
- **Lean counterexample & amended statements**:
  - Disproof for Theorem 2.5 at $N = 6$: `Papers.arxiv_2507_22468.not_connected_nonCollinearTriangleGraph_circulant12ZMod_six` in [`GraphCirculant.lean`](Papers/arxiv_2507_22468/GraphCirculant.lean).
  - Repaired connectivity and full retrieval: `Papers.arxiv_2507_22468.connected_nonCollinearTriangleGraph_circulant12ZMod` establishes connectivity of $\mathcal{G}_{\mathbf{f}}$ for $N \in \{3, 4, 5\}$ and all $N \ge 7$ (and `connected_nonCollinearTriangleGraph_circulant12Int` covers $\mathbb{Z}$), while `Papers.arxiv_2507_22468.conjugatePhaseEquiv_of_circulant12ZMod` establishes conjugate phase retrieval for every $N \in \mathbb{N}$ (including $N = 6$, via reachability along consecutive triangles `{n, n + 1, n + 2}`).

### 2. Omitted Non-Real-Up-to-Phase Hypothesis in Remark 3.5

- **Source location**: Section 3, Remark 3.5 (`\label{rem1}`, lines 605–609).
- **Observation**: The remark states that for any nonzero $f \in PW_B^2$ and $c > 0$, the zeros of $f(\cdot + c)\overline{f(\cdot)} - f(\cdot)\overline{f(\cdot + c)}$ are countable, so `\eqref{eq97}` holds for almost every $x_0 \in \mathbb{R}$. If $f = e^{i\alpha} r$ with $\alpha \in \mathbb{R}$ and $r$ real-valued, then $f(x + c)\overline{f(x)} - f(x)\overline{f(x + c)} = 0$ identically for all $x \in \mathbb{R}$, so `\eqref{eq97}` fails for every $x_0 \in \mathbb{R}$ and every $n \in \mathbb{Z}$.
- **Lean counterexample & amended statement**:
  - Disproof: `Papers.arxiv_2507_22468.erratum_remark35_real_sinc_counterexample` in [`PaleyWienerGeneric.lean`](Papers/arxiv_2507_22468/PaleyWienerGeneric.lean) exhibits the nonzero real-valued signal $f(x) = \mathrm{sinc}(2Bx) \in PW_B^2$ ($f(0) = 1$) for which adjacent non-collinearity fails for all $x_0 \in \mathbb{R}$ and $n \in \mathbb{Z}$.
  - Amended theorem: `Papers.arxiv_2507_22468.ae_nonCollinear_shifted_lattice_of_not_realUpToPhase` in [`PaleyWienerGeneric.lean`](Papers/arxiv_2507_22468/PaleyWienerGeneric.lean) proves that under the additional hypothesis that $f$ is not real-valued up to a unimodular constant, the set of shift offsets $x_0 \in \mathbb{R}$ violating `\eqref{eq97}` is countable and hence has Lebesgue measure zero.

### 3. Intermediate $f * \psi^\# \in PW_B^1 \subset PW_B^2$ Claim in Section 5

- **Source location**: Section 5, proof of Theorem 5.1 (`\label{thm4}`, line 1109), invoked again in the proof of Theorem 5.2 (`\label{thm6}`, line 1156).
- **Observation**: The proof asserts that $\mathcal{F}(f * \psi^\#) = (\mathcal{F} f)(\mathcal{F} \psi^\#) \in L^1([-B, B])$ implies $f * \psi^\# \in PW_B^1 \subset PW_B^2$. When $f \in PW_B^2$ and $\psi \in L^2(\mathbb{R})$, Cauchy–Schwarz gives $(\mathcal{F} f)(\mathcal{F} \psi^\#) \in L^1([-B, B])$, which implies that $f * \psi^\#$ is bounded and continuous, but does not ensure $(\mathcal{F} f)(\mathcal{F} \psi^\#) \in L^2([-B, B])$ or $f * \psi^\# \in L^1(\mathbb{R}) \cup L^2(\mathbb{R})$.
- **Lean counterexample & direct proof**:
  - Disproof: `Papers.arxiv_2507_22468.erratum_stft_convolution_not_mem_pw` in [`StftReconstruction.lean`](Papers/arxiv_2507_22468/StftReconstruction.lean) constructs, for any $B > 0$, $f = \psi \in L^2(\mathbb{R})$ with $\mathcal{F} f(\xi) = \mathcal{F} \psi(\xi) = |\xi|^{-1/3} \mathbf{1}_{[-B, B] \setminus \{0\}}(\xi)$. Here $f \in PW_B^2$, $\psi$ is real-valued a.e., and $\mathcal{F} \psi(\xi) \ne 0$ a.e. on $(-B, B)$, yet $x \mapsto \mathcal{V}_\psi f(x, 0) = (f * \psi^\#)(x)$ belongs to neither $L^2(\mathbb{R})$ nor $L^1(\mathbb{R})$ (because $|\xi|^{-2/3} \notin L^2((-B, B))$ and a bounded function in $L^1(\mathbb{R})$ must lie in $L^2(\mathbb{R})$).
  - Direct formalization: Both Theorem 5.1 (`Papers.arxiv_2507_22468.stft_cpr_fourB`, `Papers.arxiv_2507_22468.stftFun_cpr_fourB`) and Theorem 5.2 (`Papers.arxiv_2507_22468.stft_cpr_adj`, `Papers.arxiv_2507_22468.stftFun_cpr_adj`) remain true as stated and are proved in [`StftCpr.lean`](Papers/arxiv_2507_22468/StftCpr.lean) directly via an $L^1([-B, B])$ Fourier-inverse toolkit (`Papers.arxiv_2507_22468.fourierInvIcc` in [`BandlimitedL1Basic.lean`](Papers/arxiv_2507_22468/BandlimitedL1Basic.lean) and [`BandlimitedL1Cpr.lean`](Papers/arxiv_2507_22468/BandlimitedL1Cpr.lean)) without assuming $f * \psi^\# \in PW_B^2$.

## Source & Attribution

- **Title**: Conjugate phase retrieval on graphs and with applications in shift-invariant spaces
- **Author(s)**: Cheng Cheng, Baixiang Wu, Jun Xian
- **Copyright**: Copyright © 2025 Cheng Cheng, Baixiang Wu, Jun Xian (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2507.22468](https://arxiv.org/abs/2507.22468) (`arXiv:2507.22468v1`, math.FA, 2025-07-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2507_22468/` and `Papers/arxiv_2507_22468.lean`) is an AI-generated Lean 4 formalization adapted from `arXiv:2507.22468v1`, translating and formalizing the mathematical definitions, theorem statements, proofs, and reconstruction algorithms in Lean 4, together with explicit counterexamples and repaired formulations documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical results in `PW_CPR_ArXiv.tex` (`arXiv:2507.22468v1`, Sections 1–5 and Appendix Lemma A.1) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without imported megatheorems or unproved hypotheses. All declarations reside strictly inside `namespace Papers.arxiv_2507_22468`.

Three minor statement or proof-step discrepancies in `arXiv:2507.22468v1` are documented in `## Formalization Notes` together with formal Lean counterexamples and repaired or direct proofs:
1. Connectivity of the auxiliary triangle graph $G_{\mathbf{f}}$ on the distance-2 circulant graph over $\mathbb{Z}/6\mathbb{Z}$ (Theorem 2.5).
2. Omission of the hypothesis that $f$ is not real-valued up to a unimodular constant in Remark 3.5.
3. The intermediate claim in Section 5 that $(\mathcal{F} f)(\mathcal{F} \psi^\#) \in L^1([-B, B])$ implies $f * \psi^\# \in PW_B^1 \subset PW_B^2$ for $f \in PW_B^2$ and $\psi \in L^2(\mathbb{R})$ (Theorems 5.1 and 5.2 remain valid as stated and are proved directly via $L^1([-B, B])$ Fourier inversion).

## Module Structure

| Module | Source Correspondence (`PW_CPR_ArXiv.tex`) | Summary of Contents |
|:--- |:--- |:--- |
| [`GraphRigid.lean`](Papers/arxiv_2507_22468/GraphRigid.lean) | Section 2, Section 4 | Complex-to-$\mathbb{R}^2$ rigidity (`TauCeti.exists_linearIsometryEquiv_of_inner_eq`), `ConjugatePhaseEquiv`, `NonCollinear`, `IsRealUpToPhase`, complete-graph rigidity, and $\mathbb{C}^3$ rigidity. |
| [`GraphTriangle.lean`](Papers/arxiv_2507_22468/GraphTriangle.lean) | Section 2 | Auxiliary non-collinear triangle graph `G_f`, sufficiency of connectivity, and two-reference graphs with `|V| = 2` 3-clique nonemptiness sharpness check. |
| [`GraphCirculant.lean`](Papers/arxiv_2507_22468/GraphCirculant.lean) | Section 2 | Distance-2 circulant graphs on $\mathbb{Z}$ and $\mathbb{Z}/N\mathbb{Z}$ via `SimpleGraph.circulantGraph`, retrieval, `N = 6` counterexample (`N = 2` sharpness check), and 8-vertex examples. |
| [`PaleyWienerWSK.lean`](Papers/arxiv_2507_22468/PaleyWienerWSK.lean) | Section 3 (`\eqref{pw.rec.for1}`), Appendix Lemma A.1 | Normalized sinc atoms, shifted sampling uniqueness/isometry, and shifted WSK series expansion in `PW²_B` on `MeasureTheory.IsPaleyWiener` and `MeasureTheory.Lp.IsPaleyWiener`. |
| [`PaleyWienerCpr.lean`](Papers/arxiv_2507_22468/PaleyWienerCpr.lean) | Section 3 | Schwarz reflection, countable real zeros, McDonald's real-line lemma, $4B$-rate, two-reference, and $3\times$ Nyquist retrieval. |
| [`PaleyWienerGeneric.lean`](Papers/arxiv_2507_22468/PaleyWienerGeneric.lean) | Section 3 Remark 3.5, Prop. 3.7 | Repaired a.e. adjacent non-collinearity, real-valued sinc counterexample, `PW²_B` adjacent witness, and real-valued $2B$-rate sign retrieval with nonvanishing witness. |
| [`ShiftInvariantBasic.lean`](Papers/arxiv_2507_22468/ShiftInvariantBasic.lean) | Section 1 (`\eqref{Vspace.def}`, `\eqref{sampling.def.eq1}`), Section 4 | Shift-invariant spaces $V^p(\phi)$, hat generator and counterexample, separated/uniqueness/sampling sets, and continuity of compactly generated shifts. |
| [`ShiftInvariantCpr.lean`](Papers/arxiv_2507_22468/ShiftInvariantCpr.lean) | Section 4 | Two-reference (`\label{complete.cpr.thm1}`, Thm. 4.2) and adjacent-order (`\label{cpr.adj.thm}`, Thm. 4.3) conjugate phase retrieval, non-collinear sample existence, and real-valued sign retrieval (`\label{cpr.real.prop}`, Prop. 4.4). |
| [`ShiftInvariantWitness.lean`](Papers/arxiv_2507_22468/ShiftInvariantWitness.lean) | Section 4 (non-vacuity for $V^2(\phi)$) | Concrete proof that the shifted integer lattice `ℤ + 1` (`x n = n + 1`) is a sampling set for `V²(hatGenerator)` and explicit joint intended-domain non-collinear `V²(hatGenerator)` signal witness. |
| [`ReconstructionTwoRef.lean`](Papers/arxiv_2507_22468/ReconstructionTwoRef.lean) | Section 4 Algorithm 1 | Closed-form two-reference sample reconstruction (`reconstructTwoRef`), exactness up to conjugate phase, and uniqueness in `V^p(φ)`. |
| [`ReconstructionCirculant.lean`](Papers/arxiv_2507_22468/ReconstructionCirculant.lean) | Section 4 Algorithm 2 | Explicit $2 \times 2$ solver, forward/backward distance-2 circulant sequence reconstruction (`reconstructCirculant`), and full `PW²_B` WSK series recovery. |
| [`BandlimitedL1Basic.lean`](Papers/arxiv_2507_22468/BandlimitedL1Basic.lean) | Section 5 | $L^2$ conjugation (`conjLp`), Hermitian symmetry of real-valued transforms, and $L^1([-B, B])$ Fourier-inverse (`fourierInvIcc`) with entireness and shifted Nyquist uniqueness/isometry. |
| [`BandlimitedL1Cpr.lean`](Papers/arxiv_2507_22468/BandlimitedL1Cpr.lean) | Section 5 | McDonald's real-line lemma and shifted $4B$-rate conjugate phase retrieval for `fourierInvIcc`. |
| [`StftCpr.lean`](Papers/arxiv_2507_22468/StftCpr.lean) | Section 5 | $4B$-rate and $3\times$ Nyquist STFT conjugate phase retrieval in both `L²` (`Gabor.stft`) and pointwise (`Gabor.stftFun`) forms. |
| [`StftReconstruction.lean`](Papers/arxiv_2507_22468/StftReconstruction.lean) | Section 5 Remark | Circulant STFT reconstruction, full `PW²_B` WSK recovery for integrable window $\psi \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, Gaussian-window non-vacuity witness, and `|ξ|^{-1/3}` spectral counterexample. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2507_22468'
lake exe axioms --module 'Papers.arxiv_2507_22468'
```
