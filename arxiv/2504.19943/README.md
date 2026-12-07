# SUSY Hierarchies of Jaynes-Cummings Hamiltonians with Different Detuning Parameters

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **İsmail Burak Ateş, Şengül Kuru, and Javier Negro**, *"SUSY hierarchies of
Jaynes-Cummings Hamiltonians with different detuning parameters"*, `arXiv:2504.19943v2`
(*Physica Scripta* **100** (2025) 085233).

## Formalization Notes

Source: İsmail Burak Ateş, Şengül Kuru, and Javier Negro, *"SUSY hierarchies of Jaynes-Cummings
Hamiltonians with different detuning parameters"*, `arXiv:2504.19943v2`
(`25_JC_13august_arxiv_V2.tex`).

All four discrepancies below are localized sign or shift slips in displayed equations; the
surrounding supersymmetric intertwining constructions, partner Hamiltonians, and spectral
conclusions of `arXiv:2504.19943v2` hold once these formulas are written consistently.

---

### 1. Analytic Continuation Prefactor Between Physical and Nonphysical Hermite Functions

- **Source location**: Section 2.1, unnumbered display on line 318 (immediately after
  Eq. (2.10)), `arXiv:2504.19943v2`.
- **Printed statement**:
  $$\psi_n(i x) = i^n \phi_{-1-n}(x), \qquad n = 0, 1, 2, 3, \dots$$
- **Note**: Equation (2.9) fixes $\phi_{-1}(x) = \pi^{-1/4} e^{x^2 / 2}$, and Eq. (2.10)
  defines $\phi_{-n-1}$ recursively via $a^- \phi_{-n} = \sqrt{-n}\,\phi_{-n-1}$ and
  $a^+ \phi_{-n-1} = \sqrt{-n}\,\phi_{-n}$ for $n \ge 1$. At $n = 1$,
  $a^- \phi_{-1}(x) = \frac{1}{\sqrt{2}}(\partial_x + x)\phi_{-1}(x) = \sqrt{2}\,x\,\phi_{-1}(x)$,
  whereas $\psi_1(i x) = \sqrt{2}\,(i x)\,\pi^{-1/4} e^{x^2 / 2} = i \sqrt{2}\,x\,\phi_{-1}(x)
  = i\,a^- \phi_{-1}(x)$. Under either branch $s \in \{i, -i\}$ of $s^2 = -1$ in
  $a^- \phi_{-1} = s \phi_{-2}$, one obtains $\phi_{-2}(x) = \mp i \sqrt{2}\,x\,\phi_{-1}(x)$, so
  $i^1 \phi_{-2}(x) = \pm \sqrt{2}\,x\,\phi_{-1}(x)$ is real for $x \in \mathbb{R} \setminus \{0\}$,
  whereas $\psi_1(i x)$ is purely imaginary and nonzero. With the principal branch
  $\sqrt{-n} = i\sqrt{n}$, the exact identity for all $n \in \mathbb{N}$ is
  $$\psi_n(i x) = (-1)^n \phi_{-1-n}(x).$$
- **Lean formalization (`Papers/arxiv_2504_19943/HermiteStates.lean`)**:
  - Amended theorem: `Papers.arxiv_2504_19943.hermiteComplex_I_mul`
  - Counterexample to printed prefactor (for every $s \in \mathbb{C}$ with $s^2 = -1$ at
    $n = 1, x = 1$): `Papers.arxiv_2504_19943.erratum_line318_analytic_continuation`

---

### 2. Upper Spinor Amplitude Sign in the Anti-JC Excited Eigenfunctions

- **Source location**: Section 4, Eq. (4.7), line 590, `arXiv:2504.19943v2`.
- **Printed statement**:
  $$\widetilde{\varepsilon}_n^\pm = n \pm \sqrt{\delta^2 + n\lambda^2}, \qquad
    \widetilde{\Psi}_n^\pm = \begin{pmatrix}
      (-\delta \pm \sqrt{\delta^2 + n\lambda^2})\,\psi_n \\[1ex]
      \sqrt{n}\,\lambda\,\psi_{n-1}
    \end{pmatrix}.$$
- **Note**: Because $L = \mathrm{diag}(-a^+, a^-)$ carries a minus sign in its upper-left
  entry (Eq. (4.2)) and $H_{\mathrm{aJC}} = \begin{pmatrix} a^+ a^- + \delta & -\lambda a^+ \\
  -\lambda a^- & a^- a^+ - \delta \end{pmatrix}$ carries minus signs in its off-diagonal entries
  (Eq. (4.3)), acting with $L$ on $\Psi_n^\pm$ (Eq. (2.12)) multiplies the upper component by
  $-\sqrt{n}$:
  $$L \Psi_n^\pm = \sqrt{n} \begin{pmatrix}
    -(\delta \pm \sqrt{\delta^2 + n\lambda^2})\,\psi_n \\[1ex]
    \sqrt{n}\,\lambda\,\psi_{n-1}
  \end{pmatrix}.$$
  With the printed coefficient $-\delta \pm \sqrt{\delta^2 + n\lambda^2}$,
  the lower component of $(H_{\mathrm{aJC}} - \widetilde{\varepsilon}_n^\pm)\widetilde{\Psi}_n^\pm$
  equals $\mp 2\sqrt{n}\,\lambda\sqrt{\delta^2 + n\lambda^2}\,\psi_{n-1} \ne 0$ for every
  $\lambda \ne 0$, $\delta \in \mathbb{R}$, and $n \ge 1$.
- **Lean formalization (`Papers/arxiv_2504_19943/AntiJaynesCummings.lean`)**:
  - Repaired eigenstate & eigenvalue theorem: `Papers.arxiv_2504_19943.ajcStateSchwartz`,
    `Papers.arxiv_2504_19943.ajcSchwartzOp_ajcStateSchwartz`
  - Counterexample to printed spinor: `Papers.arxiv_2504_19943.erratum_eq47_ajc_eigenstate`

---

### 3. Radical Sign Inside the Second Physical-Seed Partner Eigenfunctions

- **Source location**: Section 5.2 ("Second option: $\Psi_0$ and $\Psi_1^-$"), Eq. (5.30),
  line 1162, `arXiv:2504.19943v2`.
- **Printed statement**:
  $$\widetilde{\varepsilon}_n^\pm = (n + 1) \pm \sqrt{\delta^2 + (n + 1)\lambda^2}, \qquad
    \widetilde{\Psi}_n^\pm = \begin{pmatrix}
      (-\sqrt{\delta^2 - \lambda^2} \pm \sqrt{\delta^2 + (n + 1)\lambda^2})\,\psi_{n-1} \\[1ex]
      \sqrt{n}\,\lambda\,\psi_n
    \end{pmatrix}.$$
- **Note**: The partner Hamiltonian $\widetilde{H}_{\mathrm{aJC}}^{(-1)}$ in Eq. (5.29)
  (line 1150) has detuning parameter $-\sqrt{\delta^2 + \lambda^2}$ (as noted in the prose on
  line 1158), whereas Eq. (5.30) copies $-\sqrt{\delta^2 - \lambda^2}$ from Eq. (5.15). Replacing
  $-\sqrt{\delta^2 - \lambda^2}$ by $-\sqrt{\delta^2 + \lambda^2}$ yields the true eigenfunctions
  of $\widetilde{H}_{\mathrm{aJC}}^{(-1)}$ intertwined by $L_4$. For every $\delta \in \mathbb{R}$,
  $\lambda \ne 0$, $n \ge 1$, and any complex branch $s^2 = \delta^2 - \lambda^2$, the printed
  spinor fails the eigenvalue equation because $s \ne \sqrt{\delta^2 + \lambda^2}$.
- **Lean formalization (`Papers/arxiv_2504_19943/PhysicalPartners.lean`)**:
  - Repaired eigenstate & eigenvalue theorem: `Papers.arxiv_2504_19943.physPartner4StateSchwartz`,
    `Papers.arxiv_2504_19943.physPartner4SchwartzOp_physPartner4StateSchwartz`
  - Counterexamples to printed spinor (real and arbitrary complex branch):
    `Papers.arxiv_2504_19943.erratum_eq530_partner_eigenstate`,
    `Papers.arxiv_2504_19943.erratum_eq530_partner_eigenstate_complex`

---

### 4. Omitted `+ k I` Shift in the Dirac-Like Decomposition of the Resonant Hierarchy

- **Source location**: Section 6, Eq. (6.4), lines 1373–1388, `arXiv:2504.19943v2`.
- **Printed statement**:
  $$H_{\mathrm{JC}}^k =
    \begin{pmatrix} a^- a^+ & 0 \\ 0 & a^+ a^- \end{pmatrix}
    + \lambda \begin{pmatrix} \sqrt{k} & a^- \\ a^+ & -\sqrt{k} \end{pmatrix}
    = N_e + \lambda H_{\mathrm{HO}}^k.$$
- **Note**: Equation (6.1) (lines 1350–1356) defines
  $$H_{\mathrm{JC}}^k =
    \begin{pmatrix}
      a^- a^+ + \lambda\sqrt{k} & \lambda a^- \\[1ex]
      \lambda a^+ & a^+ a^- - \lambda\sqrt{k}
    \end{pmatrix} + k I = N_e + k I + \lambda H_{\mathrm{HO}}^k,$$
  and the intertwining relation $L_k H_{\mathrm{JC}}^k = H_{\mathrm{JC}}^{k-1} L_k$ of Eq. (6.3)
  relies on this $+ k I$ shift because $L_k N_e = (N_e - I) L_k$ while
  $L_k H_{\mathrm{HO}}^k = H_{\mathrm{HO}}^{k-1} L_k$. Dropping $+ k I$ in Eq. (6.4) changes the
  operator by $k I \ne 0$ for every $k \ge 1$ and breaks Eq. (6.3).
- **Lean formalization (`Papers/arxiv_2504_19943/ResonantHierarchy.lean`)**:
  - Repaired decomposition:
    `Papers.arxiv_2504_19943.resonantJCSchwartzOp_eq_excitationNumber_add_diracHO`
  - Counterexamples to the unshifted Eq. (6.4) operator and its failure to satisfy Eq. (6.3) for
    all $k \ge 1$: `Papers.arxiv_2504_19943.erratum_eq64_missing_shift`,
    `Papers.arxiv_2504_19943.erratum_eq64_fails_intertwine`

## Source & Attribution

- **Title**: *SUSY hierarchies of Jaynes-Cummings Hamiltonians with different detuning parameters*
- **Author(s)**: İsmail Burak Ateş, Şengül Kuru, Javier Negro
- **Copyright**: Copyright © 2025 İsmail Burak Ateş, Şengül Kuru, Javier Negro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19943 (`arXiv:2504.19943v2`); DOI: https://doi.org/10.1088/1402-4896/adf5fd; Phys.Scr. 100 (2025) 085233 (Rank #164)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, spectral decompositions, Darboux intertwining relations, symmetry
factorizations, iterated SUSY partner sequences, resonant Dirac-oscillator hierarchies, and
spectral diagrams (Figures 1–5) from Sections 2–6 of `arXiv:2504.19943v2` are
formalized inside `namespace Papers.arxiv_2504_19943` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or external hypotheses.

Physical wavefunctions and Hamiltonians act on the two-component Schwartz spinor space
`SpinorSchwartz` (`Fin 2 → 𝓢(ℝ, ℂ)`) embedded densely in the quantum Hilbert space `SpinorLp`
(`PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure ℝ))`), while nonphysical Gaussian-growing seed
states and general matrix Darboux transformations act on `SpinorSmooth Ω`
(`Fin 2 → SmoothMap Ω ℂ`) via `PaperLib.Analysis.Distribution.SmoothMap` and
`TauCeti.hermiteHilbertBasis`.

Four localized sign or shift slips in printed formulas of `arXiv:2504.19943v2` are documented with
explicit counterexamples and amended statements in `## Formalization Notes`.

## Module Map

| Module | Source sections | Mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_19943/LadderOperators.lean` | §2.1 (Eqs. (2.6)–(2.7)) | Differential ladder operators $a^\pm = (\mp\partial_x + x)/\sqrt{2}$, $N = a^+ a^-$, and $a^- a^+$ on `SmoothMap Ω ℂ` and `𝓢(ℝ, ℂ)`, canonical commutation $[a^-, a^+] = 1$, and $L^2(\mathbb{R})$ formal adjointness |
| `Papers/arxiv_2504_19943/HermiteStates.lean` | §2.1 (Eqs. (2.8)–(2.10), line 318) | Physical Hermite states $\psi_n \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ and nonphysical Hermite states $\phi_{-n}$, $L^2(\mathbb{R})$ orthonormality and Hilbert completeness, exact kernels $\ker((a^-)^k)$ and $\ker((a^+)^k)$, and complex analytic continuation $\psi_n(ix) = (-1)^n \phi_{-1-n}(x)$ |
| `Papers/arxiv_2504_19943/MatrixDarboux.lean` | §2, §3 (Eqs. (3.2)–(3.11)) | Two-component spinor spaces, Pauli matrices connected to `TauCeti.pauli`, $U(2)$ unitary actions on $L^2(\mathbb{R}; \mathbb{C})^2$, smooth $2 \times 2$ matrix calculus, and the general matrix Darboux intertwining theorem $L H = \widetilde{H} L$ |
| `Papers/arxiv_2504_19943/JaynesCummingsModel.lean` | §2, §2.2, §3 (Eqs. (2.1)–(2.5), (2.11)–(2.14), (3.1)–(3.3)) | Dimensional and dimensionless Jaynes-Cummings Hamiltonians, excitation-number symmetry $N_e$ and invariant eigenspaces $V_n$, physical eigenstates, $L^2$ orthogonality and Hilbert completeness, nonphysical subspaces $\mathcal{W}_{-n}$ and real-spectrum criterion $n\lambda^2 \le \delta^2$, and differential realization equivalence |
| `Papers/arxiv_2504_19943/AntiJaynesCummings.lean` | §4 (Eqs. (4.1)–(4.13)) | Seed matrix $(\Psi_0^-, \Phi_0^+)$, diagonal intertwiner $L = \mathrm{diag}(-a^+, a^-)$, anti-JC Hamiltonian $H_{\mathrm{aJC}}$, $\sigma_z$/$\sigma_y$ unitary equivalences, exact spectrum and kernels, symmetry $L L^+$, and anti-anti-JC recovery of $H_{\mathrm{JC}}$ |
| `Papers/arxiv_2504_19943/NonphysicalPartners.lean` | §5.1 (Eqs. (5.1)–(5.4), (5.10)–(5.14)) | Triangular intertwiners $L_1, L_2$ from nonphysical seed pairs $(\Phi_0^+, \Phi_{-1}^-)$ and $(\Phi_0^+, \Phi_{-1}^+)$, Darboux derivations of $\widetilde{H}_{\mathrm{JC}}^{(1)}$ and $\widetilde{H}_{\mathrm{aJC}}^{(1)}$, and unitary equivalence via $T = \gamma$ |
| `Papers/arxiv_2504_19943/NonphysicalPartnerSpectra.lean` | §5.1 (Eqs. (5.5)–(5.9), (5.15)–(5.18), Fig. 3) | Detuned partner spectra and $L^2$ completeness, state correspondences, exact 2D kernels of $L_1, L_2$ on smooth spinors and $L_1^+, L_2^+$ on Schwartz spinors, conserved symmetries $S_1, S_2$, and $(\delta = 3, \lambda = 5/4)$ benchmarks |
| `Papers/arxiv_2504_19943/PhysicalPartners.lean` | §5.2 (Eqs. (5.19)–(5.34), Fig. 3) | Lower-triangular intertwiners $L_3, L_4$ from physical seed pairs $(\Psi_0^-, \Psi_1^+)$ and $(\Psi_0^-, \Psi_1^-)$, partners $\widetilde{H}_{\mathrm{JC}}^{(-1)}$ and $\widetilde{H}_{\mathrm{aJC}}^{(-1)}$, exact 2D kernels (two lost levels), symmetries $S_3, S_4$, and Eq. (5.30) radical repair |
| `Papers/arxiv_2504_19943/PartnerHierarchies.lean` | §5.3 (Fig. 4, Eqs. (5.35)–(5.38), Fig. 3) | Complete 9-arrow partner diagram (Fig. 4), bidirectional iterated hierarchies $H_{\mathrm{JC}}^{(\pm n)}$ and $H_{\mathrm{aJC}}^{(\pm n)}$, $n$-step composed intertwiners, $2n$-level gain/loss correspondences, and Fig. 3 three-partner spectral ordering |
| `Papers/arxiv_2504_19943/ResonantHierarchy.lean` | §6 (Eqs. (6.1)–(6.5), Fig. 5) | Resonant hierarchy $H_{\mathrm{JC}}^k$, step and $k$-step telescoping intertwiners $L_k$, exact $2k$-dimensional kernel of $L_k^+ \cdots L_1^+$, Dirac-oscillator hierarchy $H_{\mathrm{HO}}^k$ with $(H_{\mathrm{HO}}^k)^2 = N_e + k I$, anti-JC resonant hierarchy, and Fig. 5 nonphysical endpoint coalescence |
| `Papers/arxiv_2504_19943.lean` | Umbrella | Re-exports all ten modules of `Papers.arxiv_2504_19943` |
