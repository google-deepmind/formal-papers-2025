# Tensor Tomography for Generalized V-Line Transforms in $\mathbb{R}^2$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rahul Bhardwaj, *"Tensor tomography for a set of generalized V-line
transforms in $\mathbb{R}^2$"* (`arXiv:2502.05128v1`), proving every definition, main theorem
(Theorem 2.9 full-data explicit recovery on $\mathbb{D}_{R\sin\theta}$ and Theorem 2.10 full-disk
partial-data uniqueness on $\mathbb{D}_R$ with $d \in [0, R]$), repaired intermediate formulas, and
explicit counterexamples to verified intermediate source discrepancies **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional
axioms.

## Formalization Notes

The notes below record verified mathematical statement and proof discrepancies identified while
formalizing Rahul Bhardwaj, *"Tensor tomography for a set of generalized V-line transforms in
$\mathbb{R}^2$"* (`arXiv:2502.05128v1`, submitted 2025-02-07, compiled source
`main.tex`). Every item below concerns the compiled `.tex` body preceding `\end{document}` and is
accompanied by a compiling Lean counterexample on smooth compactly supported symmetric tensor
fields and a proved adjusted formulation under standard Lean axioms. Both headline theorems
(Theorem 2.9 and Theorem 2.10) are true as stated and proved in full generality.

---

### 1. Section 3 (`main.tex:349, 353, 360–361`, Eqs. (21)–(23)): Transverse and mixed ray-recovery arguments and odd-rank signs

- **Compiled claim (`arXiv:2502.05128v1`, `main.tex:348–363`)**:
  - For even $m$, Eq. (21) (`main.tex:349`) writes
    $$\mathcal{J}\mathbf{f}(\psi_\phi, t_d) = \mathcal{T}\mathbf{f}(\phi, d) + \mathcal{T}\mathbf{f}(\phi + \pi, 2R - d) - \mathcal{T}\mathbf{f}(\phi + \pi/2, 0),$$
    and Eq. (22) (`main.tex:353`) writes
    $(-1)^k \mathcal{K}^{(k)}\mathbf{f}(\psi_\phi, t_d) = \mathcal{M}^{(k)}\mathbf{f}(\phi, d) + \mathcal{M}^{(k)}\mathbf{f}(\phi + \pi, 2R - d) - (-1)^k \mathcal{M}^{(k)}\mathbf{f}(\phi + \pi/2, 0)$.
  - For odd $m$, Eq. (23) (`main.tex:360–361`) writes
    $$\mathcal{J}\mathbf{f}(\psi_\phi, t_d) = -\mathcal{T}\mathbf{f}(\phi, d) + \mathcal{T}\mathbf{f}(\phi + \pi, 2R - d) - \mathcal{T}\mathbf{f}(\phi + \pi/2, 0)$$
    and
    $\mathcal{K}^{(k)}\mathbf{f}(\psi_\phi, t_d) = (-1)^k \mathcal{M}^{(k)}\mathbf{f}(\phi, d) - (-1)^k \mathcal{M}^{(k)}\mathbf{f}(\phi + \pi, 2R - d) - \mathcal{M}^{(k)}\mathbf{f}(\phi + \pi/2, 0)$.
- **Note**: From Eqs. (14)–(15) (`main.tex:308–309`), the diameter-vertex identity relates
  $\mathcal{J}\mathbf{f}(\phi + \pi/2, 0) = (-1)^m \mathcal{T}\mathbf{f}(\phi, 2R)$ and
  $\mathcal{K}^{(k)}\mathbf{f}(\phi + \pi/2, 0) = (-1)^k \mathcal{M}^{(k)}\mathbf{f}(\phi, 2R)$,
  not $\mathcal{T}\mathbf{f}(\phi + \pi/2, 0)$ or $\mathcal{M}^{(k)}\mathbf{f}(\phi + \pi/2, 0)$.
  Moreover, for odd $m$, Eq. (23) also flips the sign of the diameter term on $\mathcal{J}$ (giving
  $-\mathcal{T}(\phi+\pi/2, 0)$ instead of $+\mathcal{T}(\phi, 2R)$) and omits $(-1)^k$ on
  $\mathcal{M}^{(k)}$.
- **Counterexamples**:
  - `Papers.arxiv_2502_05128.exists_errata_transverse_scatter_counterexample`
    (`Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean`) constructs smooth compactly
    supported $2$-tensor and $1$-tensor fields in $\mathbb{D}_{R\sin\theta}$ ($R = 2$,
    $\theta = \pi/6$) refuting Eq. (21) (`main.tex:349`) and Eq. (23) line 2 (`main.tex:360`).
  - `Papers.arxiv_2502_05128.exists_errata_mixed_scatter_counterexample`
    (`Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean`) constructs smooth compactly
    supported $2$-tensor and $3$-tensor fields in $\mathbb{D}_{R\sin\theta}$ refuting Eq. (22)
    (`main.tex:353`, even $m = 2$, $k = 1$) and Eq. (23) line 3 (`main.tex:361`, odd $m = 3$,
    $k = 1$).
- **Formalized statement**:
  `Papers.arxiv_2502_05128.mixedRayTransform_scatter_eq` (and parity specializations
  `transverseRayTransform_scatter_of_even`, `mixedRayTransform_scatter_of_even`,
  `transverseRayTransform_scatter_of_odd`, `mixedRayTransform_scatter_of_odd` in
  `Papers/arxiv_2502_05128/VLineToRay.lean`) prove for all $m \in \mathbb{N}$ and $0 \le k \le m$:
  $$\mathcal{K}^{(k)}\mathbf{f}(\psi_\phi, t_d) = (-1)^k\bigl(\mathcal{M}^{(k)}\mathbf{f}(\phi, d) + (-1)^m \mathcal{M}^{(k)}\mathbf{f}(\phi + \pi, 2R - d) - \mathcal{M}^{(k)}\mathbf{f}(\phi, 2R)\bigr).$$

---

### 2. Section 3 (`main.tex:420–422`, Eq. (25)): Missing factor of $1/2$ in Radon backprojection formula

- **Compiled claim (`arXiv:2502.05128v1`, `main.tex:421`)**:
  $$f_{i_1 i_2 \cdots i_m}(\mathbf{x}) = \frac{1}{2\pi} (-\Delta)^{1/2} \int_0^{2\pi} \mathcal{R} f_{i_1 i_2 \cdots i_m}\bigl((\cos\alpha, \sin\alpha), x\cos\alpha + y\sin\alpha\bigr)\,d\alpha.$$
- **Note**: Integrating the signed Radon transform over the full circle $\alpha \in [0, 2\pi)$
  counts each unoriented line twice (since $(\alpha, p)$ and $(\alpha + \pi, -p)$ define the same
  line). Consequently, the backprojection normal operator satisfies
  $\mathcal{R}^* \mathcal{R} g = 4\pi (-\Delta)^{-1/2} g$ on $\mathbb{R}^2$, so the prefactor is
  $\frac{1}{4\pi}$ rather than $\frac{1}{2\pi}$.
- **Counterexamples**:
  - `Papers.arxiv_2502_05128.exists_halfLaplacian_radon_two_pi_inv_factor_ne`
    (`Papers/arxiv_2502_05128/HalfLaplacianInversion.lean`) exhibits a positive radial smooth
    symmetric $2$-tensor field $\mathbf{f} \in C_0^\infty(\mathbb{D}_{R\sin\theta}; S^2(\mathbb{R}^2))$
    ($R = 2$, $\theta = \pi/6$) whose component $g = f_{11}$ satisfies
    $(4\pi)^{-1} (-\Delta)^{1/2} (\mathcal{R}^* \mathcal{R} g) = g$ unconditionally via the
    hypersingular half-Laplacian `halfLaplacian`, whereas
    $(2\pi)^{-1} (-\Delta)^{1/2}(\mathcal{R}^* \mathcal{R} g)(0) = 2 g(0) \neq g(0)$.
  - `Papers.arxiv_2502_05128.exists_smoothCompact_radon_two_pi_inv_factor_ne`
    (`Papers/arxiv_2502_05128/FullDataRecovery.lean`) gives the analogous Fourier-multiplier
    (`sqrtLaplacian`) counterexample on a mean-zero bump with $(-\Delta)^{-1/2} g \in L^1(\mathbb{R}^2)$.
- **Formalized statements**:
  - `Papers.arxiv_2502_05128.integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian`
    (`Papers/arxiv_2502_05128/FullDataRecovery.lean`) proves
    $\mathcal{R}^* \mathcal{R} g = 4\pi (-\Delta)^{-1/2} g$ for all $g \in C_0^\infty(\mathbb{R}^2)$.
  - `Papers.arxiv_2502_05128.halfLaplacian_integral_scalarRadonTransform_eq` and
    `Papers.arxiv_2502_05128.full_data_recovery_explicit_backprojection`
    (`Papers/arxiv_2502_05128/HalfLaplacianInversion.lean`) prove the repaired $\frac{1}{4\pi}$
    Eq. (25) inversion and explicit backprojection tensor recovery for all
    $\mathbf{f} \in C_0^\infty(\mathbb{D}_{R\sin\theta}; S^m(\mathbb{R}^2))$ without any $L^1$
    integrability restriction on $(-\Delta)^{-1/2} g$ (and `halfLaplacian_eq_sqrtLaplacian`
    establishes exact agreement with the Fourier-multiplier definition `sqrtLaplacian` whenever
    $h \in L^1$ and $2\pi\|\xi\|\widehat{h} \in L^1$).

---

### 3. Section 4 (`main.tex:478–488, 522–550`, Eqs. (32)–(38)): Channel phase weights, stray $e^{in\beta}$ in radial integrals, and spurious factor $i$ in Proposition 4.2

- **Compiled claim (`arXiv:2502.05128v1`, `main.tex:478–488, 522–550`)**:
  - Eqs. (35)–(37) (`main.tex:522–545`)
    keep an un-evaluated $e^{in\beta}$ inside the $x$-axis radial integrals $\int_t^R$ (where
    $\beta = 0$) and assign the single phase factor $e^{2i\theta}$ to every scattered integral $\int_I$.
  - Eq. (38) (`main.tex:549`) writes
    $F_n(t) + G_n(t) = \int_t^R [a_n(r) + c_n(r)] e^{in\beta}\,dr + \int_I [a_n(r) + c_n(r)] e^{in\beta} e^{2i\theta}\,ds$.
  - Proposition 4.2 Eqs. (32)–(34) (`main.tex:478–488`) omit channel decoupling on the scattered
    branch, keeping a single component ($a_n$, $b_n$, or $c_n$) with uniform phase $e^{2i\theta}$,
    stray $e^{in\beta}$ on $\int_t^R$, and a spurious factor $i$ on the right-hand side of Eq. (32)
    (`4i(...)` instead of `4(...)`).
- **Note**: Setting $\phi \mapsto \phi + \theta$ in $\cos^2(\phi + \theta)$,
  $\sin^2(\phi + \theta)$, and $\cos(\phi+\theta)\sin(\phi+\theta)$ produces the three distinct
  Fourier channel weights $1$ on $u^+_n = a_n + c_n$, $e^{-2i\theta}$ on
  $u^{-,+}_n = a_n - c_n + 2ib_n$, and $e^{2i\theta}$ on $u^{-,-}_n = a_n - c_n - 2ib_n$ (rather than
  a uniform $e^{2i\theta}$), and $\beta = 0$ on the first leg $\int_t^R$ gives $e^{in\beta} = 1$.
  Because the three channels carry distinct weights $1, e^{-2i\theta}, e^{2i\theta}$, the scattered
  parts of Proposition 4.2 couple $a_n, b_n, c_n$ rather than simplifying to single-component
  integrals with $e^{2i\theta}$; moreover, the radial part of Eq. (32) has factor $4$, not $4i$.
- **Counterexamples**:
  - `Papers.arxiv_2502_05128.exists_errata_prop_4_1_counterexample`
    (`Papers/arxiv_2502_05128/PartialDataDecoupling.lean`) refutes Eq. (38),
    Eq. (32), and Eq. (34) at $R = 2$, $\theta = \pi/6$, $t = 1/4$, $n = 0$ on a smooth radial trace
    $2$-tensor field.
  - `Papers.arxiv_2502_05128.exists_errata_prop_4_1_b_counterexample`
    (`Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean`) refutes Eq. (33) at $R = 2$,
    $\theta = \pi/6$, $t = 1/4$, $n = 0$ on a smooth radial off-diagonal $2$-tensor field ($a_n = c_n = 0$).
- **Amended theorems**:
  `four_mul_dataFourierF_eq`, `four_mul_dataFourierG_eq`, `four_mul_dataFourierH_eq`,
  `decoupledData1_eq_channelIntegral`, `decoupledData2_eq_channelIntegral`,
  `decoupledData3_eq_channelIntegral`, `repaired_fourierCoeff_a`, `repaired_fourierCoeff_b`, and
  `repaired_fourierCoeff_c` (`Papers/arxiv_2502_05128/PartialDataDecoupling.lean`).

---

### 4. Section 4 (`main.tex:592–615, 648–697`, Theorem 4.3 & Eqs. (44)–(46)): Spurious $e^{i\theta}$ kernel denominator, single-channel division, and numerator typos

- **Compiled claim (`arXiv:2502.05128v1`, `main.tex:592–615, 678–697`)**:
  Theorem 4.3 and Eqs. (44)–(46) express
  $\mathcal{P}a_n(s)$, $\mathcal{P}b_n(s)$, $\mathcal{P}c_n(s)$ with the single denominator
  $4[(s-1)^{-1} + \mathcal{P}h_n(s-1)]$ containing an extra $e^{i\theta}$ factor in $h_n$, omit
  $-G_{n-2}$ and write $2H_{n-2}$ in $\mathcal{A}_n(s)$, and write
  $2\mathcal{P}(H_{n-2} + H_{n+2})(s-1) - i\mathcal{P}(F_{n-2} - F_{n+2}) + (2G_n - G_{n+2})(s-1)$
  in $\mathcal{B}_n(s)$ (with `main.tex:668, 693` parenthesizing the $F, G$ terms as
  $-i\mathcal{P}(F_{n-2} - F_{n+2} + 2G_n - G_{n+2})(s-1)$).
- **Note**: Dividing must be performed **before** recombining the channels: for each
  channel weight $\alpha \in \{1, e^{-2i\theta}, e^{2i\theta}\}$, the decoupled symbol is
  $M_{\theta, n, \alpha}(s) = (s - 1)^{-1} + \alpha\,\mathcal{P}(K_n)(s - 1)$ where `vLineKernel`
  $K_n$ has no $e^{i\theta}$ prefactor (`main.tex:650` drops from $e^{2i\theta}$ to $e^{i\theta}$),
  and $(a_n, b_n, c_n)$ are linear combinations of the three distinct quotients
  $\mathcal{P}(D_j)(s-1) / M_{\theta,n,\alpha_j}(s)$. In addition, the $\mathcal{A}_n(s)$ numerator
  is missing $-G_{n-2}$ and doubles $H_{n-2}$, while dividing Eq. (33) by $i$ gives the $G$-term
  $+i\mathcal{P}(G_{n-2} - G_{n+2})(s-1)$ (equivalently $-(G_{n-2} - G_{n+2})$ inside
  $-i\mathcal{P}(\cdots)$), which $\mathcal{B}_n(s)$ replaces by $(2G_n - G_{n+2})(s-1)$ (at
  `main.tex:598`) or $+2G_n - G_{n+2}$ inside $-i\mathcal{P}(\cdots)$ (at `main.tex:668, 693`);
  furthermore, line 660 omits the $-1$ shift in the $H$-Mellin term.
- **Counterexamples**:
  - `Papers.arxiv_2502_05128.exists_errata_mellin_theorem_counterexample`
    (`Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean`) refutes the un-amended formula
    for $\mathcal{P}a_0(2)$ (`main.tex:595`) at $R = 2$, $\theta = \pi/6$ on a smooth radial
    symmetric $2$-tensor field.
  - `Papers.arxiv_2502_05128.exists_errata_mellin_theorem_bc_counterexample`
    (`Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean`) refutes both parenthesizations
    of the un-amended formula for $\mathcal{P}b_0(2)$ (`main.tex:598, 668, 693`) as well as the
    un-amended formula for $\mathcal{P}c_0(2)$ (`main.tex:602`).
- **Amended theorems**:
  - `repaired_mellin_decoupledData1/2/3`, `repaired_mellin_tensorFourierA/B/C`, and
    `repaired_mellinInv_tensorFourierA/B/C` (`Papers/arxiv_2502_05128/PartialDataRecovery.lean`),
    with vertical integrability proved unconditionally via `verticalIntegrable_mellin_of_contDiff_supp`.
  - `exists_contour_mellinSymbol_ne_zero` (`Papers/arxiv_2502_05128/PartialDataSymbolAsymp.lean`)
    proves that for every interval $(a, b) \subset (1, \infty)$ there exists $c \in (a, b)$ avoiding
    all zeros of the three channel symbols for every $n \in \mathbb{Z}$, yielding the unconditional
    Fourier–Mellin series reconstruction theorem `exists_repaired_mellin_series_recovery`
    (`Papers/arxiv_2502_05128/PartialDataRecovery.lean`).

---

### 5. Section 4 (`main.tex:658–698`, proof of Theorem 2.10): Mellin truncation gap on $\mathbb{D}_R \setminus \mathbb{D}_{R\sin\theta}$ and full-disk proof of Theorem 2.10

- **Compiled proof step (`arXiv:2502.05128v1`, `main.tex:280–282, 455–456, 658–698`)**:
  Theorem 2.10 considers
  $\mathbf{f} \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ with data on $d \in [0, R]$
  ($t = R - d \in [0, R]$), and Section 4 applies the Mellin transform
  $\mathcal{P}f(s) = \int_0^\infty p^{s-1} f(p)\,dp$ directly to $F_n, G_n, H_n$.
- **Note**: For a tensor field supported in the outer annulus
  $\mathbb{D}_R \setminus \mathbb{D}_{R\sin\theta}$, the scattered ray emanating from $t \in (R, R / \sin\theta)$
  (corresponding to $d = R - t \in (R(1 - (\sin\theta)^{-1}), 0)$) passes at minimum distance
  $t\sin\theta < R$ from the origin and still intersects $\mathrm{supp}(\mathbf{f})$. Thus
  $F_n(t), G_n(t), H_n(t)$ need not vanish for $t \in (R, R / \sin\theta)$, so the Mellin transform
  over $t \in (0, \infty)$ is not directly determined by $d \in [0, R]$ alone.
  `Papers.arxiv_2502_05128.exists_partial_data_annulus_truncation_counterexample`
  (`Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean`) constructs an explicit smooth
  radial $2$-tensor field supported in $\mathbb{D}_R \setminus \mathbb{D}_{R\sin\theta}$ ($R = 5$,
  $\theta = \pi/6$) satisfying $F_0(6) \neq 0$ at $t = 6 \in (R, R/\sin\theta)$.
- **Full-disk Theorem 2.10 proved as stated**: Despite this intermediate Mellin-truncation gap,
  **Theorem 2.10 itself is true on the full disk $\mathbb{D}_R$ with
  $d \in [0, R]$**. When $g(t) = \mathrm{channelIntegral}(R, \theta, n, \alpha, u, t)$ vanishes on
  $(0, R)$ for $u \in C^\infty(\mathbb{R})$ supported in $[0, R_0]$ ($R_0 < R$), the tail Mellin
  transform $L(z) = \int_R^{R_0/\sin\theta} t^{z-1} g(t)\,dt$ is an entire function of exponential
  type $\le (a - x_0) = \log(R_0 / (R\sin\theta)) < a = -\log\sin\theta$ that factors on
  $\mathbb{C} \setminus \mathbb{R}$ as $M_{\theta, n, \alpha}(z + 1) \cdot \mathcal{M}u(z + 1)$.
  By contour-deformed symbol asymptotics and Rouché's theorem
  (`exists_many_zeros_mellinSymbolExt` in `PartialDataSymbolZeros.lean`), the analytic continuation
  `mellinSymbolExt` has at least $(a / \pi) r - C$ non-real zeros inside $|z| \le r$, exceeding the
  maximum zero density $(a - x_0)/\pi$ permitted by Jensen's formula unless $L \equiv 0$, which
  forces $g \equiv 0$ on $(0, \infty)$ and hence $u \equiv 0$ (`eq_zero_of_channelIntegral_eqOn_Ioo`
  in `PartialDataFullDiskUniqueness.lean`).
  - `Papers.arxiv_2502_05128.partial_data_recovery_unique` and
    `Papers.arxiv_2502_05128.eq_zero_of_partial_vlineTransform_eq_zero`
    (`Papers/arxiv_2502_05128/PartialDataRecovery.lean`) prove exact Theorem 2.10 for all
    $\mathbf{f}_1, \mathbf{f}_2 \in C_0^\infty(\mathbb{D}_R; S^2(\mathbb{R}^2))$ on $d \in [0, R]$
    and $\phi \in [0, 2\pi)$.
  - `Papers.arxiv_2502_05128.exists_partial_data_recovery_witness`
    (`Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean`) witnesses non-vacuity on
    $\mathbb{D}_R$ with genuine support outside $\mathbb{D}_{R\sin\theta}$.

---

### Minor Notational Typos Handled Directly

The following non-structural notational typos in `main.tex` are normalized silently in the
formalization:
- `main.tex:238`: stray superscript $\perp$ on $i_{k+1}$ in the prose index expansion of
  $(\mathbf{u}_\phi^\perp)^k \mathbf{u}_\phi^{m-k}$ following Eq. (5) (Definition 2.3).
- `main.tex:258`: $\mathcal{K}^{(k)}\mathbf{f}(\psi, p) = \mathcal{J}\mathbf{f}(\mathbf{w}, p)$
  writes $\mathcal{J}$ for $\mathcal{K}^{(k)}$ (`mixedRayTransform`).
- `main.tex:371, 393`: Eq. (24) and the vector $Y$ below it write
  $\mathcal{K}^2$ where $\mathcal{K}^{(1)}$ (or $\mathcal{K}^{(m-1)}$ ordering) is intended.
- `main.tex:678–687`: the internal LaTeX equation labels for Eq. (45) and Eq. (46)
  (`eq: Fourier coefficient of f_22` and `eq: Fourier coefficient of f_12`) are interchanged
  relative to $b_n$ and $c_n$.

## Source & Attribution

- **Title**: *Tensor tomography for a set of generalized V-line transforms in $\mathbb{R}^2$*
- **Author(s)**: Rahul Bhardwaj
- **Copyright**: Copyright © 2025 Rahul Bhardwaj (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.05128 (`arXiv:2502.05128v1`, submitted 2025-02-07); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Figures

- **Headline theorems**:
  - Theorem 2.9 (`main.tex:274–276`): proved via both Fourier-slice
    inversion (`full_data_recovery_explicit`, `full_data_recovery_unique`,
    `eq_zero_of_vlineTransform_eq_zero`) and the repaired $\frac{1}{4\pi}$ Eq. (25) half-Laplacian
    backprojection formula (`full_data_recovery_explicit_backprojection`).
  - Theorem 2.10 (`main.tex:280–282`): proved in full generality on
    $\mathbb{D}_R$ with $d \in [0, R]$ (`partial_data_recovery_unique`,
    `eq_zero_of_partial_vlineTransform_eq_zero`), together with the repaired Proposition 4.2,
    Theorem 4.3, and unconditional Fourier–Mellin series reconstruction
    (`exists_repaired_mellin_series_recovery`).
- **Figures**: The four geometric schematic figures referenced in `main.tex` (`Broken_lines_1.pdf`,
  `Set_of_V-lines_1.pdf`, `B_0_t_1.pdf`, `B_0_t.pdf`) illustrate the definitions that are already
  completely specified symbolically in Sections 2 and 4; no theorem relies on an unstated
  diagrammatic assumption.

## Canonical Upstream Reuse

The formalization builds directly on canonical shared carriers and analytic theorems from `Mathlib`,
`TauCeti`, and `PaperLib`:
- **Radon transform & nonlocal symbols**: `PaperLib.Analysis.RadonTransform.PlanarProjection`,
  `PaperLib.Analysis.RadonTransform.GaussianInversion`, and `PaperLib.Analysis.PDE.Nonlocal`.
- **Fourier analysis, polar measures & complex analysis**:
  `TauCeti.Analysis.Fourier.{Continuous, Decay, FourierCoeffOn, Integrable, Inversion}`,
  `TauCeti.Analysis.Complex.Conformal.Rouche`, `Mathlib.Analysis.Complex.JensenFormula`,
  `TauCeti.MeasureTheory.Constructions.HaarToSphere`,
  `TauCeti.MeasureTheory.Function.Jacobian.OneDim`, and
  `TauCeti.Analysis.SpecialFunctions.Complex.Arg`.
- **Mellin transform & inversion**: `Mathlib.Analysis.{MellinTransform, MellinInversion}` and
  `PaperLib.Analysis.MellinTransform.{Strip, Convolution, Inversion}`.

## Module Inventory

| Module | Contents & Key Theorems |
|:--- |:--- |
| `Papers/arxiv_2502_05128.lean` | Root export module re-exporting all submodules below. |
| [`Basic.lean`](Papers/arxiv_2502_05128/Basic.lean) | `SymmetricTensor m` on `EuclideanSpace ℝ (Fin 2)`, `IsSmoothCompactInDisk`, broken-ray vectors, `mixedVLineTransform`, `mixedRayTransform`, `scalarRadonTransform` (`= planarRadonTransform`), `exists_nondegenerate_symmetricTensor2_witness`. |
| [`VLineToRay.lean`](Papers/arxiv_2502_05128/VLineToRay.lean) | Diameter-vertex reductions (`mixedVLineTransform_two_mul_radius`) and antipodal broken-ray recovery (`mixedRayTransform_scatter_eq`, even/odd cases, `mixedRayTransform_determined_by_vlineData`). |
| [`TensorMatrix.lean`](Papers/arxiv_2502_05128/TensorMatrix.lean) | Standard multi-indices, reflection matrix `tensorMatrixA` with `tensorMatrixA_mul_self` ($A(\psi)^2 = I_{m+1}$), `mixedRayTransform_eq_sum_tensorMatrixA`, `scalarRadonTransform_comp_eq_sum_tensorMatrixA`, `assembleSymmetricTensor`. |
| [`FullDataRecovery.lean`](Papers/arxiv_2502_05128/FullDataRecovery.lean) | Fourier projection-slice Radon inversion (`reconstructFromScalarRadon_eq`), normal-operator identity (`integral_scalarRadonTransform_eq_four_pi_mul_invSqrtLaplacian`), `reconstructTensorFromVLine`, `full_data_recovery_explicit`, `full_data_recovery_unique`, `eq_zero_of_vlineTransform_eq_zero`, `exists_full_data_recovery_witness`, and Fourier-multiplier `1/(2π)` counterexample. |
| [`HalfLaplacianInversion.lean`](Papers/arxiv_2502_05128/HalfLaplacianInversion.lean) | Hypersingular `halfLaplacian`, unconditional Eq. (25) Radon inversion (`halfLaplacian_integral_scalarRadonTransform_eq`) with zero $L^1$ restriction on $(-\Delta)^{-1/2} g$, compatibility `halfLaplacian_eq_sqrtLaplacian`, `reconstructTensorFromVLineBackproj`, `full_data_recovery_explicit_backprojection`, and positive-bump `1/(2π)` counterexample `exists_halfLaplacian_radon_two_pi_inv_factor_ne`. |
| [`PartialDataMellin.lean`](Papers/arxiv_2502_05128/PartialDataMellin.lean) | Polar tensor components `polarComp11/12/22`, reparametrized V-line data `vLineF/G/H`, angular Fourier coefficients, pointwise `HasSum`, and `fourier_uniqueness_polarComp`. |
| [`PartialDataFourierKernel.lean`](Papers/arxiv_2502_05128/PartialDataFourierKernel.lean) | Two-branch broken-ray polar geometry, Jacobian simplification `paperKernelTrig_eq_vLineKernel`, and Mellin-convolution reduction `brokenRayAngularIntegral_eq_mellinMulConv`. |
| [`PartialDataDecoupling.lean`](Papers/arxiv_2502_05128/PartialDataDecoupling.lean) | Decoupled channels `uPlus`/`uMinusPlus`/`uMinusMinus`, exact mode expansions `four_mul_dataFourier{F,G,H}_eq`, `decoupledData{1,2,3}_eq_channelIntegral`, `repaired_fourierCoeff_{a,b,c}`, and `exists_errata_prop_4_1_counterexample`. |
| [`PartialDataMellinSymbols.lean`](Papers/arxiv_2502_05128/PartialDataMellinSymbols.lean) | Channel Mellin symbols `mellinSymbol θ n α s`, `mellin_channelIntegral`, `analyticOnNhd_mellinSymbol`, `exists_mellinSymbol_ne_zero`, and `eq_zero_of_mellinSymbol_mul_mellin_eq_zero`. |
| [`PartialDataSymbolAsymp.lean`](Papers/arxiv_2502_05128/PartialDataSymbolAsymp.lean) | Section 4 Mellin identities (`mellin_rpow_mul`, `mellin_pow_mul`, `mellin_integral_Ioi`), `exists_contour_mellinSymbol_ne_zero`, and analytic continuation `mellinSymbolExt` with conjugation symmetry `mellinSymbolExt_conj`. |
| [`PartialDataSymbolContour.lean`](Papers/arxiv_2502_05128/PartialDataSymbolContour.lean) | Upper-half-plane contour deformation `contour_inv_sqrt_asymp` for $\int_0^a e^{-zw} w^{-1/2}\,dw$. |
| [`PartialDataSymbolKernelAsymp.lean`](Papers/arxiv_2502_05128/PartialDataSymbolKernelAsymp.lean) | Uniform upper-left-quadrant asymptotic expansion `mellinSymbolExt_asymp` of the continued Mellin channel symbol. |
| [`PartialDataSymbolZeros.lean`](Papers/arxiv_2502_05128/PartialDataSymbolZeros.lean) | Rouché zero-density theorem `exists_many_zeros_mellinSymbolExt` establishing sharp non-real zero density $(-\log\sin\theta)/\pi$. |
| [`PartialDataFullDiskUniqueness.lean`](Papers/arxiv_2502_05128/PartialDataFullDiskUniqueness.lean) | Smoothness of polar Fourier modes (`contDiff_tensorFourier{A,B,C}`), vertical Mellin integrability (`verticalIntegrable_mellin_of_contDiff_supp`), and Jensen's-formula full-disk channel uniqueness `eq_zero_of_channelIntegral_eqOn_Ioo`. |
| [`PartialDataRecovery.lean`](Papers/arxiv_2502_05128/PartialDataRecovery.lean) | `mellinFourierCoeff{A,B,C}`, `repaired_mellin_tensorFourier{A,B,C}`, `repaired_mellinInv_tensorFourier{A,B,C}`, unconditional `exists_repaired_mellin_series_recovery`, and full-disk Theorem 2.10 uniqueness `partial_data_recovery_unique`, `eq_zero_of_partial_vlineTransform_eq_zero`, and `partial_data_recovery_unique_extended`. |
| [`PartialDataErrataAndWitnesses.lean`](Papers/arxiv_2502_05128/PartialDataErrataAndWitnesses.lean) | Full-disk non-vacuity witness `exists_partial_data_recovery_witness` (with outer-annulus support beyond $\mathbb{D}_{R\sin\theta}$) plus counterexamples `exists_errata_transverse_scatter_counterexample`, `exists_errata_mixed_scatter_counterexample`, `exists_errata_prop_4_1_b_counterexample`, `exists_errata_mellin_theorem_counterexample`, `exists_errata_mellin_theorem_bc_counterexample`, and `exists_partial_data_annulus_truncation_counterexample`. |
