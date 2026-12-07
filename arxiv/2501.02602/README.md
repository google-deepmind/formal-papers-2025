# Probabilistic Frames and Wasserstein Distances (`arXiv:2501.02602`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dongwei Chen and Martin Schmoll, *Probabilistic frames and Wasserstein
distances* (`arXiv:2501.02602`, source dated 2025-06-16, compiled body of
`Wasserstein2.tex` through `\end{document}`).

## Formalization Notes

The notes below record compiled-source statement discrepancies identified while formalizing
Dongwei Chen and Martin Schmoll, *Probabilistic frames and Wasserstein distances*
(`arXiv:2501.02602`, `Wasserstein2.tex`, dated
`2025-06-16`, compiled text strictly preceding `\end{document}` at line `1498`). Every entry
below includes a compiling Lean 4 counterexample satisfying all standing and local assumptions of
the paper, together with the sharp amended theorem proved under standard Lean axioms.

---

### 1. Missing Exponent in the Bures–Wasserstein Metric Display

- **Source location**: `Wasserstein2.tex`, Proposition 1.5,
  display (1.5) (line `195`) and lines `990` and `993`
  (`arXiv:2501.02602`, `2025-06-16`).
- **Note**: The displayed equations write
  $d_W(\mathbf{S}, \mathbf{T}) = \mathrm{tr}(\mathbf{S} + \mathbf{T} - 2(\mathbf{S}^{1/2}\mathbf{T}\mathbf{S}^{1/2})^{1/2})$
  instead of $d_W^2(\mathbf{S}, \mathbf{T}) = \mathrm{tr}(\mathbf{S} + \mathbf{T} - 2(\mathbf{S}^{1/2}\mathbf{T}\mathbf{S}^{1/2})^{1/2})$,
  even though line `190` defines $d_W(\mathbf{S}, \mathbf{T}) := W_2(\mathcal{P}_{\mathbf{S}}, \mathcal{P}_{\mathbf{T}})$
  and line `969` writes $W_2^2(\mathcal{P}_{\mathbf{S}}, \mathcal{P}_{\mathbf{T}}) = \mathrm{tr}(\mathbf{S} + \mathbf{T} - 2(\mathbf{S}^{1/2}\mathbf{T}\mathbf{S}^{1/2})^{1/2})$.
  Without the square root, the right-hand side equals $d_W^2$ rather than $d_W$ and fails the
  triangle inequality on $\mathbb{S}^n_{++}$.
- **Counterexample**: On $\mathbb{R}^2$, take the positive-definite matrices
  $\mathbf{S} = I_2$, $\mathbf{P} = 4 I_2$, and $\mathbf{T} = 9 I_2$. The unsquared trace
  quantity $f(\mathbf{A}, \mathbf{B}) := \mathrm{tr}(\mathbf{A} + \mathbf{B} - 2(\mathbf{A}^{1/2}\mathbf{B}\mathbf{A}^{1/2})^{1/2})$
  satisfies $f(\mathbf{S}, \mathbf{P}) = 2$, $f(\mathbf{P}, \mathbf{T}) = 2$, and
  $f(\mathbf{S}, \mathbf{T}) = 8 > 2 + 2$, whereas $d_W(\mathbf{S}, \mathbf{T}) = \sqrt{8} \neq 8$.
  Verified in `Matrix.exists_posDef_bures_unsquared_not_metric_finTwo`
  (`Papers/arxiv_2501_02602/CongruenceMatrix.lean`).
- **Formalization**: With $d_W(\mathbf{S}, \mathbf{T}) = \sqrt{\mathrm{tr}(\mathbf{S} + \mathbf{T} - 2(\mathbf{S}^{1/2}\mathbf{T}\mathbf{S}^{1/2})^{1/2})}$
  (`Matrix.frameBuresDist`), $d_W$ is a metric on $\mathbb{S}^n_+$ (`Matrix.PosSemidefBures`,
  `Matrix.frameBuresDist_triangle`, `Matrix.frameBuresDist_eq_zero_iff`) satisfying
  $d_W(\mathbf{S}, \mathbf{T}) = W_2(\mathcal{P}_{\mathbf{S}}, \mathcal{P}_{\mathbf{T}})$
  (`MeasureTheory.frameFiberDist_eq_frameBuresDist`) and the squared trace identities
  `Matrix.frameBuresDist_sq`, `Matrix.frameBuresDist_sq_eq_trace_symm`, and
  `Matrix.frameBuresDist_sq_eq_trace_optimalPushMatrix`.

---

### 2. Operator-Norm Lower Bound and Weak-$\ast$ Continuity of the Frame Map

- **Source location**: `Wasserstein2.tex`, Proposition 1.5
  display (1.6) (line `199`) and Corollary
  4.4 (lines `637–655`, `arXiv:2501.02602`, `2025-06-16`).
- **Note**:
  1. Display (1.6) and Corollary
     4.4 assert
     $\|\mathbf{S}_\mu^{1/2} - \mathbf{S}_\nu^{1/2}\|_{\mathrm{op}} \le W_2(\mu, \nu)$ and
     $\|\mathbf{S}^{1/2} - \mathbf{T}^{1/2}\|_{\mathrm{op}} \le d_W(\mathbf{S}, \mathbf{T})$
     for general positive-semidefinite frame operators. In the proof at line `652`,
     $\langle \mathbf{e}_i, \mathbf{S}_\mu^{1/2} \mathbf{e}_i \rangle$ is identified with
     $W_2(\mu, (\pi_{\mathbf{e}_i^\perp})_\# \mu) = \langle \mathbf{e}_i, \mathbf{S}_\mu \mathbf{e}_i \rangle^{1/2}$,
     which holds when $\mathbf{e}_i$ is an eigenvector of $\mathbf{S}_\mu$ (for example, when
     $\mathbf{S}_\mu$ and $\mathbf{S}_\nu$ commute), but fails in general for non-commuting
     matrices because $\langle \mathbf{e}_i, \mathbf{S}^{1/2} \mathbf{e}_i \rangle \le \langle \mathbf{e}_i, \mathbf{S} \mathbf{e}_i \rangle^{1/2}$
     strictly whenever $\mathbf{e}_i$ is not an eigenvector. Consequently,
     $\|\mathbf{S}^{1/2} - \mathbf{T}^{1/2}\|_{\mathrm{op}} \le d_W(\mathbf{S}, \mathbf{T})$
     fails on non-commuting positive-definite $2 \times 2$ matrices.
  2. Corollary 4.4 (line `637`) also states that the frame map
     $\mathcal{S} : \mathcal{P}_2(\mathbb{R}^n) \to \mathbb{S}^n_+$ is continuous in the
     weak-$\ast$ topology on $\mathcal{P}_2(\mathbb{R}^n)$. Because second moments are not
     continuous under weak-$\ast$ convergence without uniform second-moment integrability,
     $\mathcal{S}$ is discontinuous in the weak-$\ast$ topology even when restricted to
     probabilistic frames in $\mathcal{P}_{++}(\mathbb{R}^n)$.
- **Counterexamples**:
  1. On $\mathbb{R}^2$, let $\mathbf{A} = \begin{pmatrix} 10 & 0 \\ 0 & 1 \end{pmatrix}$ and
     $\mathbf{B} = \begin{pmatrix} 11 & 1 \\ 1 & 2 \end{pmatrix}$, and set
     $\mathbf{S} = \mathbf{A}^2 \in \mathbb{S}^2_{++}$,
     $\mathbf{T} = \mathbf{B}^2 \in \mathbb{S}^2_{++}$. Then
     $\|\mathbf{S}^{1/2} - \mathbf{T}^{1/2}\|_{\mathrm{op}} = \|\mathbf{A} - \mathbf{B}\|_{\mathrm{op}} = 2$,
     whereas
     $d_W(\mathbf{S}, \mathbf{T}) = \sqrt{228 - 2\sqrt{12625}} < 2$.
     The centered Gaussian probabilistic frames $\mu = \mathcal{N}(0, \mathbf{S})$ and
     $\nu = \mathcal{N}(0, \mathbf{T})$ satisfy
     $W_2(\mu, \nu) = d_W(\mathbf{S}, \mathbf{T}) < \|\mathbf{S}_\mu^{1/2} - \mathbf{S}_\nu^{1/2}\|_{\mathrm{op}}$.
     Verified in `Matrix.exists_posDef_frameBuresDist_lt_l2OpNorm_sqrt_sub_finTwo`
     (`CongruenceMatrix.lean`) and `MeasureTheory.exists_isProbFrame_wasserstein_lt_l2OpNorm_sqrt_sub_finTwo`
     (`FiberHomeomorphism.lean`).
  2. For every $n \ge 1$, the sequence of probabilistic frames
     $\mu_k = \frac{1}{2}\mathcal{N}(0, I_n) + \frac{1}{2}\bigl((1 - \frac{1}{k+1})\delta_0 + \frac{1}{k+1}\delta_{\sqrt{k+1}\,e_0}\bigr)$
     converges weakly to the probabilistic frame
     $\mu_0 = \frac{1}{2}\mathcal{N}(0, I_n) + \frac{1}{2}\delta_0$, while
     $\mathbf{S}_{\mu_k} = \frac{1}{2} I_n + \frac{1}{2} e_0 e_0^t \not\to \frac{1}{2} I_n = \mathbf{S}_{\mu_0}$.
     Verified in `MeasureTheory.exists_isProbFrame_tendsto_weak_not_tendsto_probFrameMatrix`
     (`FiberHomeomorphism.lean`).
- **Adjusted formulations**:
  - When $\mathbf{S}$ and $\mathbf{T}$ commute, $\|\mathbf{S}^{1/2} - \mathbf{T}^{1/2}\|_{\mathrm{op}} \le d_W(\mathbf{S}, \mathbf{T}) = \|\mathbf{S}^{1/2} - \mathbf{T}^{1/2}\|_F$
    (`Matrix.l2_opNorm_sqrt_sub_le_frameBuresDist_of_commute`,
    `Matrix.frameBuresDist_eq_frobenius_sqrt_sub_of_commute`,
    `MeasureTheory.l2_opNorm_sqrt_probFrameMatrix_sub_le_of_commute`).
  - For arbitrary $\mathbf{S}, \mathbf{T} \in \mathbb{S}^n_+$ and $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^n)$,
    the global inequalities
    $\|\mathbf{S}^{1/2} - \mathbf{T}^{1/2}\|_{\mathrm{op}}^2 \le \|\mathbf{S} - \mathbf{T}\|_{\mathrm{op}} \le (\sqrt{\mathrm{tr}\,\mathbf{S}} + \sqrt{\mathrm{tr}\,\mathbf{T}})\, d_W(\mathbf{S}, \mathbf{T})$
    and $d_W(\mathbf{S}, \mathbf{T}) \le \|\mathbf{S}^{1/2} - \mathbf{T}^{1/2}\|_F$
    (`Matrix.l2_opNorm_sqrt_sub_sq_le_l2_opNorm_sub`,
    `Matrix.l2_opNorm_sub_le_add_sqrt_trace_mul_frameBuresDist`,
    `Matrix.frameBuresDist_le_frobenius_sqrt_sub`,
    `MeasureTheory.l2_opNorm_sqrt_probFrameMatrix_sub_sq_le`) hold unconditionally and establish
    both topological equivalence `Matrix.posSemidefBuresHomeomorph` and $W_2$-continuity
    `MeasureTheory.continuous_wassersteinFrameMap` and
    `MeasureTheory.continuous_cfc_sqrt_wassersteinFrameMap`.

---

### 3. Equality Characterization in the Orthonormal-Basis Lower Bound on Degenerate Measures

- **Source location**: `Wasserstein2.tex`, Section 1 (lines `163–167`, `arXiv:2501.02602`,
  `2025-06-16`).
- **Note**: For $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^n)$ and an orthonormal basis
  $\{\mathbf{v}_1, \dots, \mathbf{v}_n\}$, the text states that equality holds in
  $W_2^2(\mu, \nu) \ge \sum_{i=1}^n (W_2(\mu, (\pi_{\mathbf{v}_i^\perp})_\# \mu) - W_2(\nu, (\pi_{\mathbf{v}_i^\perp})_\# \nu))^2$
  if and only if $\nu = \mathbf{T}_\# \mu$ for some $\mathbf{T} \in \mathbb{S}^n_+$ with
  eigenbasis $\{\mathbf{v}_i\}$. The reverse implication holds on all of $\mathcal{P}_2(\mathbb{R}^n)$
  (matching Proposition 4.3 at line `605`), but the
  forward implication can fail when $\mu \in \mathcal{P}_2(\mathbb{R}^n) \setminus \mathcal{P}_{++}(\mathbb{R}^n)$
  has vanishing directional second moment along some basis vector $\mathbf{v}_i$.
- **Counterexample**: On $\mathbb{R}^2$ with the standard basis, take $\mu = \delta_0$ and
  $\nu = \frac{1}{2}\delta_{e_0} + \frac{1}{2}\delta_{-e_0}$. Then
  $W_2^2(\mu, \nu) = 1 = (0 - 1)^2 + (0 - 0)^2$, so equality holds, while every linear
  push-forward of $\delta_0$ is $\delta_0 \neq \nu$. Verified in
  `MeasureTheory.exists_not_isProbFrame_wasserstein_proj_eq_not_exists_linear_map_finTwo`
  (`Papers/arxiv_2501_02602/FiberEstimates.lean`).
- **Formalization**: Sufficiency holds for all $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^n)$
  (`MeasureTheory.sum_sq_sub_wasserstein_orthoProjCompl_eq_of_posSemidef_diag`), and the
  biconditional holds whenever $\mu$ is a probabilistic frame
  (`MeasureTheory.sum_sq_sub_wasserstein_orthoProjCompl_eq_iff_of_isProbFrame`).

---

### 4. Strict Fiber-Distance Inequality for Non-Canonical Transport Duals

- **Source location**: `Wasserstein2.tex`, Theorem 1.7 (lines `236–238`) and Theorem 5.5
  (line `1155`, `arXiv:2501.02602`, `2025-06-16`).
- **Note**: Both theorems state that for a transport dual $\nu$ of a probabilistic frame
  $\mu$, $W_2(\nu, \mu) \ge W_2(\mathcal{P}_{\mathbf{S}_\nu}, \mathcal{P}_{\mathbf{S}_\mu})$
  with equality if and only if $\nu = \mu_c = (\mathbf{S}_\mu^{-1})_\# \mu$ (i.e., strict
  inequality $W_2(\nu, \mu) > W_2(\mathcal{P}_{\mathbf{S}_\nu}, \mathcal{P}_{\mathbf{S}_\mu})$
  for every non-canonical dual pair). While the coupling cost
  $\int \|x - y\|^2 \, d\gamma(x, y)$ of any non-canonical dual coupling $\gamma$ is indeed
  strictly larger than both $W_2^2(\mu, \mu_c)$ and
  $W_2^2(\mathcal{P}_{\mathbf{S}_\nu}, \mathcal{P}_{\mathbf{S}_\mu})$, the Wasserstein
  distance $W_2(\nu, \mu)$ itself takes the infimum over *all* couplings of $\mu$ and $\nu$
  (not only dual couplings) and therefore equals
  $W_2(\mathcal{P}_{\mathbf{S}_\nu}, \mathcal{P}_{\mathbf{S}_\mu})$ whenever
  $\nu = (\mathbf{A}(\mathbf{S}_\mu, \mathbf{S}_\nu))_\# \mu$, which can occur for
  non-canonical transport duals.
- **Counterexample**: For every dimension $n \ge 1$, let $\mu$ be the symmetric Parseval
  probabilistic frame
  $\mu = \frac{1}{2n}\sum_{i=1}^n (\delta_{\sqrt{n}\,e_i} + \delta_{-\sqrt{n}\,e_i})$
  (`MeasureTheory.symmetricParsevalFrame n`), so $\mathbf{S}_\mu = I_n$ and $\mu_c = \mu$, and
  set $\nu = (2 I_n)_\# \mu$. Then $\mathbf{S}_\nu = 4 I_n \neq I_n = \mathbf{S}_\mu^{-1}$ so
  $\nu \neq \mu_c$, yet the coupling
  $\gamma = \frac{3}{4}(\mathrm{id} \times 2\,\mathrm{id})_\# \mu + \frac{1}{4}(\mathrm{id} \times (-2)\,\mathrm{id})_\# \mu \in \Gamma(\mu, \nu)$
  has cross-second-moment matrix $\frac{3}{4}(2 I_n) + \frac{1}{4}(-2 I_n) = I_n$, proving
  $\nu \in D_\mu$. At the same time $\nu = (\mathbf{A}(\mathbf{S}_\mu, \mathbf{S}_\nu))_\# \mu$,
  so $W_2(\nu, \mu) = W_2(\mathcal{P}_{\mathbf{S}_\nu}, \mathcal{P}_{\mathbf{S}_\mu}) = \sqrt{n}$.
  Verified in `MeasureTheory.exists_noncanonical_transportDual_wasserstein_eq_frameFiberDist`
  (`Papers/arxiv_2501_02602/CanonicalDualOptimality.lean`).
- **Formalization**:
  - For every non-canonical dual coupling $\gamma$ of $(\mu, \nu)$, strict inequality holds for
    the coupling cost against both $W_2^2(\mu, \mu_c)$ and
    $W_2^2(\mathcal{P}_{\mathbf{S}_\nu}, \mathcal{P}_{\mathbf{S}_\mu})$
    (`MeasureTheory.wasserstein_canonicalDual_sq_lt_integral_of_ne_canonicalDual`,
    `MeasureTheory.frameFiberDist_sq_lt_integral_of_ne_canonicalDual`).
  - For every transport dual $\nu \in D_\mu$,
    $W_2(\mathcal{P}_{\mathbf{S}_\nu}, \mathcal{P}_{\mathbf{S}_\mu}) \le W_2(\nu, \mu)$
    (`MeasureTheory.frameFiberDist_le_wasserstein_of_mem_transportDuals`), with equality if and
    only if $\nu = (\mathbf{A}(\mathbf{S}_\mu, \mathbf{S}_\nu))_\# \mu$
    (`MeasureTheory.wasserstein_eq_frameFiberDist_iff_of_mem_transportDuals`), which includes
    the canonical dual $\nu = \mu_c$ (`MeasureTheory.wasserstein_canonicalDual_left_eq_frameFiberDist`).

---

### 5. Non-Closure of $\mathbb{S}^n_{++}$ Under Matrix Multiplication

- **Source location**: `Wasserstein2.tex`, Section 2 (lines `377–380`, `arXiv:2501.02602`,
  `2025-06-16`).
- **Note**: The discussion preceding Proposition 2.7 refers to
  "$(\mathbb{S}^n_{++}, \cdot)$" as a multiplicative group acting by congruence on itself and
  by push-forward on $\mathcal{P}_{++}$. For $n \ge 2$, the product of two non-commuting
  symmetric positive-definite matrices is not symmetric, so $\mathbb{S}^n_{++}$ is not closed
  under matrix multiplication and is not a subgroup of $\mathrm{GL}_n(\mathbb{R})$.
- **Counterexample**: On $\mathbb{R}^2$,
  $\mathbf{A} = \begin{pmatrix} 2 & 0 \\ 0 & 1 \end{pmatrix} \in \mathbb{S}^2_{++}$ and
  $\mathbf{B} = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} \in \mathbb{S}^2_{++}$ satisfy
  $(\mathbf{A}\mathbf{B})_{0,1} = 2 \neq 1 = (\mathbf{A}\mathbf{B})_{1,0}$, so
  $\mathbf{A}\mathbf{B} \notin \mathbb{S}^2_{++}$. Verified in
  `MeasureTheory.exists_posDef_mul_not_isHermitian_finTwo`
  (`Papers/arxiv_2501_02602/ApplicationsGeodesics.lean`).
- **Formalization**: The full linear group $\mathrm{GL}_n(\mathbb{R})$ acts continuously and
  faithfully on $\mathcal{P}_{++}$ by linear push-forward, intertwining the congruence action
  $\mathbf{S} \mapsto \mathbf{A}\mathbf{S}\mathbf{A}^t$
  (`MeasureTheory.instMulActionUnitsProbFrameSpace`,
  `MeasureTheory.wassersteinFrameMap_units_smul`,
  `MeasureTheory.instContinuousSMulUnitsProbFrameSpace`,
  `MeasureTheory.instFaithfulSMulUnitsProbFrameSpace`), while restricted to
  $\mathbb{S}^n_{++}$ the push-forward map $(\mathbf{A}, \mu) \mapsto \mathbf{A}_\# \mu$ is
  jointly continuous, faithful on every fiber element, and $W_2$-distance-minimizing with
  constant-speed interpolation geodesics `MeasureTheory.linearInterpGeodesic`
  (`MeasureTheory.wassersteinLinearMap_eq_iff_of_posDef`,
  `MeasureTheory.continuous_congruenceLift_posDef`,
  `MeasureTheory.dist_wassersteinLinearMap_eq_infDist_frameFiber`,
  `MeasureTheory.dist_linearInterpGeodesic`,
  `MeasureTheory.isDisplacementInterpolation_linearInterpGeodesic`).

## Source & Attribution

- **Title**: *Probabilistic frames and Wasserstein distances*
- **Author(s)**: Dongwei Chen and Martin Schmoll
- **Copyright**: Copyright © 2025 Dongwei Chen and Martin Schmoll (retained under the Creative
  Commons Attribution 4.0 International license).
- **Source**: https://arxiv.org/abs/2501.02602 (`arXiv:2501.02602v2`, source dated
  2025-06-16; no separate arXiv version tag was supplied in the local metadata).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal text:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original paper is licensed under CC BY 4.0 and provided as-is
  without warranties or representations of any kind (see Section 5 of
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2501_02602/`, the
  root import file `Papers/arxiv_2501_02602.lean`, and the accompanying `README.md` and
  `## Formalization Notes` are an AI-generated formalization adapted from the source preprint, translating its
  mathematical definitions, theorems, and proofs into Lean 4 and documenting five compiled-source
  discrepancies with counterexamples and repairs. No endorsement by or affiliation with the
  original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all theorems, propositions, lemmas, corollaries, and examples in the
  compiled body of `Wasserstein2.tex` (Sections 1–5, lines `88–1498`, stopping strictly at
  `\end{document}`). Uncompiled scratch notes after `\end{document}` are excluded.
- **Statement discrepancies**: Five compiled-source discrepancies are documented in
  `## Formalization Notes`, each paired with compiling Lean counterexamples and sharp repaired
  theorems.

## Section-to-Module Mapping

| Paper section & results | Lean module |
|:--- |:--- |
| Root umbrella re-exporting all paper modules | `Papers/arxiv_2501_02602.lean` |
| §1 (Def. 1.1, Props. 1.2–1.3, eq. (1.1)), §2 (Cor. 2.2, Cor. 2.4), §3 (proofs of Props. 1.2–1.3), §4 (eq. (4.5)) | `Papers/arxiv_2501_02602/HyperplaneFrame.lean` |
| §1 (Cor. 1.6), §2 ($p$-frame potential & Prop. 2.3), §3 (Prop. 3.1 openness in $W_p$) | `Papers/arxiv_2501_02602/FramePotentialOpenness.lean` |
| §1 (Prop. 1.5 Bures metric & norm bounds), §4 (Prop. 4.1, Lem. 4.2(1) matrix form, Cor. 4.7 Olkin–Pukelsheim), §5.1 (spectral bounds) | `Papers/arxiv_2501_02602/CongruenceMatrix.lean` |
| §1 (eq. (1.2) equality condition), §4 (Lem. 4.2, Prop. 4.3 projection lower bounds, Cor. 4.5 Gelbrich bound) | `Papers/arxiv_2501_02602/FiberEstimates.lean` |
| §1 (Thm. 1.4, Prop. 1.5 fiber distance), §4 (Cor. 4.4 frame map continuity, eq. (4.8), Prop. 4.8 unique optimal pushforward) | `Papers/arxiv_2501_02602/FiberHomeomorphism.lean` |
| §2 (Cor. 2.1 ray minimization & closest tight frame, Prop. 2.5 convexity & path-connectedness, Prop. 2.6 deformation retraction, Prop. 2.7 congruence lift & geodesics) | `Papers/arxiv_2501_02602/ApplicationsGeodesics.lean` |
| §1 (Thm. 1.7 part 1), §5.1 (Def. 5.2, Thm. 5.3, Cor. 5.4, equivariance), §5.9 (Prop. 5.10 convexity), §5.16 (Giry mixtures) | `Papers/arxiv_2501_02602/MDualCouplings.lean` |
| §5.7 (Prop. 5.8 push-forward transport duals), §5.11 (Prop. 5.12, Cors. 5.13–5.15, Example 2 weak-`*` non-closedness) | `Papers/arxiv_2501_02602/TransportDuals.lean` |
| §1 (Thm. 1.7 part 2), §5.1 (Thm. 5.5 canonical-dual optimality & spectrum, Cor. 5.6, sharpness & `Fin 2` benchmark) | `Papers/arxiv_2501_02602/CanonicalDualOptimality.lean` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2501_02602'
```
