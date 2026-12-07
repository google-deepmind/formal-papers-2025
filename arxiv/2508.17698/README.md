# Indefinite Structure of the Bergman Kernel on the Open Unit Disk (`arXiv:2508.17698v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Indefinite structure of the Bergman kernel on the open unit disk* by Kenta Kojin, Shuhei Kuwahara, and Michio Seto (`arXiv:2508.17698v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source formalized: Kenta Kojin, Shuhei Kuwahara, and Michio Seto, *Indefinite structure of the Bergman kernel on the open unit disk*, `arXiv:2508.17698v1` (compiled file `seto_20250822_arxiv.tex`).

Two edge-case statement discrepancies in the compiled manuscript were identified during formalization and resolved with explicit counterexamples and sharp hypotheses under standard Lean axioms. Neither affects Theorem 4.1 or Theorem 5.3.

---

### 1. Neutral Intermediate Image in Theorem 3.2 (, `seto_20250822_arxiv.tex`, lines 419–478)

### Manuscript statement (`arXiv:2508.17698v1`)
For any nonneutral vector $\mathbf{a} \in \Omega$, Section 3 defines $P_{\mathbf{a}}\mathbf{z} = \frac{\langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}}}{\langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}}}\mathbf{a}$, $Q_{\mathbf{a}} = I - P_{\mathbf{a}}$, $s_{\mathbf{a}} = \sqrt{1 - \langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}}}$, and $\varphi_{\mathbf{a}}(\mathbf{z}) = (1 - \langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}})^{-1}(\mathbf{a} - P_{\mathbf{a}}\mathbf{z} - s_{\mathbf{a}} Q_{\mathbf{a}}\mathbf{z})$ (lines 347–357), together with the exceptional branch $P_{\mathbf{0}}\mathbf{z} = \mathbf{0}$ and $\varphi_{\mathbf{0}}(\mathbf{z}) = -\mathbf{z}$ (lines 358–359). Theorem 3.2 (, lines 419–423) states that for any nonneutral vectors $\mathbf{a} \in \Omega$ and $\mathbf{b} \in \Omega_{\mathbf{a}}$, there exists a $\sharp$-unitary matrix $T$ such that $\varphi_{\mathbf{b}} \circ \varphi_{\mathbf{a}} = T \varphi_{\varphi_{\mathbf{a}}(\mathbf{b})}$.

### Observation
Even when $\mathbf{a} \in \Omega$ and $\mathbf{b} \in \Omega_{\mathbf{a}}$ are both nonneutral, the intermediate image $\mathbf{c} = \varphi_{\mathbf{a}}(\mathbf{b}) \in \Omega$ (treated as nonneutral in line 472 of the proof) can be a nonzero $\mathcal{K}$-neutral vector ($\langle \mathbf{c}, \mathbf{c} \rangle_{\mathcal{K}} = 0$, $\mathbf{c} \neq \mathbf{0}$), outside the set $\{\text{nonneutral vectors in } \Omega\} \cup \{\mathbf{0}\}$ on which $\varphi_{\mathbf{c}}$ is defined in lines 347–359 because the projection denominator $\langle \mathbf{c}, \mathbf{c} \rangle_{\mathcal{K}}$ vanishes. Taking $\mathbf{a} = (1/2, 0)^\top \in \Omega$ ($\langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}} = 1/4 \neq 0$) and $\mathbf{b} = (-1, -\sqrt{3})^\top \in \Omega_{\mathbf{a}}$ ($\langle \mathbf{b}, \mathbf{b} \rangle_{\mathcal{K}} = -2 \neq 0$, $\langle \mathbf{b}, \mathbf{a} \rangle_{\mathcal{K}} = -1/2 \neq 1$), direct evaluation (with all denominators nonzero) gives $\varphi_{\mathbf{a}}(\mathbf{b}) = (1, 1)^\top \neq \mathbf{0}$ with $\langle (1, 1)^\top, (1, 1)^\top \rangle_{\mathcal{K}} = 0$. By Rudin's continuous extension formula (`rudinPhi`, cf. W. Rudin, *Function Theory in the Unit Ball of $\mathbb{C}^n$*, §2.2), the smooth continuation of $\varphi_{\mathbf{c}}$ across all $\mathbf{c} \in \Omega$ is
\[
\widehat{\varphi}_{\mathbf{c}}(\mathbf{z}) = \frac{\mathbf{c} - \frac{\langle \mathbf{z}, \mathbf{c} \rangle_{\mathcal{K}}}{1 + s_{\mathbf{c}}}\mathbf{c} - s_{\mathbf{c}}\mathbf{z}}{1 - \langle \mathbf{z}, \mathbf{c} \rangle_{\mathcal{K}}},
\]
which agrees with literal $\varphi_{\mathbf{c}}$ whenever $\mathbf{c}$ is nonneutral or $\mathbf{0}$, whereas extending $P_{\mathbf{c}}$ by $0$ on nonzero neutral vectors yields a map failing $\sharp$-unitary equivalence at $\mathbf{z} = \mathbf{a}$.

### Formalized resolution (`Papers/arxiv_2508_17698/BirationalMaps.lean`)
- **Explicit witness & counterexample**: `Papers.arxiv_2508_17698.neutralDefectVecA`, `Papers.arxiv_2508_17698.neutralDefectVecB`, `Papers.arxiv_2508_17698.biratMap_neutralDefectVecA_neutralDefectVecB`, `Papers.arxiv_2508_17698.isKNeutral_biratMap_neutralDefectVecA_neutralDefectVecB`, `Papers.arxiv_2508_17698.biratMap_neutralDefectVecA_neutralDefectVecB_ne_zero`, and `Papers.arxiv_2508_17698.not_exists_isKSharpUnitary_biratMap_comp_neutralDefect`.
- **Composition for Rudin's formula**: `Papers.arxiv_2508_17698.exists_isKSharpUnitary_rudinPhi_comp` proves the composition law for all $\mathbf{a} \in \Omega$ and $\mathbf{b} \in \Omega_{\mathbf{a}}$ without any nonneutrality restriction.
- **Amended Theorem 3.2 for literal `biratMap`**: `Papers.arxiv_2508_17698.exists_isKSharpUnitary_biratMap_comp` proves Theorem 3.2 under the additional hypothesis `¬ IsKNeutral (biratMap a b) ∨ biratMap a b = 0`.

---

### 2. Polar Hyperplane Regularity Along $\Phi(\mathbb{D})$ in Example 5.2 (, `seto_20250822_arxiv.tex`, lines 638–654)

### Manuscript statement (`arXiv:2508.17698v1`)
Example 5.2 (, lines 638–654) states that for any contraction $T$ on $\mathcal{K}$ (and $\mathbf{a} \in \Omega$), the rational map $T\varphi_{\mathbf{a}}$ belongs to $\mathcal{R}\mathcal{S}_\Phi(\Omega)$, justifying positive semidefiniteness on $\mathbb{D}^2$ via the rank-one kernel
\[
\frac{1 - \langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}}}{(1 - \langle \Phi(\lambda_i), \mathbf{a} \rangle_{\mathcal{K}})(1 - \langle \mathbf{a}, \Phi(\lambda_j) \rangle_{\mathcal{K}})}
\]
(line 651).

### Observation
While $T\varphi_{\mathbf{a}} \in \mathcal{R}(\Omega)$ holds for every contraction $T$ on $\mathcal{K}$ and every $\mathbf{a} \in \Omega$, the curve $\Phi(\mathbb{D}) = \{(\sqrt{2}\lambda, \lambda^2)^\top : \lambda \in \mathbb{D}\}$ can intersect the polar hyperplane $\{\mathbf{z} \in \mathbb{C}^2 : \langle \mathbf{z}, \mathbf{a} \rangle_{\mathcal{K}} = 1\}$ when $\mathbf{a} \in \Omega$ has large second coordinate. Specifically, for $\mathbf{a} = (0, 4)^\top \in \Omega$ ($\langle \mathbf{a}, \mathbf{a} \rangle_{\mathcal{K}} = -16 < 1$, nonneutral), $T = I$, and $\lambda = i/2 \in \mathbb{D}$, one has $\Phi(i/2) = (\frac{\sqrt{2}}{2} i, -\frac{1}{4})^\top$ and $\langle \Phi(i/2), \mathbf{a} \rangle_{\mathcal{K}} = 1$, so the denominator $1 - \langle \Phi(\lambda), \mathbf{a} \rangle_{\mathcal{K}}$ in line 651 vanishes and $T\varphi_{\mathbf{a}}$ is not regular at $\Phi(i/2)$.

In Theorem 5.3 (, lines 686–704), choosing an arbitrary unit negative vector $\boldsymbol{\nu} \in [\boldsymbol{\omega}]^{[\perp]}$ in $T\mathbf{z} = \langle \boldsymbol{\lambda}, \boldsymbol{\lambda} \rangle_{\mathcal{K}}^{-1}\langle \mathbf{z}, \boldsymbol{\lambda} \rangle_{\mathcal{K}}\boldsymbol{\omega} - \langle \mathbf{z}, \boldsymbol{\mu} \rangle_{\mathcal{K}}\boldsymbol{\nu}$ could similarly allow $T(\varphi_{\Phi(\lambda_2)}(\Phi(z)))$ to meet the polar hyperplane of $\Phi(\omega_2)$ on $\mathbb{D}$; however, choosing a pole-free $\mathcal{K}$-contraction $T$ avoids that hyperplane across all of $\mathbb{D}$, so Theorem 5.3 itself holds as stated without extra hypotheses.

### Formalized resolution (`Papers/arxiv_2508_17698/PickMatrices.lean`)
- **$\mathcal{R}(\Omega)$ membership**: `Papers.arxiv_2508_17698.mulVecRatMap_rudinPhiRatMap_mem_ratSelfMapClass` proves $T\varphi_{\mathbf{a}} \in \mathcal{R}(\Omega)$ for all contractions $T$ on $\mathcal{K}$ and all $\mathbf{a} \in \Omega$.
- **Explicit polar-hyperplane counterexample**: `Papers.arxiv_2508_17698.example52DefectVec` (`![0, 4]`), `Papers.arxiv_2508_17698.example52DefectVec_mem_omegaBall_and_not_isKNeutral`, `Papers.arxiv_2508_17698.half_I_mem_ball_and_kInner_phiMap_example52DefectVec`, `Papers.arxiv_2508_17698.not_isRatMapRegularAt_mulVecRatMap_example52DefectVec`, and `Papers.arxiv_2508_17698.mulVecRatMap_one_example52DefectVec_not_mem_ratSchurPhiClass`.
- **Sharp repaired Example 5.2 & sufficient conditions**: `Papers.arxiv_2508_17698.mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass` proves $T\varphi_{\mathbf{a}} \in \mathcal{R}\mathcal{S}_\Phi(\Omega)$ whenever $\forall \lambda \in \mathbb{D},\, \langle \Phi(\lambda), \mathbf{a} \rangle_{\mathcal{K}} \neq 1$, with specializations `Papers.arxiv_2508_17698.mulVecRatMap_rudinPhiRatMap_phiMap_mem_ratSchurPhiClass` (for $\mathbf{a} = \Phi(w)$, $w \in \mathbb{D}$), `Papers.arxiv_2508_17698.mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass_of_norm_le` (for $\sqrt{2}\|a_0\| + \|a_1\| \le 1$), and `Papers.arxiv_2508_17698.mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass_of_norm_sq_le` (for $\|a_0\|^2 + \|a_1\|^2 \le 1/3$).
- **Theorem 5.3**: `Papers.arxiv_2508_17698.bergmanPickMatrix_posSemidef_tfae` and `Papers.arxiv_2508_17698.intro_indefinite_two_point_pick` construct a pole-free $\mathcal{K}$-contraction $T$ and establish Theorem 5.3 with zero extra hypotheses.

## Source & Attribution

- **Title**: *Indefinite structure of the Bergman kernel on the open unit disk*
- **Author(s)**: Kenta Kojin, Shuhei Kuwahara, Michio Seto
- **Copyright**: Copyright © 2025 Kenta Kojin, Shuhei Kuwahara, Michio Seto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17698 (`arXiv:2508.17698v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All sections (Sections 1–5) of `seto_20250822_arxiv.tex` (`arXiv:2508.17698v1`) are formalized inside `namespace Papers.arxiv_2508_17698` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Complex.DiskBergmanSpace`, `Complex.DiskBergmanSpace.RestrictedBergman`, `Complex.DiskBergmanSpace.IsOpenSubdisc`, `InnerProductSpace.KreinSpace`, `RKHS`, `RKHS.OfKernel`, `RKHS.DiffSpace`, `EuclideanSpace ℂ (Fin 2)`, `FractionRing (MvPolynomial (Fin 2) ℂ)`, `Matrix.PosSemidef`, and `Matrix.hadamard`).

Two minor statement discrepancies in the compiled source — a neutral-vector edge case for the literal projection formula $\varphi_{\mathbf{a}}$ in Theorem 3.2 and a polar-hyperplane regularity condition along $\Phi(\mathbb{D})$ in Example 5.2 — are documented with explicit counterexamples and sharp amended formulations in `## Formalization Notes`. Neither discrepancy affects Theorem 4.1 or Theorem 5.3.

## Module Structure

- `Papers/arxiv_2508_17698/Basic.lean`: Indefinite inner product space $\mathcal{K} = (\mathbb{C}^2, \langle \cdot, \cdot \rangle_{\mathcal{K}})$ (`kInner`), $\sharp$-adjoint and $\sharp$-unitary matrices (`kSharp`, `IsKSharpUnitary`), $\mathcal{K}$-contractions (`IsKContraction`), Bergman kernel factorization $k(z, \lambda) = (1 - \langle \Phi(z), \Phi(\lambda) \rangle_{\mathcal{K}})^{-1}$ (`bergmanKernelDisk_eq_inv_one_sub_kInner`), two-point Pick matrix `bergmanPickMatrix` ($M_\Phi$), hyperbolic unit ball `omegaBall` ($\Omega$), punctured domain `omegaSlit` ($\Omega_{\mathbf{a}}$), literal birational map `biratMap` ($\varphi_{\mathbf{a}}$), and Rudin's unified automorphism formula `rudinPhi`.
- `Papers/arxiv_2508_17698/InvariantDistance.lean`: Section 2 — Bergman invariant distance `bergmanDist` ($\rho$) and metric space `BergmanDisk`, invariance under disk automorphisms (`bergmanDist_map_eq_of_isDiskAutomorphism`), Proposition 2.1 (`bergmanDist_apply_le_of_mem_schurClass`, `bergmanDist_isometry_iff_isDiskAutomorphism`), Proposition 2.2 (`det_bergmanPickMatrix`, `bergmanPickMatrix_posSemidef_iff`), and Theorem 2.3 (`bergmanSchurClass_eq_schurClass_union_invSchurClass`).
- `Papers/arxiv_2508_17698/BirationalMaps.lean`: Section 3 — Proposition 3.1 (`one_sub_kInner_biratMap`, `biratMap_biratMap`, `biratMapEquiv`, `mulVec_biratMap_kSharp`, `bergmanDist_sq_eq_kInner_biratMap_phiMap`), explicit $\sharp$-unitary intertwining matrix `phiIntertwineMatrix`, composition up to $\sharp$-unitary matrices for `rudinPhi` (`exists_isKSharpUnitary_rudinPhi_comp`), and Theorem 3.2 (`not_exists_isKSharpUnitary_biratMap_comp_neutralDefect`, `exists_isKSharpUnitary_biratMap_comp`).
- `Papers/arxiv_2508_17698/RationalMaps.lean`: Section 3, Remark 3.4 — Rational coordinate field `RatCoord` ($\mathrm{Frac}(\mathbb{C}[z_1, z_2])$), rational maps `C2RatMap` ($\mathbb{C}^2 \dashrightarrow \mathbb{C}^2$), regularity predicates `IsCoordRegularAt` and `IsRatMapRegularAt`, evaluation `evalRatMap`, rational lift `rudinPhiRatMap`, and polar hyperplane points in $\Omega$ (`exists_mem_omegaBall_not_isRatMapRegularAt_rudinPhiRatMap`).
- `Papers/arxiv_2508_17698/IndefiniteKernel.lean`: Section 4 — Indefinite kernel `indefiniteKernel` ($K(\mathbf{z}, \boldsymbol{\lambda})$), even/odd positive semidefinite kernels `kPlusKernel` ($K_+$) and `kMinusKernel` ($K_-$) on `unitBallC2` ($\mathbb{B}_2$), generated RKHS spaces `HPlusSpace` ($\mathcal{H}_+$) and `HMinusSpace` ($\mathcal{H}_-$), $z_2$-parity disjointness (`injective_diffGenerator_hPlus_hMinus`), reproducing kernel Krein space `KKreinSpace` ($\mathcal{K}_K(\mathbb{B}_2)$), and Theorem 4.1 (`kreinKernel_kKreinSpace`, `exists_linear_kreinIsometry_restrictedBergman`, `exists_linear_kreinIsometry_diskBergman`).
- `Papers/arxiv_2508_17698/PickMatrices.lean`: Section 5 & Introduction — Classical Szegő–Pick matrices `szegoPickMatrix` and `twoPointPickMatrix`, Lemma 5.1 (`bergmanPickMatrix_posSemidef_iff_exists_schurClass`), Loewner order characterization of $\mathcal{K}$-contractions (`isKContraction_iff_matrix_le`), rational self-map classes `ratSelfMapClass` ($\mathcal{R}(\Omega)$) and `ratSchurPhiClass` ($\mathcal{R}\mathcal{S}_\Phi(\Omega)$), Example 5.2 (`mulVecRatMap_one_example52DefectVec_not_mem_ratSchurPhiClass`, `mulVecRatMap_rudinPhiRatMap_mem_ratSchurPhiClass`), Theorem 5.3 (`bergmanPickMatrix_posSemidef_tfae`) and Introductory Main Theorem (`intro_indefinite_two_point_pick`), $2 \times 2$ Hadamard-square corollary (`hadamard_self_twoPointPickMatrix_posSemidef_iff`), and Example 5.4 (`not_posSemidef_example54PickMatrix`, `posDef_example54PickMatrix_hadamard_self`).
- `Papers/arxiv_2508_17698.lean`: Top-level module re-exporting all six submodules.
