# Formalization of *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms* (`arXiv:2509.06961`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) of:

> O. A. Ariyo and M. E. Egwe (metadata: A. O. Ariyo, M. E. Egwe), *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms*, [`arXiv:2509.06961`](https://arxiv.org/abs/2509.06961), 2025 (compiled source: `QHG_Norms_and_their_equivalence2Archive-1.tex`).

Every mathematical definition, example, comparison bound, proposition, and theorem in the paper is formalized cleanly on canonical shared carriers (`QuaternionicHeisenberg n`, `HomogeneousGroup.IsQuasiNorm`, `SmoothHomogeneousGroup`, `CarnotGroup`, and `subRiemannianDist`), together with verified counterexamples and adjusted formulations for typographical and formula discrepancies in the source manuscript (see [Formalization Notes](#formalization-notes)).

## Formalization Notes

Compiled source: `QHG_Norms_and_their_equivalence2Archive-1.tex` (`arXiv:2509.06961`).

All main mathematical results (Definitions 2.1, 2.2, and 2.3, Examples 1–6, Theorem 2.4, and Theorem 2.5) are sound and are proved in `Papers.arxiv_2509_06961` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). The compiled manuscript contains minor typographical, sign, scaling-convention, and intermediate proof-step discrepancies (each repairable), formally shown not to hold as stated via counterexample and paired with its adjusted formulation below.

### Summary of Statement and Proof Discrepancies

1. **Motion group product formula (`QHG_Norms_and_their_equivalence2Archive-1.tex:90`)**
   - **Literal source text**: Defines the semidirect product multiplication on $\mathbb{H}_q \ltimes K$ by $(k, x, t) \cdot (k', x', t') = [k \cdot k', (x, t)(k \cdot x', t)]$, repeating $t$ instead of $t'$ in the right-hand factor.
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.literalMotionOp_not_group` proves under standard Lean axioms that this literal formula fails associativity and has neither a left nor a right identity for every `n : ℕ`, group `K`, and action `φ`. `Papers.arxiv_2509_06961.motionOpRepair_eq_mul` and `MotionGroup n φ` formalize the sharp semidirect-product law $(k, x, t) \cdot (k', x', t') = (k \cdot k', (x, t) \cdot \varphi(k)(x', t'))$ with bi-invariant product Haar measure `du dt dk` (`isMulLeftInvariant_motionHaarMeasure`, `isMulRightInvariant_motionHaarMeasure`).

2. **Kohn-Laplacian expanded formula and bracket sign convention (`QHG_Norms_and_their_equivalence2Archive-1.tex:94-96, 101-110`)**
   - **Literal source text**: Displays $-\Delta = -\Delta_x + 4|x|^2 \Delta_t + \sum_{a=1}^3 C_a T_a$ (lines 94–96) with $+4|x|^2 \Delta_t$ and coefficient $+1$ on $C_a T_a$. In addition, lines 101–104 and 110 write $X_0,\dots,X_3$ and $[X_a, X_b] = 4 T_c$ using the conjugate-first group convention $(u, v) \cdot_{\mathrm{alt}} (r, s) = (u + r, v + s + 2\Im(\bar{u}\cdot r))$, whereas line 88 writes $r \cdot \bar{u}$.
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.literalKohnLaplacianRHS_ne` provides a counterexample to the literal right-hand side of lines 94–96 on smooth quadratic test functions. `Papers.arxiv_2509_06961.neg_kohnLaplacian_eq_fderiv` proves the sharp identity
     $-\Delta_{\mathbb{H}\times\mathbb{R}^3} = -\Delta_x - 4|x|^2\Delta_t - 4\sum_{a=1}^3 C_a T_a$,
     while `mulAlt`, `mulAltEquiv`, and `mulAltEquiv_map_mul` prove that the involution $(q, t) \mapsto (\bar{q}, -t)$ intertwines line 88's `QuaternionicHeisenberg n` multiplication with the conjugate-first group law `mulAlt`, matching all six commutation relations of line 110 (`bracket_paperX_zero_one` through `bracket_paperX_two_one`), and `bracket_horizField_sign_reversal` documents the three flipped bracket signs under line 88's multiplication.

3. **Parabolic dilation parameterization (`QHG_Norms_and_their_equivalence2Archive-1.tex:112` vs. `136`)**
   - **Literal source text**: Line 112 writes $\delta_\rho(u, t) = (\sqrt{\rho}\, u, \rho t)$ (and prints $0 < r < \infty$), whereas Section 2 (lines 136, 142, 174–186, 201) scales homogeneously as $\delta_r(q, t) = (r q, r^2 t)$ so that $|\delta_r \nu| = r |\nu|$.
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_degree_one_koranyiNorm_dilationIntro` proves `koranyiNorm` is not degree-$1$ homogeneous under line 112's formula (at $\rho = 4$, `koranyiNorm` scales by $2 \ne 4$), and `dilationIntro_sq_eq_dilation` proves the exact reparameterization $\delta^{\mathrm{intro}}_{r^2}(p) = \delta_r(p)$ for all $r \ge 0$.

4. **Degree of homogeneity vs. homogeneous dimension `Q = 4n + 6` (`QHG_Norms_and_their_equivalence2Archive-1.tex:138`)**
   - **Literal source text**: States that any norm on $\mathbb{H}_q$ is homogeneous of degree $Q = 4n + 6$ with respect to the dilation.
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_deg_homDim_koranyiNorm` and `not_isQuasiNormOfOrder_homDim_koranyiNorm` prove for all `n : ℕ` that `koranyiNorm` is not homogeneous of degree $4n + 6$. `koranyiNorm_homDim_clarification` clarifies that homogeneous quasi-norms have dilation degree $1$ (`IsQuasiNormOfOrder n 1`) while $Q = 4n + 6$ is the homogeneous dimension governing Lebesgue Haar volume scaling (`volume_image_dilation`).

5. **Product typo in Example 1 (`QHG_Norms_and_their_equivalence2Archive-1.tex:149`)**
   - **Literal source text**: Writes $(q, t) \cdot (q', t') = (q + q', t + t + 2\Im(q \cdot \bar{q'}))$ (repeating $t$ instead of $t'$ and reversing $q \cdot \bar{q'}$ relative to line 88).
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_typoMul_eq_mul`, `not_typoMul_mul_one`, `not_typoMul_assoc`, and `not_mul_eq_swapped_quatDot` refute the literal formula, the $t + t$ right identity/associativity, and (for $n \ge 1$) the swapped quaternionic dot product; `mul_vert_eq` states the sharp law $t + t' + 2\Im(q' \cdot \bar{q})$.

6. **Missing factor `2` in Euclidean triangle square inequality (`QHG_Norms_and_their_equivalence2Archive-1.tex:157`)**
   - **Literal source text**: Estimates $|t + t'|^2 \le |t|^2 + |t'|^2$ in the second display step (line 156 also repeats $t + t$).
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_norm_add_sq_le_add` disproves $\|t + t'\|^2 \le \|t\|^2 + \|t'\|^2$ on $\mathbb{R}^3$, and `norm_add_sq_le_two_mul` proves the sharp bound $\|t + t'\|^2 \le 2(\|t\|^2 + \|t'\|^2)$.

7. **Missing exponent `4` in fourth-power Cygan inequality (`QHG_Norms_and_their_equivalence2Archive-1.tex:162`)**
   - **Literal source text**: Writes $\|(q, t) \cdot (q', t')\|^4 \le K(\|(q, t)\| + \|(q', t')\|)$ without raising the right-hand side to the fourth power.
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_koranyiNorm_pow_four_le_mul_sum` proves for every `n : ℕ` that no `K : ℝ` satisfies `koranyiNorm (p * q) ^ 4 ≤ K * (koranyiNorm p + koranyiNorm q)` for all `p, q`; `koranyiNorm_mul_pow_four_le` and `koranyiNorm_mul_pow_four_le_eight_mul` prove the sharp fourth-power bounds.

8. **Folland–Stein gauge vs. Korányi norm scaling claim (`QHG_Norms_and_their_equivalence2Archive-1.tex:165`)**
   - **Literal source text**: Claims the Folland–Stein gauge $\|(q, t)\| = (|q|^2 + |t|)^{1/2}$ differs from the Korányi norm "only by scaling".
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_exists_const_mul_koranyiNorm_eq_follandSteinGauge` and `not_exists_const_mul_follandSteinGauge_eq_koranyiNorm` prove for all `n ≥ 1` (`[NeZero n]`) that neither gauge is a constant scalar multiple of the other (with `follandSteinGauge_eq_koranyiNorm_zero` showing equality holds in the degenerate case `n = 0`). `equiv_follandSteinGauge_koranyiNorm` proves the exact two-sided equivalence `koranyiNorm p ≤ follandSteinGauge p ≤ √2 * koranyiNorm p`.

9. **Exponent typo `|t|^4` in Korányi vs. max-norm comparison (`QHG_Norms_and_their_equivalence2Archive-1.tex:175`)**
   - **Literal source text**: Writes $\|(q, t)\|_{\mathbb{H}_q} = (|q|^4 + |t|^4)^{1/4}$ in the upper-bound display (line 181 uses the correct $(|q|^4 + |t|^2)^{1/4}$).
   - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_quartic_vert_eq_koranyiNorm` and `not_quartic_vert_le_rpow_two_mul_maxNorm` disprove both equality with `koranyiNorm` and the $2^{1/4}\|p\|_{\max}$ upper bound for $(|q|^4 + |t|^4)^{1/4}$, while `equiv_maxNorm_koranyiNorm` proves the exact comparison $\|p\|_{\max} \le \|p\|_K \le 2^{1/4}\|p\|_{\max}$.

10. **Unit-sphere projection and extremum domain in the proof of Theorem 2.4 (`QHG_Norms_and_their_equivalence2Archive-1.tex:193-194`)**
    - **Literal source text**: Defines $\varphi : S_2 \to [0, \infty)$, takes the minimum on $S_1$ and maximum on $S_2$, sets $\rho := |(u, t)|_{\mathbb{H}_{q_1}}$ and asserts $\delta_\rho(u, t) \in S_1$ and $|(u, t)|_{\mathbb{H}_{q_2}} = |\delta_\rho(u, t)|_{\mathbb{H}_{q_2}} = \rho |(u, t)|_{\mathbb{H}_{q_2}}$.
    - **Disproof & adjusted formulation**: `Papers.arxiv_2509_06961.not_dilation_mem_unitSphere` and `not_dilation_norm_eq_self` refute the $\delta_\rho$ projection and norm-equality claims (`exists_koranyiNorm_dilation_not_mem_unitSphere`), and `not_max_on_S2_upper_bound` refutes maximizing on $S_2$ instead of $S_1$ (`two_mul_koranyiNorm_S2_counterexample`). `Papers.arxiv_2509_06961.equivalence_direct_sphere_proof` formalizes the repaired proof using `dilation_inv_mem_unitSphere` ($\delta_{\rho^{-1}}(u, t) \in S_1$) and minimizing/maximizing $|\cdot|_{\mathbb{H}_{q_2}}$ over the same compact sphere $S_1$ (`min_on_S1_lower_bound`, `max_on_S1_upper_bound`).

11. **Minor notation notes**
    - Line 88 writes $\mathbb{H} \oplus \mathbb{R}^3 \approx \mathbb{R}^4 \times \mathbb{R}^3$ while indexing $r \cdot \bar{u} = \sum_{j=1}^n r_j \overline{u_j}$; all definitions and theorems are formalized in full generality over `n : ℕ` on `QuaternionicHeisenberg n` (`(ℝ⁴)^n × ℝ³`).
    - Line 125 (`K ≥ 1`) and line 131 (`K > 1`) are proved equivalent for nonnegative functions in `isQuasiNormOfOrder_iff_strict_const`.

## Source & Attribution

- **Title**: *Equivalence of Quaternionic Heisenberg Homogeneous Quasi-norms*
- **Author(s)**: A. O. Ariyo (`.tex` author line: O. A. Ariyo), M. E. Egwe
- **Copyright**: Copyright © 2025 A. O. Ariyo, M. E. Egwe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06961v1 (`arXiv:2509.06961v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: All formalizable definitions, vector-field calculations, examples (1–6), norm comparisons, Theorem 2.4 (equivalence of continuous dilation-invariant homogeneous quasi-norms), and Theorem 2.5 (Euclidean norm properties and parabolic non-homogeneity of the box norm) are formalized inside `namespace Papers.arxiv_2509_06961`, alongside disproofs and adjusted formulations of source typographical/algebraic slips documented in `## Formalization Notes`.

## Module Architecture

- **Shared `PaperLib` foundations** (`PaperLib.Geometry.SubRiemannian.QuaternionicHeisenberg`):
  - `PaperLib/Geometry/SubRiemannian/QuaternionicHeisenberg/Basic.lean`: `QuaternionicHeisenberg n` (`ℍⁿ × ℝ³`), group law, center and commutator characterizations, parabolic `dilation`, `koranyiNorm`, left-invariant Carnot–Korányi metric space, and topological properties (`ProperSpace`, `PolishSpace`).
  - `PaperLib/Geometry/SubRiemannian/QuaternionicHeisenberg/Homogeneous.lean`: `ℝ^{4n+3}` coordinates, bi-invariant Lebesgue Haar measure `du dt`, `SmoothHomogeneousGroup` (`dim = 4n + 3`, `homDim = 4n + 6`), step-two `CarnotGroup` (`n ≥ 1`), `HomogeneousGroup.IsQuasiNorm.equiv`, `follandSteinGauge`, `maxNorm`, `alphaNorm α`, and `boxNorm`.
  - `PaperLib/Geometry/SubRiemannian/QuaternionicHeisenberg/CarnotMetric.lean`: sub-Riemannian horizontal distribution, Carnot–Carathéodory distance `subRiemannianDist`, Ball–Box / Korányi equivalence `(1/2) koranyiNorm ≤ subRiemannianDist 1 ≤ 7 koranyiNorm`, `IsQuasiNorm`, and geodesic length-space structure.
- **Paper formalization (`Papers/arxiv-2509.06961/`)**:
  - `Papers/arxiv-2509.06961.lean`: Top-level umbrella module exporting the formalization.
  - `Papers/arxiv-2509.06961/MotionGroup.lean`: Section 1 group law, dimensions, center isomorphism `centerMulEquiv`, bi-invariant Haar measure `du dt`, semidirect motion group `MotionGroup n φ` with bi-invariant Haar measure `du dt dk` instantiated on `unitaryCircleAut : Circle →* MulAut (QuaternionicHeisenberg n)`, and the line-90 motion-group formalization note disproof (`literalMotionOp_not_group`) and adjusted formulation (`motionOpRepair_eq_mul`).
  - `Papers/arxiv-2509.06961/VectorFields.lean`: Section 1 horizontal and vertical left-invariant vector fields (`horizField`, `vertField`, `paperX`) and sub-Laplacian `subLaplacian`, conjugate-first group law `mulAlt` intertwined with `QuaternionicHeisenberg n` via `mulAltEquiv` / `mulAltEquiv_map_mul`, all six commutation relations `[X_a, X_b] = 4 T_c`, Kohn-Laplacian expansion `neg_kohnLaplacian_eq_fderiv` and line-94–96 disproof `literalKohnLaplacianRHS_ne`, and dilation convention bridge `dilationIntro_sq_eq_dilation`.
  - `Papers/arxiv-2509.06961/QuasiNorms.lean`: Section 2 definitions (`IsQuasiNormOfOrder`, `IsDilationInvariantQuasiNorm`, `AreEquivalent`), bridges to `HomogeneousGroup.IsQuasiNorm`, Examples 1–6 (including `C^∞` smoothness of `koranyiNorm` away from `1` via `contMDiffOn_koranyiNorm`), explicit norm comparisons, and Section 2 discrepancy disproofs and repairs.
  - `Papers/arxiv-2509.06961/EquivalenceAndErrata.lean`: Theorem 2.4 (`equivalence_of_continuous_dilationInvariantQuasiNorms` and direct unit-sphere compactness proof `equivalence_direct_sphere_proof`), pairwise equivalences across Examples 1, 2, 3, 5, and 6, Theorem 2.5 (`boxNorm_euclidean_properties`, `boxNorm_dilation_exact`, `boxNorm_dilation_ne_of_vert_ne_zero`, `boxNorm_not_homogeneous`, `boxNorm_not_equivalent_koranyiNorm`), and Section 2 Theorem 2.4 proof repairs.
  - `## Formalization Notes`: Verified source discrepancies, Lean counterexamples, and adjusted formulations.

## Source Correspondence

| Source Reference (`QHG_Norms_and_their_equivalence2Archive-1.tex`) | Lean Formalization |
|:--- |:--- |
| §1 Group law, dimensions, center, commutator, Haar measure (lines 88–90) | `mul_law`, `dim_eq`, `homDim_eq`, `carnotGroup_step`, `center_eq_vert`, `commutator_eq_center`, `centerMulEquiv`, `volume_eq_map_euclideanProd`, `haar_isMulLeftInvariant`, `haar_isMulRightInvariant` |
| §1 Motion group `H_q ⋊ K`, Haar measure `du dt dk` (line 90) | `MotionGroup`, `motionHaarMeasure`, `isMulLeftInvariant_motionHaarMeasure`, `isMulRightInvariant_motionHaarMeasure`, `unitaryCircleAut`, `motionHaar_unitaryCircle_isMulLeftInvariant`, `motionHaar_unitaryCircle_isMulRightInvariant`, `literalMotionOp_not_group`, `motionOpRepair_eq_mul` |
| §1 Sub-Laplacian & Kohn-Laplacian (lines 91–98) | `subLaplacian`, `subLaplacian_comp_mul_left`, `subLaplacian_comp_dilation`, `kohnLaplacian`, `neg_kohnLaplacian_eq_fderiv`, `literalKohnLaplacianRHS_ne` |
| §1 Vector fields `X_0..X_3`, `T_1..T_3` & brackets (lines 99–110) | `horizField`, `vertField`, `mulAlt`, `mulAltEquiv`, `mulAltEquiv_map_mul`, `paperX_zero_eq_fderiv`..`paperX_three_eq_fderiv`, `bracket_paperX_zero_one`, `bracket_paperX_three_two`, `bracket_paperX_zero_two`, `bracket_paperX_one_three`, `bracket_paperX_zero_three`, `bracket_paperX_two_one`, `bracket_horizField_sign_reversal` |
| §1 Parabolic dilation `δ_ρ` (line 112) | `dilationIntro`, `dilationIntro_sq_eq_dilation`, `not_degree_one_koranyiNorm_dilationIntro` |
| §2 Definitions 2.1, 2.2, eq. (2.1)–(2.2) (lines 115–137) | `IsQuasiNormOfOrder`, `isQuasiNormOfOrder_iff_strict_const`, `IsDilationInvariantQuasiNorm`, `isDilationInvariantQuasiNorm_of_isQuasiNorm`, `isQuasiNorm_of_continuous_isDilationInvariant` |
| §2 Degree `4n + 6` remark (line 138) | `not_deg_homDim_koranyiNorm`, `not_isQuasiNormOfOrder_homDim_koranyiNorm`, `koranyiNorm_homDim_clarification` |
| §2 Example 1 Korányi norm (lines 141–164) | `isDilationInvariant_koranyiNorm`, `contMDiffOn_koranyiNorm`, `contDiffOn_koranyiNorm_comp_toModel_symm`, `koranyiNorm_mul_le`, `koranyiNorm_mul_le_two`, `not_typoMul_*`, `not_norm_add_sq_le_add`, `not_koranyiNorm_pow_four_le_mul_sum` |
| §2 Example 2 Folland–Stein gauge (line 165) | `isDilationInvariant_follandSteinGauge`, `follandSteinGauge_quasiTriangle`, `equiv_follandSteinGauge_koranyiNorm`, `not_exists_const_mul_koranyiNorm_eq_follandSteinGauge` |
| §2 Examples 3–6 (`‖·‖_α`, box norm, max norm, Carnot–Carathéodory) (lines 166–170) | `isDilationInvariant_alphaNorm`, `equiv_alphaNorm_koranyiNorm`, `not_isDilationInvariant_boxNorm`, `isDilationInvariant_maxNorm`, `isDilationInvariant_subRiemannianDist`, `equiv_subRiemannianDist_koranyiNorm` |
| §2 Definition 2.3 & max/Korányi comparison (lines 171–186) | `AreEquivalent`, `equiv_maxNorm_koranyiNorm`, `areEquivalent_maxNorm_koranyiNorm`, `not_quartic_vert_eq_koranyiNorm`, `not_quartic_vert_le_rpow_two_mul_maxNorm` |
| §2 Theorem 2.4 (equivalence of continuous quasi-norms) (lines 187–195) | `equivalence_of_continuous_dilationInvariantQuasiNorms`, `equivalence_direct_sphere_proof`, `pairwise_equivalence_via_theorem1`, `subRiemannianDist_equivalence_via_theorem1`, `not_dilation_mem_unitSphere`, `not_max_on_S2_upper_bound`, `dilation_inv_mem_unitSphere` |
| §2 Theorem 2.5 (Euclidean properties & non-homogeneity of box norm) (lines 196–207) | `boxNorm_euclidean_properties`, `boxNorm_dilation_exact`, `boxNorm_dilation_ne_of_vert_ne_zero`, `boxNorm_dilation_eq_iff`, `boxNorm_not_homogeneous`, `boxNorm_not_dilationInvariantQuasiNorm`, `boxNorm_not_equivalent_koranyiNorm` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2509_06961'
```
