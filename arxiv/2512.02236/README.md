# Snell Meets Fagnano: Path Optimization Through an Imperfect Mirror (`arXiv:2512.02236`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Maxim Arnold and Jaewoo Park, *Snell meets Fagnano. Path optimization through an imperfect mirror.* (`arXiv:2512.02236`, compiled source `OBSOLETE.tex`).

## Formalization Notes

The items below record discrepancies encountered when formalizing the compiled text of Maxim Arnold and Jaewoo Park, *Snell meets Fagnano. Path optimization through an imperfect mirror.* (`arXiv:2512.02236`, `OBSOLETE.tex`). Every note is accompanied by a compiling Euclidean counterexample and an amended theorem inside `namespace Papers.arxiv_2512_02236`.

### 1. Ratio inversion in Snell's law (Lemma 1, Eq. (1))

- **Source statement**: For the weighted river cost $d(X) := \lambda_1 \mathsf{d}(A, X) + \lambda_2 \mathsf{d}(B, X)$, Eq. (1) writes $\frac{\sin \alpha}{\sin \beta} = \frac{\lambda_1}{\lambda_2} =: \varkappa$, and the proof of Lemma 1 states that horizontal cancellation of $\lambda_1 v_A + \lambda_2 v_B$ holds when $\lambda_2 \sin(\alpha) = \lambda_1 \sin(\beta)$.
- **Note**: With $\alpha$ the angle of $XA$ (weighted by $\lambda_1$) and $\beta$ the angle of $XB$ (weighted by $\lambda_2$) to the riverbank normal, setting the tangential derivative $\lambda_1 \sin \alpha - \lambda_2 \sin \beta$ to zero yields $\lambda_1 \sin \alpha = \lambda_2 \sin \beta$, i.e., $\frac{\sin \alpha}{\sin \beta} = \frac{\lambda_2}{\lambda_1}$ whenever $\sin \beta \ne 0$ (and $\sin \alpha = \sin \beta = 0$ when $A$ and $B$ lie on the same normal to the bank). Note that the subsequent Snell--Fagnano refraction ratios in Eq. (2) and Lemma 3 use the corrected weight orientation.
- **Counterexample and formalization**: `RiverSnell.snell_erratum_counterexample` and `RiverSnell.snell_normal_collinear_counterexample`; repaired characterizations `RiverSnell.isMinOn_weightedRiverCost_iff_snell` and `RiverSnell.snell_sin_div_eq_of_isMinOn`.

### 2. Opposite-side separation in side-normal concurrency (Lemma 2)

- **Source statement**: For an inscribed triangle $A'B'C'$ in $ABC$ and side normals $h_a, h_b, h_c$ forming unsigned angles $\alpha_1, \alpha_2$ (resp. $\beta_1, \beta_2$ and $\gamma_1, \gamma_2$) with the sides of $A'B'C'$, Lemma 2 states that $h_a, h_b, h_c$ are concurrent if and only if $\eta_a \eta_b \eta_c = 1$, where $\eta_a = \frac{\sin \alpha_1}{\sin \alpha_2}$, $\eta_b = \frac{\sin \beta_1}{\sin \beta_2}$, and $\eta_c = \frac{\sin \gamma_1}{\sin \gamma_2}$.
- **Note**: The proof applies Ceva's theorem to the intersections $\hat{A}, \hat{B}, \hat{C}$ of $h_a, h_b, h_c$ with the opposite sidelines of $A'B'C'$. In unsigned form, Ceva's product equals $1$ both when the three lines concur and when an even number of feet divide the sides externally (e.g., when two normals pass on the same side of the opposite vertex), so unsigned $\eta_a \eta_b \eta_c = 1$ alone does not imply concurrency. Requiring each normal $h_i$ to separate the other two vertices of $A'B'C'$ (which holds automatically whenever the point of concurrency lies in the interior of $A'B'C'$) restores the equivalence.
- **Counterexample and formalization**: `PedalSnell.lmPoint_unsigned_ratio_counterexample`; repaired equivalence `PedalSnell.existsUnique_mem_sideNormalLine_iff_eta_prod_eq_one` and interior separation `PedalSnell.opposite_side_signs_of_mem_interior`.

### 3. Circumcircle exclusion for planar isogonal conjugation (Section 2)

- **Source statement**: In Section 2, the text states that the isogonal conjugacy map is a bijection on the complement of the sidelines, $\mathbb{R}^2 \setminus \{AB \cup BC \cup CA\}$.
- **Note**: On the Euclidean plane $\mathbb{R}^2$ (as opposed to its projective completion $\mathbb{RP}^2$), for any point $P$ on the circumcircle $\bigcirc ABC$ off the sidelines, the reflected rays at $A, B, C$ are pairwise parallel and have no affine intersection in $\mathbb{R}^2$. Removing the circumcircle gives a bijection on $\mathbb{R}^2 \setminus (AB \cup BC \cup CA \cup \bigcirc ABC)$ (and restricts to a bijection on the open triangle interior).
- **Counterexample and formalization**: `IsogonalConjugation.exists_notOnSidelines_mem_circumsphere_no_inter`; repaired bijections `IsogonalConjugation.bijOn_isogonalConjugate` and `IsogonalConjugation.bijOn_isogonalConjugate_interior`.

### 4. Factor-of-two omission in the barycentric Apollonian equation (Proposition 1, Eq. (7))

- **Source statement**: Using the half-Conway notation $S_b = \frac{c^2 + a^2 - b^2}{2}$ and $S_c = \frac{a^2 + b^2 - c^2}{2}$ defined in Appendix A, Eq. (7) writes $(\rho_a^2 c^2 + \rho_c^2 a^2 + \rho_a \rho_c S_b) Z^2 = (\rho_a^2 b^2 + \rho_b^2 a^2 + \rho_a \rho_b S_c) Y^2$.
- **Note**: With $S_b = (c^2 + a^2 - b^2)/2$, the squared distance from $B$ to $P = \rho_a A + \rho_b B + \rho_c C$ ($\rho_a + \rho_b + \rho_c = 1$) expands as $\mathsf{d}(B, P)^2 = \rho_a^2 c^2 + \rho_c^2 a^2 + 2 \rho_a \rho_c S_b$, so the cross terms carry a factor of $2$.
- **Counterexample and formalization**: `TripolarBarycentric.propApollonian_missing_two_counterexample`; repaired equivalences `TripolarBarycentric.dist_baryPoint_div_eq_iff` and `TripolarBarycentric.dist_baryPoint_eq_div_mul_iff`.

### 5. Sign, scaling, and discriminant bounds in tripolar-to-barycentric conversion (Theorem 2, Eq. (6))

- **Source statement**: Theorem 2 defines $F = (X^2 S_{\tilde{a}} + Y^2 S_{\tilde{b}} + Z^2 S_{\tilde{c}}) - (a^2 Y^2 Z^2 + X^2 b^2 Z^2 + X^2 Y^2 c^2)$, expresses $\rho_a, \rho_b, \rho_c$ in Eq. (6) with denominator $16[\triangle]$ and numerator $(S_c Y^2 + S_b Z^2 - 2 a^2 X^2) s^2 + a^2 S_a$, sets $s^2 = \frac{(abc)^2 \pm 16[\triangle][\tilde{\triangle}]}{2F}$, and concludes in the proof of Theorem 2 that $(abc)^2 \ge 16[\triangle][\tilde{\triangle}]$ so both roots $s^2$ are positive.
- **Note**:
  1. With half-Conway symbols $S_a = (b^2 + c^2 - a^2)/2$, the biquadratic leading coefficient is $F_{\mathrm{true}} = (a^2 Y^2 Z^2 + X^2 b^2 Z^2 + X^2 Y^2 c^2) - 2(X^2 S_{\tilde{a}} + Y^2 S_{\tilde{b}} + Z^2 S_{\tilde{c}}) \ge 0$, which reverses the sign of $F$ and doubles the $S_{\tilde{a}}, S_{\tilde{b}}, S_{\tilde{c}}$ terms.
  2. Normalized barycentric coordinates require denominator $16[\triangle]^2$ (with full Conway symbols $S_A = b^2 + c^2 - a^2$, or equivalently $8[\triangle]^2$ with half-Conway symbols $S_a$ and $-a^2 X^2$ instead of $-2a^2 X^2$).
  3. The inequality $(abc)^2 \ge 16[\triangle][\tilde{\triangle}]$ need not hold; when $(abc)^2 < 16[\triangle][\tilde{\triangle}]$ (and $(X, Y, Z)$ is not proportional to $(1, 1, 1)$), the smaller root $s_-^2 = \frac{(abc)^2 - 16[\triangle][\tilde{\triangle}]}{2 F_{\mathrm{true}}}$ is strictly negative while the larger root $s_+^2 = \frac{(abc)^2 + 16[\triangle][\tilde{\triangle}]}{2 F_{\mathrm{true}}} > 0$ remains positive.
- **Counterexample and formalization**: `TripolarBridge.thmTripolar_paper_formula_counterexample` and `TripolarBridge.thmTripolar_abc_ge_counterexample`; amended definitions and theorems `TripolarBarycentric.tripolarF`, `TripolarBarycentric.tripolarCoordA`, `TripolarBarycentric.tripolarCoordB`, `TripolarBarycentric.tripolarCoordC`, `TripolarBarycentric.tripolar_solution_minus`, and `TripolarBarycentric.tripolar_solution_plus`.

## Source & Attribution

- **Title**: *Snell meets Fagnano. Path optimization through an imperfect mirror.*
- **Author(s)**: Maxim Arnold, Jaewoo Park
- **Copyright**: Copyright © 2025 Maxim Arnold, Jaewoo Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.02236 (`arXiv:2512.02236v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable definition, lemma, proposition, theorem, corollary, and mathematical remark in the compiled text of `OBSOLETE.tex` (Sections 1–3 and the compiled Appendix on tripolar-to-barycentric coordinates; excluding uncompiled `\iffalse ... \fi` blocks) is formalized in `namespace Papers.arxiv_2512_02236`.
- All declarations are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
- Where a compiled statement in `arXiv:2512.02236` requires a side condition or sign/scaling correction, the formalization provides both a compiling Euclidean counterexample and the sharp amended theorem (documented in `## Formalization Notes`).

## Module Overview

| Module | Source Correspondence (`OBSOLETE.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers.arxiv_2512_02236.RiverSnell` | Section 1 (Problem 1, Lemma 1, Eq. (1)) | Classical river reflection minimizer, strict convexity and first-order stationarity of `weightedRiverCost`, corrected Snell refraction law (`snell_sin_div_eq_of_isMinOn`), Cartesian oval tangency (`cartesian_oval_inter_line_eq_singleton`), and ratio-inversion counterexamples. |
| `Papers.arxiv_2512_02236.PedalSnell` | Section 1.1 & Section 2 (Problem 2, Eq. (2), Lemma 2) | Pedal projection `lineFoot`, interior pedal vertices for `IsAcuteTriangle`, global variational equivalence `weightedTrianglePerimeter_isMinOn_iff`, Carnot/Ceva identity, and repaired side-normal concurrency `existsUnique_mem_sideNormalLine_iff_eta_prod_eq_one`. |
| `Papers.arxiv_2512_02236.PedalSnellCharacterizations` | Section 2 (Lemma 3 & remarks) | Cyclic-quadrilateral sine identities, `snellFagnano_iff_pedal_minimizes_of_mem_interior`, acute-triangle existence (`exists_snellFagnano_minimizer_of_isAcute_of_mem_interior`), and clockwise/counterclockwise inversion duality. |
| `Papers.arxiv_2512_02236.Coordinates` | Section 2 (Definition 1) | Signed-area normalized barycentric coordinates, signed-distance `trilinearCoords`, conversion $(\rho_a, \rho_b, \rho_c) = \frac{1}{2\lvert\triangle ABC\rvert}(a l_a, b l_b, c l_c)$, and homogeneous `HasTripolarCoords` with $0$, $1$, and $2$ planar solution witnesses. |
| `Papers.arxiv_2512_02236.IsogonalConjugation` | Section 2 (Definition 2 & isogonal conjugation) | Angle-bisector reflection characterization `IsogonalReflectedLines`, unique intersection off sidelines and circumcircle (`existsUnique_isogonalConjugate`), interior/exterior bijections (`bijOn_isogonalConjugate_interior`, `bijOn_isogonalConjugate`), and trilinear inversion. |
| `Papers.arxiv_2512_02236.IsogonalTrilinear` | Section 2 (Lemma 4, Eq. (3)) | Equivalence `hasTripolarCoords_isogonalConjugate_iff` and interior existence equivalence `exists_mem_interior_sin_angle_div_eq_iff_tripolar` relating Snell--Fagnano points to tripolar coordinates $(\lambda_A : \lambda_B : \lambda_C)$ of their isogonal conjugates. |
| `Papers.arxiv_2512_02236.ApollonianAkopyan` | Section 2 (Definition 3, Apollonian circles & Lemma 5) | Diameter-sphere characterization of `apollonianCircle`, circumcircle orthogonality and inversion invariance, concurrence of three Apollonian circles, Akopyan's direct similarity `akopyanSimilarity`, existence of the scaled-side triangle `Ttilde`, and inverse-pair / circumcircle characterization. |
| `Papers.arxiv_2512_02236.MainConstruction` | Section 3 (Lemma 6, Theorem 1, Corollary 1) | Externally erected similar triangles, Ceva concurrency (`existsUnique_mem_cevian_lines_construction`), main Snell--Fagnano construction theorem (`mainConstruction_isSnellFagnanoPoint`, `mainConstruction_pedal_minimizes_of_mem_interior`), and interior angle-sum equivalence (`mainConstruction_mem_interior_iff`). |
| `Papers.arxiv_2512_02236.TripolarBarycentric` | Appendix A (Proposition 1, Theorem 2) | Repaired Apollonian locus equation (`dist_baryPoint_div_eq_iff`), Pedoe's inequality (`pedoe_inequality`), and both tripolar-to-barycentric conversion roots (`tripolar_solution_minus`, `tripolar_solution_plus`) with converse (`tripolar_converse_planar`). |
| `Papers.arxiv_2512_02236.TripolarBridge` | Appendix A (Theorem 2) | Algebraic bridge identifying the $s_-^2$ and $s_+^2$ barycentric coordinates with Snell--Fagnano Ceva weights, plus counterexamples to the unamended Theorem 2 expressions and discriminant inequality. |
