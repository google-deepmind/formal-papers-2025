# Formalization of `arXiv:2502.02604v1` in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Arindam Chakraborty, *"A novel construction of Jacobi's elliptic functions from
deformed Lie algebra"* (`arXiv:2502.02604v1`, `main.tex`), verified
in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2502_02604/`](Papers/arxiv_2502_02604/): standalone Lean 4 modules exporting all
  declarations in `namespace Papers.arxiv_2502_02604`.
- [`Papers/arxiv_2502_02604/Biorthogonal.lean`](Papers/arxiv_2502_02604/Biorthogonal.lean): bi-orthogonal frames in
  $\mathbb{C}^2$, Theorem 1 (`biorthogonalPair_of_isHermitian`), the explicit Hermitian matrix
  $T(\vartheta, \varphi)$, and the trigonometric frame
  $\{\lvert \phi_j \rangle, \lvert \chi_j \rangle\}$.
- [`Papers/arxiv_2502_02604/DeformedSo21.lean`](Papers/arxiv_2502_02604/DeformedSo21.lean): rank-one outer products
  $\lvert \phi_j \rangle \langle \chi_k \rvert$, deformed $\mathfrak{so}(2, 1)$ matrix generators
  $T^{(\gamma)}_1, T^{(\gamma)}_2, T^{(\gamma)}_3$, componentwise and Levi-Civita commutation
  relations (Eq. (6)), quadratic Casimir $\mathcal{C}_T$, the matrix Lie subalgebra
  `deformedLieSubalgebra`, and the Lie-algebraic proof of loss of semi-simplicity at $\gamma^2 = 1$
  (nonzero abelian ideal, solvability, degenerate Killing form, and
  `deformedLieSubalgebra_isSemisimple_iff`).
- [`Papers/arxiv_2502_02604/JacobiRealization.lean`](Papers/arxiv_2502_02604/JacobiRealization.lean): first-order vector
  field operators $V_f = f(u)\frac{d}{du}$, commutator formula and Jacobi identity, Jacobi elliptic
  coefficient triplet $f_1(u; \kappa) = -\mathrm{dn}(u; \kappa)$,
  $f_2(u; \kappa) = \mathrm{sn}(u; \kappa)$, $f_3(u; \kappa) = -\mathrm{cn}(u; \kappa)$, coupled
  ODE system (Eq. (7)), quadratic conservation laws, global squared and sign-restricted square-root
  forms of Eq. (8), algebraic elliptic integral inversions for $\mathrm{sn}$, $\mathrm{cn}$, and
  $\mathrm{dn}$ (Eq. (2)), differential Lie brackets (and the rescaled realization matching Eq. (6)),
  second-order differential Casimir operator, $\kappa = 0$ trigonometric limit, and Remark 1
  parameter bounds and semi-simplicity characterization.
- `## Formalization Notes`: mathematical notes, counterexamples, and sharp
  repairs for minor slips and misprints in `arXiv:2502.02604v1`.

## Paper Correspondence

| Paper Location (`main.tex`) | Lean Declaration (`Papers.arxiv_2502_02604.*`) |
|:--- |:--- |
| Sec. 1, Eq. (1), lines 95–100 (vector field bracket & Jacobi identity) | `vectorFieldOp`, `vectorFieldOp_commutator_apply`, `vectorFieldOp_commutator_antisymm`, `vectorFieldOp_jacobi` |
| Sec. 1 & 3, Eq. (2), lines 106–110, 196–197 (elliptic integral inverses) | `legendreF_jacobiAm_eq`, `jacobiFieldCoeff_sn_integral_eq`, `jacobiFieldCoeff_sn_of_integral`, `jacobiCn_integral_eq`, `jacobiFieldCoeff_cn_of_integral`, `jacobiDn_integral_eq`, `jacobiFieldCoeff_dn_of_integral`, `not_dn_inv_source_integrand` |
| Sec. 2, Definition 1, lines 115–117 | `IsBiorthogonalPair`, `isBiorthogonalPair_iff` |
| Sec. 2, Theorem 1, lines 124–129 | `biorthogonalPair_of_isHermitian`, `not_isBiorthogonalPair_of_all_inner_eq_zero` |
| Sec. 2, Eq. (3), lines 132–152 | `auerbachTransform`, `auerbachTransform_eq_matrix`, `auerbachTransform_isHermitian`, `det_auerbachTransform`, `auerbachPhi`, `auerbachChi`, `inner_auerbachPhi_auerbachChi`, `isBiorthogonalPair_auerbach_scaled` |
| Sec. 2, Eqs. (4)–(5), lines 155–172 | `outerBraKet`, `deformedGeneratorFromBiorthogonal`, `deformedGenerator`, `deformedGeneratorFromBiorthogonal_eq` |
| Sec. 2, Eq. (6), lines 175–177 | `lieBracket_deformedGenerator`, `leviCivita3`, `lieBracket_deformedGenerator_leviCivita` |
| Sec. 2 & 3, Casimir $\mathcal{C}_T$, line 198 | `deformedCasimirMatrix`, `deformedCasimirMatrix_eq_smul_one`, `commute_deformedCasimirMatrix`, `deformedCasimirMatrix_of_sq_eq_one` |
| Sec. 2 & 3, Remark 1 (Lie semi-simplicity), lines 200–202 | `deformedLieSubalgebra`, `deformedGenerator_mem_deformedLieSubalgebra`, `exists_nonzero_abelian_ideal_deformedLieSubalgebra_of_sq_eq_one`, `deformedLieSubalgebra_isSolvable_of_sq_eq_one`, `killingForm_deformedLieSubalgebra_degenerate_of_sq_eq_one`, `deformedLieSubalgebra_not_isSemisimple_of_sq_eq_one`, `deformedLieSubalgebra_isKilling_of_sq_ne_one`, `deformedLieSubalgebra_isSemisimple_of_sq_ne_one`, `deformedLieSubalgebra_isSemisimple_iff`, `deformedLieSubalgebra_not_isSemisimple_of_abs_eq_one` |
| Sec. 3, Eq. (7) & quadratics, lines 183–190 | `jacobiFieldCoeff`, `hasDerivAt_jacobiFieldCoeff`, `jacobiFieldCoeff_ode_system`, `jacobiFieldCoeff_quadratics` |
| Sec. 3, Eq. (8), line 191 | `jacobiFieldCoeff_reduced_ode`, `jacobiFieldCoeff_reduced_ode_sqrt`, `jacobiFieldCoeff_reduced_ode_sqrt_of_abs_le`, `not_jacobiFieldCoeff_reduced_ode_sqrt_global` |
| Sec. 3, vector field brackets & Casimir, lines 183–198 | `jacobiVectorField_lieBracket`, `not_unrescaled_jacobiVectorField_eq4`, `jacobiVectorField_rescaled_lieBracket`, `jacobiCasimirOp_apply` |
| Sec. 3, $\kappa = 0$ limit, line 197 | `jacobiFieldCoeff_zero_modulus`, `jacobiCasimirOp_zero_modulus` |
| Sec. 3, Remark 1 (parameter bounds), lines 200–202 | `remark1_parameter_bounds`, `remark1_deformedLieSubalgebra_isSemisimple_iff` |

## Scope

Every mathematical definition, theorem, equation, and remark in `arXiv:2502.02604v1` is proved
unconditionally in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with minor typos and missing normalization/rescaling factors documented and proved in
`## Formalization Notes`.

## Formalization Notes

The notes below record minor mathematical slips and misprints identified while formalizing
Arindam Chakraborty, *"A novel construction of Jacobi's elliptic functions from deformed Lie
algebra"* (`arXiv:2502.02604v1`, `main.tex`).

1. **Orthonormality hypothesis in Theorem 1 (`main.tex`, lines 124–127)**
   - **Original statement**: Theorem 1 assumes $\langle v_j \mid v_k \rangle = 0$ (which literally
     includes $j = k$, forcing $v_1 = v_2 = 0$) and concludes that
     $\{\lvert \phi_j \rangle = T \lvert v_j \rangle\}$ and
     $\{\lvert \chi_j \rangle = (T^{-1})^\dagger \lvert v_j \rangle\}$ form a bi-orthogonal
     system $\langle \phi_j \mid \chi_k \rangle = \delta_{jk}$.
   - **Counterexample**: Taking $v_1 = v_2 = 0 \in \mathbb{C}^2$ and $T = I_2$ satisfies
     $\langle v_j \mid v_k \rangle = 0$ for all $j, k \in \{1, 2\}$, yet
     $\langle \phi_1 \mid \chi_1 \rangle = 0 \neq 1$. Formalized in
     `Papers.arxiv_2502_02604.not_isBiorthogonalPair_of_all_inner_eq_zero`.
   - **Formalization**: Replace $\langle v_j \mid v_k \rangle = 0$ by the orthonormality condition
     $\langle v_j \mid v_k \rangle = \delta_{jk}$ (which is satisfied by the explicit basis
     vectors in lines 141–144). Formalized in
     `Papers.arxiv_2502_02604.biorthogonalPair_of_isHermitian`.

2. **Phase specialization and dual scaling in the explicit frame (`main.tex`, lines 132–152)**
   - **Original statement**: The text applies $T(\vartheta, \varphi)$ in Eq. (3) and
     $(T^{-1})^\dagger$ to $\lvert v_j \rangle$ to obtain $\lvert \phi_j \rangle$ and
     $\lvert \chi_j \rangle$ obeying $\langle \phi_j \mid \chi_k \rangle = \omega\,\delta_{jk}$
     with $\omega = \cos\vartheta$.
   - **Clarification & repair**: $T(\vartheta, \varphi) \lvert v_j \rangle = \lvert \phi_j \rangle$
     holds at the phase specialization $\varphi = -\pi$ (for general $\varphi$, $\sigma_1$ and
     $\sigma_2$ introduce a phase $e^{\pm i(\varphi + \pi)/2}$ on the off-diagonal entries), and
     since $\det T(\vartheta, \varphi) = \cos\vartheta$, $(T^{-1})^\dagger \lvert v_j \rangle$
     equals $(\cos\vartheta)^{-1} \lvert \chi_j \rangle$ for $\cos\vartheta \neq 0$, giving
     $\langle \phi_j \mid \chi_k \rangle = \cos\vartheta\,\delta_{jk}$. Formalized in
     `Papers.arxiv_2502_02604.auerbachTransform_mulVec_baseVec_at_neg_pi` and
     `Papers.arxiv_2502_02604.inner_auerbachPhi_auerbachChi`.

3. **Placement of the deformation factor $(1 - \kappa^2)$ in the differential realization (`main.tex`, lines 176 and 183–198)**
   - **Original statement**: Section 3 sets $T^{(\gamma)}_m = f_m(u; \kappa)\frac{d}{du}$ with
     $f_1(u; \kappa) = -\mathrm{dn}(u; \kappa)$, $f_2(u; \kappa) = \mathrm{sn}(u; \kappa)$,
     $f_3(u; \kappa) = -\mathrm{cn}(u; \kappa)$ and compares the resulting vector field brackets
     with Eq. (6), where $[T^{(\gamma)}_1, T^{(\gamma)}_2] = (1 - \gamma^2) T^{(\gamma)}_3$ and
     $[T^{(\gamma)}_3, T^{(\gamma)}_1] = T^{(\gamma)}_2$.
   - **Counterexample**: For the unrescaled vector fields $V_m = f_m(u; \kappa)\frac{d}{du}$,
     the Jacobi elliptic derivative identities yield $[V_1, V_2] = V_3$, $[V_2, V_3] = -V_1$, and
     $[V_3, V_1] = (1 - \kappa^2) V_2$ (the factor $1 - \kappa^2$ appears on $[V_3, V_1]$ rather
     than $[V_1, V_2]$). At $\kappa = 1/2$, $u = 0$, and $g(u) = u$,
     $[V_1, V_2]g(0) = -1 \neq -3/4 = (1 - \kappa^2) V_3 g(0)$. Formalized in
     `Papers.arxiv_2502_02604.not_unrescaled_jacobiVectorField_eq4`.
   - **Formalization**: For $\kappa^2 < 1$, rescaling the generators to
     $\tilde{V}_1 = V_1$, $\tilde{V}_2 = \sqrt{1 - \kappa^2}\,V_2$, and
     $\tilde{V}_3 = (\sqrt{1 - \kappa^2})^{-1}\,V_3$ yields
     $[\tilde{V}_1, \tilde{V}_2] = (1 - \kappa^2)\tilde{V}_3$,
     $[\tilde{V}_2, \tilde{V}_3] = -\tilde{V}_1$, and
     $[\tilde{V}_3, \tilde{V}_1] = \tilde{V}_2$, matching Eq. (6) identically. Formalized in
     `Papers.arxiv_2502_02604.jacobiVectorField_rescaled_lieBracket`.

4. **Index misprint in the $\kappa = 0$ trigonometric limit (`main.tex`, line 197)**
   - **Original statement**: Line 197 writes
     "$f_1(u; 0) = -1, f_2(u; 0) = \sin u, f_2(u; 0) = -\cos u$".
   - **Formalization**: The third formula is a typographical repetition of $f_2$ for $f_3(u; 0) = -\cos u$.
     Formalized in `Papers.arxiv_2502_02604.jacobiFieldCoeff_zero_modulus`.

5. **Sign restriction on the square-root form of Eq. (8) (`main.tex`, line 191)**
   - **Original statement**: Eq. (8) writes
     $\frac{df_2}{du} = \sqrt{1 - \kappa^2 f_2^2}\sqrt{1 - f_2^2}$ unconditionally after taking
     square roots $f_3 = \pm\sqrt{1 - f_2^2}$ and $f_1 = \pm\sqrt{1 - \kappa^2 f_2^2}$.
   - **Counterexample**: Since $f_2'(u) = \mathrm{cn}(u; \kappa)\,\mathrm{dn}(u; \kappa)$, at
     $u = 2K(\kappa)$ we have $\mathrm{cn}(2K(\kappa); \kappa) = -1$ and
     $\mathrm{sn}(2K(\kappa); \kappa) = 0$, so $f_2'(2K(\kappa)) = -1 \neq +1 =
     \sqrt{1 - \kappa^2 f_2^2}\sqrt{1 - f_2^2}$. Formalized in
     `Papers.arxiv_2502_02604.not_jacobiFieldCoeff_reduced_ode_sqrt_global`.
   - **Formalization**: Both the globally valid squared ODE
     $(f_2'(u))^2 = (1 - \kappa^2 f_2(u)^2)(1 - f_2(u)^2)$ (`jacobiFieldCoeff_reduced_ode`) and
     the sign-restricted square-root form under $\mathrm{cn}(u; \kappa) \ge 0$ (in particular on
     $|u| \le K(\kappa)$) are formalized in
     `Papers.arxiv_2502_02604.jacobiFieldCoeff_reduced_ode_sqrt` and
     `Papers.arxiv_2502_02604.jacobiFieldCoeff_reduced_ode_sqrt_of_abs_le`.

6. **Integral limits and integrand in the algebraic elliptic integral inversions (`main.tex`, lines 107–109)**
   - **Original statement**: Line 108 prints
     $\mathrm{cn}^{-1}(u, \kappa) = \int_x^1 [(1 - x^2)(1 - \kappa^2 + \kappa^2 x^2)]^{-1/2}\,dx$
     (with lower limit $x$ instead of $u$), and line 109 prints
     $\mathrm{dn}^{-1}(u, \kappa) = \int_u^1 [(1 - x^2)(1 + \kappa^2 x^2)]^{-1/2}\,dx$.
   - **Counterexample**: For $\kappa = 1/2$ and $u = K(1/2)$,
     $\int_{\mathrm{dn}(u; \kappa)}^1 [(1 - x^2)(1 + \kappa^2 x^2)]^{-1/2}\,dx \le \pi/6 < \pi/2 \le K(1/2)$,
     whereas the true inverse integrand is $[(1 - x^2)(x^2 - (1 - \kappa^2))]^{-1/2}$ (since
     $(\mathrm{dn}')^2 = (1 - \mathrm{dn}^2)(\mathrm{dn}^2 - (1 - \kappa^2))$). Formalized in
     `Papers.arxiv_2502_02604.not_dn_inv_source_integrand`.
   - **Formalization**: The exact algebraic integral inversions on the principal branches are
     formalized in `Papers.arxiv_2502_02604.jacobiFieldCoeff_sn_integral_eq`,
     `Papers.arxiv_2502_02604.jacobiFieldCoeff_sn_of_integral`,
     `Papers.arxiv_2502_02604.jacobiCn_integral_eq`,
     `Papers.arxiv_2502_02604.jacobiFieldCoeff_cn_of_integral`,
     `Papers.arxiv_2502_02604.jacobiDn_integral_eq`, and
     `Papers.arxiv_2502_02604.jacobiFieldCoeff_dn_of_integral`.

## Source & Attribution

- **Title**: *A novel construction of Jacobi's elliptic functions from deformed Lie algebra*
- **Author**: Arindam Chakraborty
- **Copyright**: Copyright © 2025 Arindam Chakraborty
- **Source**: `arXiv:2502.02604v1` (<https://arxiv.org/abs/2502.02604>), `math.GM`, submitted
  2025-01-30
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the original work and this
  adapted formalization are provided as-is without warranties of any kind.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation are an
  AI-generated derivative work adapted from the LaTeX preprint `arXiv:2502.02604v1` by translating
  its definitions, statements, and proofs into Lean 4 and adding formal notes and repairs in
  `## Formalization Notes`.
- **No Endorsement**: Neither the original author nor arXiv endorses this formalization or its
  presentation.
