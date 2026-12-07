# Formalization of Cornillault–Belliard (`arXiv:2509.11797v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matthieu Cornillault and Samuel Belliard, *"Modified rational six vertex
model on a rectangular lattice: new formula, homogeneous and thermodynamic limits"*
(`article_hiver_2024.tex`, `arXiv:2509.11797v3`, published as *SciPost Phys.* 20, 076 (2026)),
strictly inside namespace `Papers.arxiv_2509_11797` and verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note documents mathematical discrepancies observed during the Lean 4 formalization of Matthieu
Cornillault and Samuel Belliard, *"Modified rational six vertex model on a rectangular lattice:
new formula, homogeneous and thermodynamic limits"* (`article_hiver_2024.tex`, `arXiv:2509.11797v3`,
published as *SciPost Phys.* 20, 076 (2026)). All refutations and repairs below are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace
`Papers.arxiv_2509_11797`.

### 1. Semi-Infinite Remainder Bound (Section 2.3.1, Eqs `(631)`–`(637)`)

- **Location**: `article_hiver_2024.tex:631-637` (`arXiv:2509.11797v3`).
- **Note**: For fixed $r = \min(n, m)$ and $d = |n - m| \to \infty$ with $c, x > 0$,
  Eq `(637)` writes the remainder of the column-normalized determinant
  $\det_{1 \le i,j \le r}\!\left(\binom{d + i + j - 2}{i - 1}\bigl(1 - \beta (x/(x+c))^{d+i+j-1}\bigr)\right)$
  as $1 + \mathcal{O}((x / (x + c))^d)$. Because the shifted binomial coefficients
  $\binom{d + i + j - 2}{i - 1}$ grow as $\Theta(d^{i-1})$, factoring $(1 + \mathcal{O}(q^d))$ out
  of row $i$ leaves a polynomial multiplier $d^{r(r-1)/2}$ in the remainder. For every $r \ge 2$,
  $c > 0$, $x > 0$, and $\beta \neq 0$, the literal $\mathcal{O}((x / (x + c))^d)$ bound fails.
- **Refutation and repair (`SemiInfiniteLimit.lean`)**:
  - `Papers.arxiv_2509_11797.det_homogColMatrix_two` exhibits the exact $2 \times 2$ determinant
    with its $-\beta (1 - q)^2 d q^{d+1}$ subleading term.
  - `Papers.arxiv_2509_11797.homogColMatrix_two_not_isBigO_pow` proves for all $c > 0$, $x > 0$,
    and $\beta \neq 0$ that the remainder is not $\mathcal{O}((x / (x + c))^d)$.
  - `Papers.arxiv_2509_11797.semiInfinite_remainder_counterexample` exhibits a concrete rank-one
    model ($c = 1$, $u = 1$, $v = 0$, $\operatorname{tr}(B\hat{C}) = 2$, $\beta = 1/2$,
    $Z_{2, 2+d}^0 = 4$) satisfying all standing hypotheses where the literal Eq `(637)` remainder
    is false while the amended bound $\mathcal{O}(d (1/2)^d)$ holds.
  - `Papers.arxiv_2509_11797.det_homogColMatrix_sub_one_isBigO`,
    `det_homogColMatrix_sub_one_isBigO_col`, `partitionFn_homog_semiInfinite_error_row`, and
    `partitionFn_homog_semiInfinite_error_col` prove the repaired
    $\mathcal{O}(d^{r(r-1)/2} \lVert x / (x + c) \rVert^d)$ remainder, and Eq `(641)`
    ($Z_{nm} \sim Z_{nm}^0 (1 + x/c)^{nm}$) holds unconditionally
    (`partitionFn_homog_isEquivalent_semiInfinite_row`, `_col`).

### 2. Boundary Value $\tilde F(0)$ (Section 2.3.2, line 746)

- **Location**: `article_hiver_2024.tex:746` (`arXiv:2509.11797v3`).
- **Note**: Line 746 states $\tilde F(0) = -1$ whereas Eq `(732)` (consistent with Eq `(685)`
  and Eq `(694)`) evaluates to $\tilde F(0) = \ln(1) = 0$.
- **Refutation and repair (`ThermodynamicLimit.lean`)**:
  - `Papers.arxiv_2509_11797.tildeFreeEnergy_zero_ne_neg_one` proves
    `tildeFreeEnergy tBeta 0 = 0` and `tildeFreeEnergy tBeta 0 ≠ -1` for every `tBeta : ℝ`.
  - `Papers.arxiv_2509_11797.tendsto_tildeFreeEnergy_zero` and `continuousAt_tildeFreeEnergy_zero`
    confirm $\lim_{\tilde x \to 0} \tilde F(\tilde x) = 0$.

### 3. Large-$\tilde x$ Asymptotic Branch for $\tilde\beta > 0$ (Section 2.3.2, line 747)

- **Location**: `article_hiver_2024.tex:747` (`arXiv:2509.11797v3`).
- **Note**: Line 747 states that for $\tilde\beta > 0$, $\tilde F(\tilde x)$ has a
  "parabolic branch of equation $y = \tilde\beta \tilde x$" as $\tilde x \to +\infty$. Since
  $\frac{\sinh(\sqrt{\tilde\beta}\,\tilde x)}{\sqrt{\tilde\beta}\,\tilde x (1 + \tilde x)}$ grows
  like $\frac{\exp(\sqrt{\tilde\beta}\,\tilde x)}{2 \sqrt{\tilde\beta}\,\tilde x^2}$, the
  leading asymptotic is linear with slope $\sqrt{\tilde\beta}$ rather than $\tilde\beta$ (the two
  match only at $\tilde\beta = 1$).
- **Refutation and repair (`ThermodynamicLimit.lean`)**:
  - `Papers.arxiv_2509_11797.tildeFreeEnergy_parabolic_slope_counterexample` proves at
    $\tilde\beta = 4$ that $\tilde F(\tilde x)/\tilde x \to 2$ and
    `¬ Tendsto (fun x ↦ tildeFreeEnergy 4 x / x) atTop (𝓝 4)`.
  - `Papers.arxiv_2509_11797.tendsto_tildeFreeEnergy_div_atTop_of_pos` and
    `tildeFreeEnergy_isEquivalent_atTop_of_pos` establish $\tilde F(\tilde x) \sim \sqrt{\tilde\beta}\,\tilde x$
    for all $\tilde\beta > 0$.

### 4. Second Temperature Derivative $\partial^2 F/\partial T^2$ and Energy Fluctuation (Section 2.3.2, lines 758–810)

- **Location**: `article_hiver_2024.tex:758, 760, 767, 809` (`arXiv:2509.11797v3`).
- **Note**: Differentiating
  $\frac{\partial F}{\partial T} = k_B \tilde F(\tilde x) - k_B \tilde x \ln\tilde x \, \tilde F'(\tilde x)$
  with respect to $T$ yields
  $-k_B (\ln\tilde x + 1)\frac{\mathrm{d}\tilde x}{\mathrm{d}T}\tilde F'(\tilde x)$ from the middle
  product term, canceling the first term $k_B \frac{\mathrm{d}\tilde x}{\mathrm{d}T}\tilde F'(\tilde x)$.
  Line 758 instead writes $-k_B (\ln\tilde x - 1)\frac{\mathrm{d}\tilde x}{\mathrm{d}T}\tilde F'(\tilde x)$,
  leaving an extra $-2 k_B \frac{\mathrm{d}\tilde x}{\mathrm{d}T}\tilde F'(\tilde x)$ term that
  propagates into $\partial^2 F / \partial T^2$ (line 760), $(\Delta E_\infty^c)^2$ (line 767), the
  $\tilde\beta = 0$ formula (line 809), and the qualitative negative-tail remarks at lines 777 and
  814–817.
- **Amended identities (`ThermodynamicLimit.lean`)**:
  - `hasDerivAt_deriv_thermoFreeEnergy`:
    $\frac{\partial^2 F}{\partial T^2} = \frac{k_B}{T} \tilde x (\ln\tilde x)^2 \bigl(\tilde F'(\tilde x) + \tilde x \tilde F''(\tilde x)\bigr)$.
  - `thermoEnergyFluct_eq`:
    $(\Delta E_\infty^c)^2 = -(k_B T)^2 \tilde x (\ln\tilde x)^2 \bigl(\tilde F'(\tilde x) + \tilde x \tilde F''(\tilde x)\bigr)$.
  - `tildeBeta_zero_thermoEnergyFluct` and `tildeBeta_zero_thermoEnergyFluct_nonneg`: for
    $\tilde\beta = 0$, $(\Delta E_\infty^c)^2 = (k_B T)^2 \frac{\tilde x (\ln\tilde x)^2}{(1+\tilde x)^2} \ge 0$,
    strictly positive whenever $k_B T \neq 0$ and $\tilde x \neq 1$
    (`tildeBeta_zero_thermoEnergyFluct_pos`).
- **Refutation (`ThermodynamicLimit.lean`)**:
  - `Papers.arxiv_2509_11797.thermoEnergyFluct_tildeBeta_zero_counterexample` instantiates
    $k_B = 1$, $T = 1$, $\varepsilon = -\ln 2$ ($\tilde x(1) = 2$, $\tilde\beta = 0$), where the
    true variance is $\frac{2 (\ln 2)^2}{9} > 0$ while line 809 yields
    $-\frac{2 \ln 2 (6 - \ln 2)}{9} < 0$.

### 5. Diagonal First-Order Slope $F'(0)/(k_B T)$ (Appendix C.2, line 2073)

- **Location**: `article_hiver_2024.tex:2073` (`arXiv:2509.11797v3`).
- **Note**: In the $d = 0$ ($n = m$) calculation, line 2065 gives
  $Z_{nn}'(0)/Z_{nn}^0 = (n^2 - \beta n)/c$, which implies $F'(0)/(k_B T) = -1/c$ (matching
  Eq `(694)`), whereas line 2073 prints $F'(0)/(k_B T) = -1/c^2$.
- **Refutation and repair (`AppendixCDeriv.lean`)**:
  - `Papers.arxiv_2509_11797.tendsto_neg_deriv_homogNormZ_diag_div` proves the $n \to \infty$
    normalized slope converges to $-1/c$ for all $c \neq 0$ and $\beta$.
  - `Papers.arxiv_2509_11797.deriv_homogNormZ_diag_slope_counterexample` shows at $c = 2$,
    $\beta = 1$ that the limit is $-1/2$ and not $-1/2^2$.

### 6. Vandermonde Determinant Index Range (Appendix D.2, line 2120)

- **Location**: `article_hiver_2024.tex:2120` (`arXiv:2509.11797v3`).
- **Note**: Line 2120 prints $\det(V(\bar x)) = \prod_{1 \le i,j \le N} (x_j - x_i)$ rather
  than $\prod_{1 \le i < j \le N} (x_j - x_i)$ (as in Eq `(276)`). Including $i = j$ makes the
  unrestricted product vanish for every $N \ge 1$.
- **Refutation and repair (`Tools.lean`)**:
  - `Papers.arxiv_2509_11797.vandermonde_full_prod_eq_zero` proves the unrestricted double product
    is $0$ for every $N \ge 1$, while `vandermonde_det_eq_prod_Ioi` gives the sharp upper-triangular
    product.
  - `Papers.arxiv_2509_11797.vandermonde_full_prod_ne_det_witness` verifies at distinct
    $x = (0, 1) \in \mathbb{C}^2$ that $\prod_{i,j}(x_j - x_i) = 0 \neq 1 = \det V(x)$.

### 7. Typographical Index Notes (Non-Refutative)

- **Appendix A.2.2 (`article_hiver_2024.tex:1314, 1318, 1329, 1410`)**: Intermediate lines of the
  $n \le m$ and $n \ge m$ determinant transformations print $h(u_i, v_j)$ in place of $h(u_i, v_k)$,
  $h(u_i, v_k)$ in place of $h(u_i, z)$, and $h(v_j, v_{ii})$ in place of $h(v_j, v_i)$; the
  final block matrices and resulting identities (`K1`, `K2`) are unaffected and proved verbatim in
  `ModifiedIzergin.lean`.

## Source & Attribution

- **Title**: *Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and thermodynamic limits*
- **Author(s)**: Matthieu Cornillault, Samuel Belliard
- **Copyright**: Copyright © 2026 Matthieu Cornillault, Samuel Belliard (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.11797 (`arXiv:2509.11797v3`); DOI: https://doi.org/10.21468/SciPostPhys.20.3.076; SciPost Phys. 20, 076 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All compiled mathematical definitions, propositions, determinant identities,
  homogeneous and thermodynamic limits, and Appendices A–D of `article_hiver_2024.tex`
  (`arXiv:2509.11797v3`, written in English) are formalized, including the lattice/vertex
  correspondence and diagram schemas (`schema_R`, `schema_reseau_inhomogene`,
  `schema_six_vertex_qism`, `schema_reseau_bords_generaux`, `correspondance_3_formules_MID`,
  `schema_correspondance_qism`/`dipole`, and `schema_six_vertex_dipole`). Numerical plot figures
  (`graphe_F_*`, `graphe_E_*`, `graphe_S_*`, `graphe_VE_*`) are visual illustrations of the
  closed-form analytical expressions formalized in `ThermodynamicLimit.lean`.
- **Formalization notes & Clarifications**: See [Formalization Notes](#formalization-notes) for six statement discrepancies in
  `arXiv:2509.11797v3` (Section 2.3.1 semi-infinite remainder bound, Section 2.3.2 $\tilde F(0)$,
  $\tilde\beta > 0$ asymptotic slope, $\partial^2 F/\partial T^2$ and $(\Delta E_\infty^c)^2$,
  Appendix C.2 $F'(0)/(k_B T)$ slope, and Appendix D.2 Vandermonde determinant index range), each
  accompanied by a standard-Lean-axioms counterexample and proved repair. In addition:
  - `homogRankOneZ` (`partitionFn_homog_eq_homogRankOneZ`) absorbs $\operatorname{tr}(B\hat C)$
    into the homogeneous determinant so Eq `(557)` extends smoothly across $\operatorname{tr}(B\hat C) = 0$
    (`homogNormZ_trace_zero_counterexample` notes the totalized division behavior of `(1 - β)`).
  - `finiteHeatCapacity_eq` matches the source expression $C_{V,nm} = -T\,\partial F_{nm}^{tot}/\partial T$
    in Eq `(597)` verbatim (under the tacit non-zero/positivity conditions for $k_B, T$ and traces).

## Module Overview & Source Correspondence

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Tools.lean` | Appendix D (`Symm`, Vandermonde, Residues) | `elemSymm`, `compSymm`, `vandermondeInv`, `ratSimpleResidue`, `sum_ratSimpleResidue_eq_zero`, `vandermonde_full_prod_ne_det_witness` |
| `PascalMinors.lean` | Appendix C.1 (Pascal determinants & minors) | `binomMatrixR`, `det_binomMatrixR`, `binomMinorExt`, `binomMinorExt_recurrence`, `binomMinorExt_closed_form` |
| `LatticeModel.lean` | Notation & Section 1.1 (`R`-matrix, `Z_{nm}`) | `ratG`, `ratF`, `ratH`, `phiBeta`, `psiPoly`, `rTensorOp`, `rTensorOp_yang_baxter`, `partitionFn`, `partitionFn_rankOneTwist` |
| `LatticeReductions.lean` | Section 1.3 (Prop `defZt`) | `partitionFn_zero_left`, `partitionFn_swap_duality`, `partitionFn_perm_cols`, `SeqCoboundedTendsto`, `partitionFn_eq_seqCoboundedLim_row_le` |
| `LatticePinching.lean` | Section 1.3 (Korepin pinching) | `partitionFn_rankOneTwist_pinch`, `eq_partitionFn_rankOneTwist_of_korepin` |
| `PartialCauchy.lean` | Appendix A.2.1 (Partial Cauchy matrices) | `partialCauchy`, `partialCauchyInv`, `det_partialCauchy`, `shiftedPartialCauchy`, `det_shiftedPartialCauchy`, `shiftedPartialCauchy_inv` |
| `AppendixCDeriv.lean` | Section 2.3.2 & Appendix C.2 (Toda, `Z'`, `Z''`) | `tauHankel_toda`, `homogNormZ`, `homogColMatrix`, `deriv_homogNormZ_of_one_lt_dist`, `cumulant_homogNormZ_diag`, `deriv_homogNormZ_diag_slope_counterexample` |
| `ModifiedIzergin.lean` | Section 1.2 & Appendix A.2.2 (`K1`/`K2`/`K3`) | `modIzerginK1`, `modIzerginK2`, `modIzerginK3`, `mixedIzerginFactor`, `rankOnePrefactor`, `modIzerginK1_eq_modIzerginK2`, `nonvacuity_rect_le` |
| `PartitionDeterminants.lean` | Sections 1.2–1.3 (Prop 1.1 & Prop `propnewZ`) | `partitionFn_rankOneTwist_eq_K1`, `partitionFn_rankOneTwist_eq_K2`, `partitionFn_rankOneTwist_eq_K3`, `partitionFn_rankOneTwist_eq_newformulaZ`, `partitionFn_dwbc_eq_modIzerginK3` |
| `FodaWheelerInduction.lean` | Appendix A.1 (Foda–Wheeler induction) | `seqCoboundedTendsto_mixedIzerginFactor_row_le`, `partitionFn_rankOneTwist_newformulaZ_via_fodaWheeler` |
| `PartialDWBC.lean` | Appendix B (`pDWBC` correspondence) | `spinToHorizArrow`, `rMatrix2_arrow_flow_conservation`, `pdwbcPartitionFn`, `partitionFn_pdwbc_twist_expansion`, `pdwbcPartitionFn_self_zero_eq_dwbc` |
| `HomogeneousDividedDiff.lean` | Section 2.1 (Divided differences) | `dividedDiffEval_Icc_newton`, `neBot_nhdsWithin_distinct`, `tendsto_dividedDiffEval_phiBeta_add`, `tendsto_dividedDiffEval_psiPoly` |
| `HomogeneousWronskian.lean` | Section 2.1 (Eqs `(490)`–`(537)`) | `homogWronskianDet`, `partitionFn_homog_eq_rankOnePrefactor_mul_homogWronskianDet`, `homogWronskianDet_eq_tauHankel_le`, `homogWronskianDet_eq_tauHankel_ge` |
| `HomogeneousLimit.lean` | Sections 2.1–2.2 (`Zhomofin`, `Z^0`, `F_{nm}^{tot}`) | `homogWronskianDet_eq_homogNormZ`, `homogRankOneZ`, `partitionFn_homog_eq_homogRankOneZ`, `partitionFn_homog_diag`, `finiteFreeEnergy_eq`, `finiteAvgEnergy_eq`, `finiteEntropy_eq` |
| `SemiInfiniteLimit.lean` | Section 2.3.1 (Semi-infinite limit) | `partitionFn_homog_factorize_rankOnePrefactor`, `det_homogColMatrix_sub_one_isBigO`, `partitionFn_homog_isEquivalent_semiInfinite_row`, `homogColMatrix_two_not_isBigO_pow`, `semiInfinite_remainder_counterexample` |
| `ThermodynamicLimit.lean` | Section 2.3.2 (Bulk free energy & Liouville ODE) | `liouvilleSinh`, `tildeBeta`, `tildeFreeEnergy`, `bulkFreeEnergy`, `tendsto_cumulant_homogNormZ_eq_bulkFreeEnergy_second_deriv`, `thermoAvgEnergy_eq`, `thermoEnergyFluct_eq`, `tildeFreeEnergy_zero_ne_neg_one`, `tildeFreeEnergy_parabolic_slope_counterexample`, `thermoEnergyFluct_tildeBeta_zero_counterexample` |
