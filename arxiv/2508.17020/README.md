# Landau-Type Theorems for Certain Bounded Poly-Analytic and Reduced Poly-Analytic Functions

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasudevarao Allu, Raju Biswas, Rajib Mandal, and Hiroshi Yanagihara,
*"Landau-type theorems for certain bounded poly-analytic and reduced poly-analytic functions"*,
`arXiv:2508.17020v2` (2025).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of
Vasudevarao Allu, Raju Biswas, Rajib Mandal, and Hiroshi Yanagihara,
*"Landau-type theorems for certain bounded poly-analytic and reduced poly-analytic functions"*,
`arXiv:2508.17020v2` (2025).

### 1. Lemma 2.1(ii) (, Section 2, line 152): Missing Normalization `H(0) = 0`

- **Source location**: `P9_Allu_Biswas_Mandal_Yanagihara.tex`,
  Lemma 2.1 (, lines 148–154).
- **Note**: Lemma 2.1 assumes only that $H$ is analytic in $\mathbb{D}$ with $H'(0) = 1$
  and $|H'(z)| < \Lambda$ ($\Lambda > 1$) for $z \in \mathbb{D}$, and concludes in part (ii) that
  for $w' \in H(\partial \mathbb{D}_r)$ with $|w'| = \min\{|w| : w \in H(\partial \mathbb{D}_r)\}$,
  $$|w'| \ge \Lambda^2 r + (\Lambda^3 - \Lambda)\log\left(1 - \frac{r}{\Lambda}\right).$$
  The proof integrates along the preimage of the radial segment $[0, w']$ starting at $0$, which
  implicitly uses $H(0) = 0$. Without $H(0) = 0$, the conclusion does not hold.
- **Counterexample**: Take $\Lambda = 2$, $r = 1/4$, and $H(z) = z - 1/4$. Then $H$ is entire,
  $H'(0) = 1$, and $|H'(z)| = 1 < 2$ on $\mathbb{D}$, while at $z' = 1/4 \in \partial\mathbb{D}_{1/4}$
  we have $H(1/4) = 0$, so $\min_{w \in H(\partial\mathbb{D}_{1/4})} |w| = 0$, whereas
  $\Lambda^2 r + (\Lambda^3 - \Lambda)\log(1 - r/\Lambda) = 1 + 6 \log(7/8) > 0$.
  Formalized in `Papers/arxiv_2508_17020/Lemmas.lean` as
  `Papers.arxiv_2508_17020.counterexample_lem_schwarz_pick_radial_without_zero`.
- **Formalized statement**: Adding $H(0) = 0$ restores the lower bound for every $r \in (0, 1)$
  and every $z' \in \partial \mathbb{D}_r$ (via radial Schwarz–Pick integration from $0$ to $z'$
  without assuming univalence), formalized as
  `Papers.arxiv_2508_17020.lem_schwarz_pick_radial_lower_bound`.

### 2. Theorems 3.2, 3.3, and 3.5 (, , , Section 3, lines 256, 301, 365): Degeneracy at `(m, M_0) = (1, 1)`

- **Source location**: `P9_Allu_Biswas_Mandal_Yanagihara.tex`,
  Theorem 3.2 (, lines 256–260), Theorem 3.3 (, lines 301–303), and
  Theorem 3.5 (, lines 365–369).
- **Note**: In Theorems 3.2, 3.3, and 3.5, the hypotheses allow $m = 1$ and $M_0 = 1$
  (and more generally $M_0 = 1$ with $M_1 = \cdots = M_{m-1} = 0$ in Theorem 3.2).
  Because $M_0 - 1 / M_0 = 0$ when $M_0 = 1$, the defining radius equations in all three theorems
  reduce identically to $1 = 0$, which has no root in $(0, 1)$.
- **Counterexample**: Take $m = 1$, $M_0 = 1$, and $F(z) = f_0(z) = z$. Every hypothesis of
  Theorems 3.2, 3.3, and 3.5 is satisfied ($F_z(0) = 1$, $f_0(0) = 0$, $|f_0(z)| = |z| \le 1$),
  yet no $r \in (0, 1)$ satisfies the respective radius equations. Formalized as
  `counterexample_theorem_3_2_unit_case` (`Papers/arxiv_2508_17020/PolyAnalyticBounded.lean`),
  `counterexample_theorem_3_3_unit_case` (`Papers/arxiv_2508_17020/PolyAnalyticStarlike.lean`), and
  `counterexample_theorem_3_5_unit_case` (`Papers/arxiv_2508_17020/ReducedPolyAnalyticBounded.lean`).
- **Formalized statement**: Excluding $(m, M_0) = (1, 1)$ in Theorems 3.3 and 3.5 and excluding
  $M_0 = 1 \wedge \forall k \in \{1, \dots, m - 1\},\, M_k = 0$ in Theorem 3.2 ensures
  strict monotonicity from $1$ at $r = 0$ to $-\infty$ as $r \to 1^-$ and existence of a unique
  root in $(0, 1)$, formalized in `theorem_3_2_polyAnalytic_landau`,
  `theorem_3_3_polyAnalytic_fullyStarlike`, and `theorem_3_5_reducedPolyAnalytic_landau`.

### 3. Theorem 3.2 (, Section 3, lines 260 and 294): Non-Positivity of Stated Schlicht Disk Radius `r_3`

- **Source location**: `P9_Allu_Biswas_Mandal_Yanagihara.tex`,
  Theorem 3.2 (, line 260 and proof line 294).
- **Note**: In equation `(3.6)` (, line 275), the proof establishes
  $|f_k(z)| \le M_k |z|$ on $\mathbb{D}$ for $1 \le k \le m - 1$ by Schwarz's lemma. However, on
  the boundary $|z'| = r_2$ in line 294, the proof bounds $|f_k(z')| \le M_k$ instead of
  $|f_k(z')| \le M_k r_2$, obtaining
  $$r_3 = r_2 - \left(M_0 - \frac{1}{M_0}\right)\frac{r_2^2}{1 - r_2} - \sum_{k=1}^{m-1} M_k r_2^k.$$
  When $M_1$ is large, $r_3$ is strictly negative, so $\mathbb{D}_{r_3}$ is not a disk of positive
  radius.
- **Counterexample**: Take $m = 2$, $M_0 = 1$, $M_1 = 2$, $f_0(z) = z$, and $f_1(z) = 2z$, so
  $F(z) = z + 2|z|^2$. All hypotheses of Theorem 3.2 hold and $r_2 \in (0, 1)$ is uniquely
  determined by $1 - 2r_2/(1 - r_2^2) - 2r_2 = 0$, yet $r_3 = r_2 - 2r_2 = -r_2 < 0$. Formalized in
  `Papers/arxiv_2508_17020/PolyAnalyticBounded.lean` as
  `Papers.arxiv_2508_17020.counterexample_theorem_3_2_negative_radius`.
- **Formalized statement**: Retaining the Schwarz lemma factor $r_2$ in $|f_k(z')| \le M_k r_2$
  yields the strictly positive schlicht disk radius
  $$r_3' = r_2 - \left(M_0 - \frac{1}{M_0}\right)\frac{r_2^2}{1 - r_2} - \sum_{k=1}^{m-1} M_k r_2^{k+1} > 0$$
  with $\mathbb{D}_{r_3'} \subseteq F(\mathbb{D}_{r_2})$, formalized alongside $r_3$ in
  `Papers.arxiv_2508_17020.theorem_3_2_polyAnalytic_landau`.

## Source & Attribution

- **Title**: *Landau-type theorems for certain bounded poly-analytic and reduced poly-analytic functions*
- **Author(s)**: Vasudevarao Allu, Raju Biswas, Rajib Mandal, Hiroshi Yanagihara
- **Copyright**: Copyright © 2025 Vasudevarao Allu, Raju Biswas, Rajib Mandal, Hiroshi Yanagihara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17020 (`arXiv:2508.17020v2`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, sharpness constructions, and remarks in
`arXiv:2508.17020v2` are formalized in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Where a theorem in `arXiv:2508.17020v2` omits an edge-case hypothesis required for the
conclusion to hold in full generality (specifically `H(0) = 0` in Lemma 2.1(ii), the
non-degeneracy condition `(m, M_0) ≠ (1, 1)` in Theorem 3.3 and `¬ (M_0 = 1 ∧ ∀ 1 ≤ k < m, M_k = 0)`
in Theorems 3.2 and 3.5, and the boundary Schwarz factor `r_2` in the schlicht disk radius `r_3`
of Theorem 3.2), the sharp amended statement is proved together with a compiling Lean
counterexample on genuine complex-analytic objects demonstrating necessity; see
`## Formalization Notes`.

## Module Map

| Source Reference (`arXiv:2508.17020v2`) | Lean Module | Main Declarations |
|---|---|---|
| Section 1 (poly-analytic & reduced poly-analytic functions, Jacobian, dilation bounds, sense-preserving, fully starlike, Wirtinger calculus, PDE `∂^m F / ∂\bar{z}^m = 0`) | `Papers/arxiv_2508_17020/Defs.lean` | `polyAnalyticFun`, `reducedPolyAnalyticFun`, `isGreatest_norm_dir_deriv`, `isLeast_norm_dir_deriv`, `IsFullyStarlikeOn`, `hasDerivAt_im_log_polar`, `hasDerivAt_arg_polar`, `wirtingerDeriv_polyAnalyticFun`, `conjWirtingerDeriv_polyAnalyticFun`, `wirtingerDeriv_reducedPolyAnalyticFun`, `conjWirtingerDeriv_reducedPolyAnalyticFun`, `iteratedConjWirtingerDeriv_polyAnalyticFun_eq_zero`, `exists_eqOn_polyAnalyticFun_iff_iteratedConjWirtingerDeriv_eq_zero` |
| Section 1.1, Theorems A, B, and C (harmonic & Abdulhadi–Hajj poly-analytic Landau theorems) | `Papers/arxiv_2508_17020/HarmonicLandau.lean` | `theorem_A_harmonic_landau`, `theorem_B_harmonic_landau`, `theorem_C_polyAnalytic_landau` |
| Section 2, Lemma 2.1 & segment / topological preliminaries | `Papers/arxiv_2508_17020/Lemmas.lean` | `sub_eq_intervalIntegral_wirtinger`, `norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge`, `ball_subset_image_ball_of_injOn`, `lem_schwarz_pick_deriv_lower_bound`, `integral_schwarz_pick_radial_eq`, `lem_schwarz_pick_radial_lower_bound`, `counterexample_lem_schwarz_pick_radial_without_zero` |
| Section 2, Lemma 2.2 | `Papers/arxiv_2508_17020/LandauCoeff.lean` | `lem_landau_coeff_bound`, `lem_landau_coeff_bound_sharp` |
| Section 2, Lemma 2.3 & Taylor series summability | `Papers/arxiv_2508_17020/Starlike.lean` | `taylor_hasSum`, `taylor_deriv_hasSum`, `summable_taylor_norm_pow`, `summable_taylor_deriv_norm_pow`, `summable_taylor_deriv_shift2_norm_pow`, `lem_polyAnalytic_fullyStarlike` |
| Section 3, Theorem 3.3 | `Papers/arxiv_2508_17020/PolyAnalyticStarlike.lean` | `theorem_3_3_polyAnalytic_fullyStarlike`, `counterexample_theorem_3_3_unit_case`, `bianalytic_fullyStarlike_of_bounded_components` |
| Section 3, Theorem 3.1, extremal function `G_1`, Remarks 3.1–3.2 | `Papers/arxiv_2508_17020/PolyAnalytic.lean` | `extremalLogComponent`, `extremalLogComponent_properties`, `theorem_3_1_polyAnalytic_landau`, `theorem_3_1_polyAnalytic_landau_sharp`, `theorem_3_1_remark_3_1`, `theorem_3_1_remark_3_2` |
| Section 3, Theorem 3.2 & Remark 3.3 | `Papers/arxiv_2508_17020/PolyAnalyticBounded.lean` | `theorem_3_2_polyAnalytic_landau`, `theorem_3_2_remark_3_3`, `counterexample_theorem_3_2_unit_case`, `counterexample_theorem_3_2_negative_radius`, `bianalytic_landau_of_bounded_components` |
| Section 3, Theorem 3.4 & extremal function `G_4` | `Papers/arxiv_2508_17020/ReducedPolyAnalytic.lean` | `theorem_3_4_reducedPolyAnalytic_landau`, `theorem_3_4_reducedPolyAnalytic_landau_sharp` |
| Section 3, Theorem 3.5 | `Papers/arxiv_2508_17020/ReducedPolyAnalyticBounded.lean` | `theorem_3_5_reducedPolyAnalytic_landau`, `counterexample_theorem_3_5_unit_case`, `reducedBianalytic_landau_of_bounded_components` |
| Top-level export | `Papers/arxiv_2508_17020.lean` | Publicly re-exports all modules above |
