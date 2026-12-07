# Formalization of `arXiv:2509.04366`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Athanasios Beslikas, *Composition operators and Rational Inner Functions II: Boundedness between two different Bergman spaces* (`arXiv:2509.04366`).

## Source & Attribution

- **Title**: *Composition Operators and Rational Inner Functions II: Boundedness between two different Bergman Spaces*
- **Author(s)**: Athanasios Beslikas
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2509.04366 (`arXiv:2509.04366v1`); arXiv math.CV (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2509_04366` and the supporting `PaperLib/Analysis/SeveralComplexVariables` bidisc Bergman and Carleson modules are verified with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom or megatheorem axioms.

Every compiled definition, lemma, remark, main theorem, and Section 3 example from `main.tex` (`arXiv:2509.04366`) is formalized. In Section 1 (`main.tex` lines 30, 33), the preprint writes $\beta \ge -1$ (and $a \ge -1$) using $-1$ as Hardy-space limit notation (while under literal Lebesgue area integration $A^2_a(\mathbb{D}^2) = \{0\}$ for $a \le -1$), and Section 3 (`main.tex` line 110) poses `Problem 1` as an open research question. Two statements in the preprint (Lemma 2.2 at `main.tex:53-59` and Lemma 2.4 at `main.tex:64-70`) are disproved in their unamended literal generality and repaired to sharp valid statements, and Lemma 2.1 (`main.tex:44-47`) is formalized over the genuine weighted Bergman range $a > -1$; see `README.md#formalization-notes`.

## Module Map

### Supporting `PaperLib` Modules

- `PaperLib/Analysis/SeveralComplexVariables/BidiscWeightedBergman.lean`:
  open unit bidisc $\mathbb{D}^2$, distinguished boundary $\mathbb{T}^2$, weighted bidisc area measure $V_\alpha$ ($\alpha > -1$), product decomposition, torus rotation invariance, two-dimensional subharmonic area mean-value inequality, and completeness of $A^p_\alpha(\mathbb{D}^2)$.
- `PaperLib/Analysis/SeveralComplexVariables/BidiscCarlesonBox.lean`:
  one-dimensional Carleson balls $S(\zeta, \delta)$, product Carleson boxes, rotation invariance, and two-sided weighted area bounds $V_\alpha(S(\zeta, \delta)) \asymp \delta_1^{\alpha + 2}\delta_2^{\alpha + 2}$ for $\alpha > -1$ and $\delta_1, \delta_2 \in (0, 2)$.
- `PaperLib/Analysis/SeveralComplexVariables/BidiscCarleson.lean`:
  Hastings's two-dimensional Carleson measure embedding theorem for $A^2_a(\mathbb{D}^2)$ ($a > -1$) via product polar Whitney decompositions and bounded-overlap subharmonic estimates.
- `PaperLib/Analysis/SeveralComplexVariables/BidiscComposition.lean`:
  bounded bidisc composition operators $C_\Phi : A^2_a(\mathbb{D}^2) \to A^2_\beta(\mathbb{D}^2)$ and Carleson pullback characterization `Complex.bidiscCompOp_bounded_iff_carleson`.

### Paper Modules (`Papers/arxiv_2509_04366`)

- `Papers/arxiv_2509_04366/Defs.lean`:
  bivariate polynomial evaluation (`evalPair`), `bidegree`, `zeroSet`, `IsStableOnBidisc`, reflection polynomials `reflectPoly`, `levelPoly`, rational inner functions `rifFun`, `rudinRifFun`, `rifPair`, and Section 1/3 Knese symbols `knesePoly`, `kneseRif`, `twistedKnesePoly`, `twistedKnesePair`.
- `Papers/arxiv_2509_04366/VolumeEstimate.lean`:
  exact closed-form evaluation `weightedBidiscMeasure_boundaryProdSublevel_eq` for $V_\beta(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\})$, repaired Lemma 2.4 (`lemma_vollema_on_Ioc`, `lemma_vollema_global`, `lemma_vollema_global_lower`), counterexample to the literal global pure-log upper bound (`lemma_vollema_counterexample`, `not_lemma_vollema_global_log`), logarithmic absorption, and geometric-mean volume estimate (`weightedBidiscMeasure_preimage_le_of_two_bounds`).
- `Papers/arxiv_2509_04366/RationalInner.lean`:
  unimodularity on $\mathbb{T}^2$, Rudin's inequality (`norm_reflectPoly_le_of_isStableOnBidisc`), maximum-modulus dichotomy, counterexample $p(z_1, z_2) = 1 - z_1 z_2$ to unamended Lemma 2.2 (`not_lemma_zeroset_without_nonconst`), repaired Lemma 2.2 (`lemma_zeroset`, `lemma_zeroset_of_nonconst`), Hurwitz automatic non-constancy under finite/unique $\mathbb{T}^2$-zeros (`mapsTo_rifFun_ball_of_finite_torusZeros`, `mapsTo_rifFun_ball_of_unique_torusZero`), Remark 2.3 boundary distance bounds (`remark_infDist_ge_min`, `one_sub_norm_bounds`, `infDist_ge_half_boundaryProd`), and Knese / twisted-Knese algebra (`knese_sum_of_squares`).
- `Papers/arxiv_2509_04366/LojasiewiczBound.lean`:
  real-analyticity of $z \mapsto |p(z)|^2$ and $|p(z)|^2 - |\widetilde{p}(z)|^2$, compact global Łojasiewicz distance inequality (`exists_lojasiewicz_on_compact`), and fixed-$\zeta$ and uniform-in-$\zeta \in \mathbb{T}$ boundary-product lower bounds (`exists_rifFun_sub_zeta_lower`, `exists_uniform_rifFun_sub_torus_lower`).
- `Papers/arxiv_2509_04366/MainTheorem.lean`:
  Lemma 2.1 (`lemma_carleson_criterion`), degeneracy of literal $a \le -1$ weighted area spaces (`weightedBidiscMeasure_bidiscCarlesonBox_eq_top_of_le_neg_one`, `bidiscWeightedBergmanSpace_eq_zero_of_le_neg_one`), Theorem 2.5 (`theorem_bounded`, plus finite-zeros generalization `theorem_bounded_of_finite_torusZeros`), Section 3 Knese diagonal $q = 2$ and rotated $\Phi_{A, B}$ boundedness (`theorem_knese_diagonal_bounded`, `theorem_twistedKnesePair_bounded`), and non-vacuous joint instantiation (`joint_nonvacuity_example`).
- `README.md#formalization-notes`:
  formalized counterexamples, degeneracy proofs, and sharp repairs for Lemma 2.1, Lemma 2.2, and Lemma 2.4.

## Formalization Notes

This note documents statement-level discrepancies identified while formalizing Athanasios Beslikas, *Composition operators and Rational Inner Functions II: Boundedness between two different Bergman spaces* (`arXiv:2509.04366`, `main.tex`). All counterexamples, degeneracy theorems, and repaired statements below are formalized under standard Lean axioms in `Papers/arxiv_2509_04366/`.

### 1. Lemma 2.2 (`main.tex:53-59`)

#### Statement issue

Lemma 2.2 (`main.tex:53-56`, `arXiv:2509.04366`) asserts that for every polynomial $p \in \mathbb{C}[z_1, z_2]$ stable on $\mathbb{D}^2$ and vanishing at some point $\tau \in \mathbb{T}^2$, the level polynomial $P_\zeta(z_1, z_2) = \widetilde{p}(z_1, z_2) - \zeta p(z_1, z_2)$ satisfies $\mathcal{Z}(P_\zeta) \cap \mathbb{D}^2 = \varnothing$ and $\mathcal{Z}(P_\zeta) \cap \overline{\mathbb{D}^2} \subset \partial \mathbb{D}^2$ for every $\zeta \in \mathbb{T}$.

As written, this fails when $\phi = \widetilde{p}/p$ reduces to a unimodular constant (which is not ruled out by stability on $\mathbb{D}^2$, bidegree $(n, m) \in \mathbb{Z}_{>0}^2$, and $\tau \in \mathcal{Z}(p) \cap \mathbb{T}^2$ alone). Specifically, for $p(z_1, z_2) = 1 - z_1 z_2$:
- $\mathrm{bideg}(p) = (1, 1)$;
- $p$ is stable on $\mathbb{D}^2$ (since $|z_1 z_2| < 1$ on $\mathbb{D}^2$);
- $p(1, 1) = 0$ with $(1, 1) \in \mathbb{T}^2$;
- $\widetilde{p}(z_1, z_2) = z_1 z_2 (1 - (z_1 z_2)^{-1}) = z_1 z_2 - 1 = -p(z_1, z_2)$, so for $\zeta = -1 \in \mathbb{T}$ the level polynomial $P_{-1} = \widetilde{p} + p \equiv 0$ vanishes identically on $\mathbb{D}^2$.

#### Formalized counterexample and repair

- Counterexample: `Papers.arxiv_2509_04366.counterexamplePoly` and `Papers.arxiv_2509_04366.not_lemma_zeroset_without_nonconst` (`Papers/arxiv_2509_04366/RationalInner.lean`).
- Sharp repair: adding the non-constancy hypothesis $\phi(\mathbb{D}^2) \subset \mathbb{D}$ (equivalently non-constancy of $\phi$ on $\mathbb{D}^2$, or $\widetilde{p} \ne \zeta p$ for all $\zeta \in \mathbb{T}$; see `mapsTo_rifFun_ball_iff_forall_levelPoly_ne_zero` and `mapsTo_rifFun_ball_iff_not_exists_const`) makes all conclusions of Lemma 2.2 hold (`Papers.arxiv_2509_04366.lemma_zeroset` and `Papers.arxiv_2509_04366.lemma_zeroset_of_nonconst`).
- Compatibility with Theorem 2.5: under Theorem 2.5's assumption that $\mathcal{Z}(p) \cap \mathbb{T}^2$ is a singleton (more generally, nonempty and finite), Hurwitz's theorem forces $\mathcal{Z}(p) \cap \overline{\mathbb{D}^2} \subset \mathbb{T}^2$ and automatically guarantees $\phi(\mathbb{D}^2) \subset \mathbb{D}$ (`zeroSet_inter_closure_bidisc_subset_distinguishedBoundary_of_finite`, `mapsTo_rifFun_ball_of_finite_torusZeros`, `mapsTo_rifFun_ball_of_unique_torusZero`), so Theorem 2.5 requires no extra hypothesis.

### 2. Lemma 2.4 (`main.tex:64-70`)

#### Statement issue

Lemma 2.4 (`main.tex:64-68`, `arXiv:2509.04366`) states that for all $\beta > 0$ and all $\delta \in (0, 1)$,
$$V_\beta\bigl(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\}\bigr) \simeq \delta^{\beta + 1} \log \frac{1}{\delta}$$
with implied constants depending only on $\beta$. While the lower bound holds on all of $(0, 1)$ (`Papers.arxiv_2509_04366.lemma_vollema_global_lower`), the upper bound fails as $\delta \to 1^-$: the left-hand side converges to $V_\beta(\mathbb{D}^2) = (\beta + 1)^{-2} > 0$, whereas $\delta^{\beta + 1} \log(1/\delta) \to 0$. Indeed, exact evaluation of the integral gives
$$V_\beta\bigl(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\}\bigr) = \frac{\delta^{\beta + 1}}{\beta + 1}\left(\frac{1}{\beta + 1} + \log \frac{1}{\delta}\right) \qquad (\beta > -1,\ \delta \in (0, 1]).$$

#### Formalized counterexample and repair

- Exact formula: `Papers.arxiv_2509_04366.weightedBidiscMeasure_boundaryProdSublevel_eq` (`Papers/arxiv_2509_04366/VolumeEstimate.lean`).
- Counterexample: for every $\beta > 0$ and every $C \in \mathbb{R}$, `Papers.arxiv_2509_04366.lemma_vollema_counterexample` constructs $\delta \in (0, 1)$ at which $C \delta^{\beta + 1} \log(1/\delta) < V_\beta(\{z \in \mathbb{D}^2 : (1 - |z_1|^2)(1 - |z_2|^2) \le \delta\})$, formalized in negated form as `Papers.arxiv_2509_04366.not_lemma_vollema_global_log`.
- Sharp repairs:
  1. Two-sided equivalence with $\delta^{\beta + 1} \log(1/\delta)$ holds on $(0, \delta_0]$ for any fixed cutoff $\delta_0 \in (0, 1)$ (`Papers.arxiv_2509_04366.lemma_vollema_on_Ioc`).
  2. Global two-sided equivalence on all of $(0, 1)$ holds with $\delta^{\beta + 1} (1 + \log(1/\delta))$ (`Papers.arxiv_2509_04366.lemma_vollema_global`), while the pure-log lower bound holds globally on $(0, 1)$ (`Papers.arxiv_2509_04366.lemma_vollema_global_lower`).
  3. This global bound (with $\log(1/\delta) \le \delta^{-1}$) suffices uniformly for all $\delta \in (0, 2)$ in the proof of Theorem 2.5 (`weightedBidiscMeasure_boundaryProdSublevel_le_rpow`, `weightedBidiscMeasure_preimage_le_of_two_bounds`).

### 3. Section 1 and Lemma 2.1 (`main.tex:30, 33, 43-47`)

#### Statement issue

Section 1 (`main.tex:30, 33`) defines $A^2_\beta(\mathbb{D}^2)$ via the weighted area integral $\int_{\mathbb{D}^2} |f(z_1, z_2)|^2 (1 - |z_1|^2)^\beta (1 - |z_2|^2)^\beta \, dV(z_1, z_2) < +\infty$ for $\beta \ge -1$ (and mentions $a \ge -1$ in the abstract), using $-1$ as standard limit notation for the Hardy space $H^2(\mathbb{D}^2)$. Before Lemma 2.1 (`main.tex:43`), the text states $a, \beta > 0$, while Lemma 2.1 (`main.tex:44-47`) omits explicit quantifier bounds on $a$ and $\beta$.

Under the literal area integral definition of `main.tex:33` (`Complex.BidiscWeightedBergmanSpace 2 a` and `Complex.weightedBidiscMeasure a`), every weight $a \le -1$ collapses $A^2_a(\mathbb{D}^2)$ to $\{0\}$ and assigns infinite measure to every product Carleson box $S(\zeta, \delta)$. Moreover, for the Hardy-space limit $H^2(\mathbb{D}^2)$, Hastings's single-box Carleson measure condition fails in general on the bidisc (by Carleson's 1974 / Chang's 1979 theorem, Carleson measures on $H^2(\mathbb{D}^2)$ require testing against arbitrary open subsets of $\mathbb{T}^2$ rather than single product boxes).

#### Formalized clarification

- Degeneracy of literal $a \le -1$: `Papers.arxiv_2509_04366.bidiscWeightedBergmanSpace_eq_zero_of_le_neg_one` proves every function in `Complex.BidiscWeightedBergmanSpace 2 a` vanishes identically for $a \le -1$, and `Papers.arxiv_2509_04366.weightedBidiscMeasure_bidiscCarlesonBox_eq_top_of_le_neg_one` proves `Complex.weightedBidiscMeasure a (Complex.bidiscCarlesonBox ζ δ) = ⊤` (`Papers/arxiv_2509_04366/MainTheorem.lean`).
- Weighted Bergman scope: `Papers.arxiv_2509_04366.lemma_carleson_criterion` is formalized for all genuine weighted Bergman weights $a > -1$ (`[Fact (-1 < a)]`) and $\beta \in \mathbb{R}$, which covers every application in the paper—in particular Theorem 2.5 (`main.tex:72, 99`), where $a = \frac{\beta}{2q} - 2 > -1$ for all $\beta > 2q$.
