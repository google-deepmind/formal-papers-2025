# Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christopher D. Sinclair and Jonathan M. Wells, *Hyperpfaffian Correlations
for Beta-Ensembles: Beta an Even Square Integer* (`arXiv:2509.05487v2`).

## Formalization Notes

Source inspected: `pfaffianext2_revised.tex` (Christopher D.
Sinclair and Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even
Square Integer*, `arXiv:2509.05487v2`).

All main theorems of the paper hold under the stated framework once seven local statement
discrepancies (exponent shifts, sign/normalization conventions, double-factorial parity, and
boundary conditions) are aligned across sections. Each item below cites the exact line numbers in
`pfaffianext2_revised.tex`, points to a compiling counterexample on
genuine carriers satisfying all standing assumptions of the paper (in
`Papers/arxiv-2509.05487/SourceErrata.lean`), and records the repaired formalization.

### 1. Monomial Wronskian Exponent Shift (`Section 3.5`, `Lemma 1`, lines 559–568)

- **Source statement**: For $\mathfrak{t} \in \binom{[N)}{L}$ and
  $\mathbf{m}(x) = (1, x, \ldots, x^{N-1})$, line 566 writes
  $$\mathrm{Wr}(\mathbf{m}_{\mathfrak{t}}(x)) = \widetilde{\Delta}\mathfrak{t} \, x^{\Sigma\mathfrak{t}},$$
  where $\Sigma\mathfrak{t} = \mathfrak{t}(1) + \cdots + \mathfrak{t}(L)$.
- **Note**: In the $L \times L$ Hasse-Wronskian matrix
  $[D^{\ell}(x^{\mathfrak{t}(k)})]_{\ell,k=0}^{L-1}$, the $\ell$-th row applies
  $D^{\ell} = \frac{1}{\ell!}\frac{d^{\ell}}{dx^{\ell}}$ and therefore lowers every monomial degree
  by $\ell$. Factoring out powers of $x$ across rows $\ell = 0, \ldots, L - 1$ shifts the exponent
  by $-\sum_{\ell=0}^{L-1} \ell = -\frac{L(L-1)}{2}$, giving
  $$\mathrm{Wr}(\mathbf{m}_{\mathfrak{t}}(x)) = \widetilde{\Delta}\mathfrak{t} \, x^{\Sigma\mathfrak{t} - L(L-1)/2}.$$
  Since $\mathfrak{t}(k) \ge k$ for strictly increasing indices, $\Sigma\mathfrak{t} \ge L(L-1)/2$
  always holds. The same missing shift propagates into the source statements of Proposition 1,
  Proposition 2, and Proposition 6 (Items 3, 4, and 6 below), whereas Section 4.2 and Theorem 2
  include the full shift via $\delta\mathfrak{u} = \Sigma\mathfrak{u} - L(N' - 1)/2$ and
  $L(N - 1)/2$.
- **Lean counterexample**: `Papers.arxiv_2509_05487.erratum1_monomial_wronskian_counterexample`
  (`SourceErrata.lean`) at $L = 2, N = 2, \mathfrak{t} = \{0, 1\}, x = 2$, where
  $\mathrm{Wr}(\mathbf{m}_{\{0,1\}}(2)) = 1$ whereas $\widetilde{\Delta}\{0,1\} \cdot 2^{0+1} = 2$.
- **Formalization**: `Papers.arxiv_2509_05487.hasseWronskian_monomialFamily` and
  `wronskianEval_monomialFamily` (`WronskianBlade.lean`, built on
  `Polynomial.hasseWronskian_monomial` in `ConfluentVandermonde.lean`).

### 2. Reversed $2 \times 2$ Skew Wronskian Sign (`Section 4.1` & `Corollary 1`, lines 646–737)

- **Source statement**: Lines 646–648, 656, 667, and 679 define
  $\mathrm{Wr}(p_j, p_k; x) = p_j'(x) p_k(x) - p_j(x) p_k'(x)$ and
  $\langle f, g \rangle_u = \int (f'(x) g(x) - f(x) g'(x)) u(x)\,d\mu(x)$, while asserting
  $Z = \mathrm{Pf}(\mathbf{G})$ (line 704) and Corollary 1 (lines 718–737). (Line 724 also writes
  $|y_k - y_j|^4$, matching $(y_k - y_j)^4$ on real ensembles $W \subseteq \mathbb{R}$ and
  absorbing $|c(y_j)|$ powers under `IsBetaGauge`.)
- **Note**: In Section 3.4 (line 547), the normalized Wronskian for $L = 2$ is
  $\det \begin{pmatrix} p_j & p_k \\ p_j' & p_k' \end{pmatrix} = p_j p_k' - p_j' p_k$, which fixes
  the sign of $\omega(x) = \sum_{j < k} \mathrm{Wr}(p_j, p_k; x)\,\mathbf{e}_j \wedge \mathbf{e}_k$
  in the confluent Vandermonde determinant and in Theorem 1. Reversing the sign to
  $p_j' p_k - p_j p_k'$ negates the $2M \times 2M$ matrix $\mathbf{G}$ and the
  $2(M - m) \times 2(M - m)$ matrix $\mathbf{G}_{\mathbf{y}}$, multiplying $\mathrm{Pf}(\mathbf{G})$
  by $(-1)^M$ and $\mathrm{Pf}(\mathbf{G}_{\mathbf{y}})$ by $(-1)^{M - m}$. For odd $M$ this gives
  $\mathrm{Pf}(\mathbf{G}_{\mathrm{rev}}) = -Z$, and for odd $M - m$ Corollary 1 yields negative
  values for the nonnegative density $R_m(\mathbf{y})$. (The subsequent derivation in lines 815–916
  likewise relies on the consistent $f g' - f' g$ convention.)
- **Lean counterexample**: `Papers.arxiv_2509_05487.erratum2_reversed_skew_wronskian_counterexample`
  (`SourceErrata.lean`) on $W = [0, 1]$ with Lebesgue measure and $w \equiv 1$: at $M = 1, \beta = 4$,
  $Z = 1$ whereas $\mathrm{Pf}(\mathbf{G}_{\mathrm{rev}}) = -1$; at $M = 2, m = 1, \beta = 4, y = (0)$,
  $R_1(0) = 6$ whereas the reversed-sign Corollary 1 formula gives $-6$.
- **Formalization**: `Papers.arxiv_2509_05487.skewInnerPoly`, `realSkewInnerPoly`,
  `unifiedPartitionFn_two_eq_pfaffian`, `betaPartitionFn_two_eq_pfaffian_real`,
  `unifiedCorrelationFn_two_eq_pfaffian`, `betaCorrelationFn_two_eq_norm_mul_pfaffian_of_isBetaGauge`,
  `betaCorrelationFn_two_eq_pfaffian_real`, and `unitInterval_two_four_witness`
  (`PfaffianReduction.lean`), all using $f g' - f' g$.

### 3. Selberg / Beta-Moment Hyperpfaffian Formula (`Section 4.3`, `Proposition 1`, lines 1131–1136)

- **Source statement**: For Beta function $B(a, b)$,
  $$\mathrm{PF}\!\left(\sum_{\mathfrak{t} \in \binom{[N)}{L}} \frac{B(a + \Sigma\mathfrak{t}, b)}{B(a, b)}\,\widetilde{\Delta}\mathfrak{t}\,\mathbf{e}_{\mathfrak{t}}\right) = \frac{1}{M!} \prod_{n=0}^{M-1} \frac{\Gamma(a + n\beta/2)\Gamma(b + n\beta/2)\Gamma((n+1)\beta/2 + 1)}{\Gamma(a + b + (M + n - 1)\beta/2)\Gamma(1 + \beta/2)}.$$
- **Note**: Two discrepancies combine here:
  1. By Lemma 1 (repaired), $\int_0^1 x^{a-1}(1 - x)^{b-1}\mathrm{Wr}(\mathbf{m}_{\mathfrak{t}}(x))\,dx = \widetilde{\Delta}\mathfrak{t}\, B(a + \Sigma\mathfrak{t} - L(L-1)/2, b)$, so the Beta argument is missing $-L(L-1)/2$.
  2. Dividing each coordinate of the Gram $L$-vector by $B(a, b)$ scales the homogeneous
     degree-$M$ hyperpfaffian by $B(a, b)^{-M}$; however, the right-hand side equals
     $\frac{1}{M!}$ times the unnormalized Selberg integral (without the $B(a, b)^{-M}$ factor).
- **Lean counterexample**: `Papers.arxiv_2509_05487.erratum3_selberg_beta_counterexample`
  (`SourceErrata.lean`) for $L = 2, M = 1, \beta = 4$:
  1. At $(a, b) = (1, 1)$, the literal formula gives $\mathrm{LHS} = 1/2 \ne 1 = \mathrm{RHS}$.
  2. At $(a, b) = (2, 1)$, even with $-L(L-1)/2$ restored inside $B(\cdot, 1)$, dividing by
     $B(2, 1) = 1/2$ on the left leaves $\mathrm{LHS} = 1 \ne 1/2 = \mathrm{RHS}$.
- **Formalization**: `Papers.arxiv_2509_05487.hyperpfaffianVec_selberg_eval` (unnormalized Beta moments
  $B(a + \Sigma\mathfrak{t} - L(L-1)/2, b)$ matching Selberg) and
  `hyperpfaffianVec_selberg_eval_normalized` (normalized by $B(a, b)$ on the left and
  $B(a, b)^{-M}$ on the right) in `HyperpfaffianEvaluations.lean`.

### 4. Mehta / Normal-Moment Hyperpfaffian Formula (`Section 4.3`, `Proposition 2`, lines 1144–1153)

- **Source statement**: Let $E$ be the subset of $\binom{[N)}{L}$ with $\Sigma\mathfrak{t}$ even.
  Lines 1148–1150 state
  $$\mathrm{PF}\!\left(\sum_{\mathfrak{t} \in E} (\Sigma\mathfrak{t})!!\,\widetilde{\Delta}\mathfrak{t}\,\mathbf{e}_{\mathfrak{t}}\right) = \frac{1}{M!}\prod_{n=1}^M \frac{(\beta n / 2)!}{(\beta / 2)!},$$
  explicitly defining $(2j)!! = 2j \cdot (2j - 2) \cdots 4 \cdot 2$ and identifying it with the
  $(2j)$-th moment of a standard normal random variable.
- **Note**: Two discrepancies arise:
  1. By Lemma 1 (repaired), the integrand power of $x$ is $\Sigma\mathfrak{t} - L(L - 1)/2$ rather
     than $\Sigma\mathfrak{t}$, which shifts both the parity predicate `Even` and the moment order by
     $-L(L - 1)/2$.
  2. The $(2k)$-th moment of a standard normal $\mathcal{N}(0, 1)$ variable is the *odd* double
     factorial $(2k - 1)!! = \prod_{i=0}^{k-1}(2i + 1)$ (equal to $1$ at $k = 0$), not the even
     double factorial $(2k)!! = 2^k k!$ (for instance, $\mathbb{E}[X^4] = 3 \ne 8 = 4!!$).
- **Lean counterexample**: `Papers.arxiv_2509_05487.erratum4_mehta_normal_counterexample`
  (`SourceErrata.lean`):
  1. At $L = 2, M = 1$, $\Sigma\{0, 1\} = 1$ is odd so $E = \emptyset$, giving $0 \ne 1$.
  2. At $L = 4, M = 1$, $\Sigma\{0, 1, 2, 3\} = 6$ is even, giving $6!! = 48 \ne 1$.
  3. $\frac{1}{\sqrt{2\pi}} \int_{\mathbb{R}} x^4 e^{-x^2/2}\,dx = 3 \ne 8 = 4!!$.
- **Formalization**: `Papers.arxiv_2509_05487.hyperpfaffianVec_mehta_moments` and
  `hyperpfaffianVec_mehta_moments_filter` (`HyperpfaffianEvaluations.lean`), using
  `Even (subsetSum t - L * (L - 1) / 2)` and `(subsetSum t - L * (L - 1) / 2 - 1)‼`.

### 5. Circular One-Point Hyperpfaffian Formula (`Section 4.3`, `Proposition 5`, lines 1207–1213)

- **Source statement**: Line 1209 states
  $$\mathrm{PF}\!\left(\sum_{|\delta\mathfrak{u}| \le \beta/2} \binom{\beta}{\delta\mathfrak{u} + \beta/2} (-y)^{\delta\mathfrak{u}}\,\widetilde{\Delta}\mathfrak{u}\,\mathbf{e}_{\mathfrak{u}}\right) = \frac{1}{(M-1)!} \binom{\beta M / 2}{\beta/2, \ldots, \beta/2} y^{\beta(M-1)/2}.$$
- **Note**: In the Laurent expansion of $y^{-\beta/2}(x - y)^\beta$ (line 1205) or
  $x^{-\beta/2}(x - y)^\beta$ (Theorem 2 at $m = 1$), the coefficient of $x^{\delta\mathfrak{u}}$
  in $x^{-\beta/2}(x - y)^\beta$ is $\binom{\beta}{\delta\mathfrak{u} + \beta/2}(-y)^{\beta/2 - \delta\mathfrak{u}}$
  (equivalently, $(-y)^{\beta/2 - \delta\mathfrak{u}}$ carries power $\beta/2 - \delta\mathfrak{u}$,
  not $\delta\mathfrak{u}$). With $(-y)^{\delta\mathfrak{u}}$, the left-hand side at $L = 2, M = 2$
  is the constant $6$, independent of $y$, whereas the right-hand side is $6 y^2$.
- **Lean counterexample**: `Papers.arxiv_2509_05487.erratum5_circular_one_point_counterexample`
  (`SourceErrata.lean`) at $L = 2, M = 2, \beta = 4, y = i$, giving $\mathrm{LHS} = 6 \ne -6 = \mathrm{RHS}$.
- **Formalization**: `Papers.arxiv_2509_05487.hyperpfaffianVec_circular_one_point_circle`,
  `hyperpfaffianVec_circular_one_point_eval`, and `hyperpfaffianVec_circular_one_point_eval_filter`
  (`HyperpfaffianEvaluations.lean`).

### 6. Missing $2 \le M$ Hypothesis in Self-Wedge Vanishing (`Section 4.3`, `Proposition 6`, lines 1217–1222)

- **Source statement**: Lines 1218–1221 assert without restricting $M$ that for any $x \in \mathbb{C}$,
  $$\mathrm{PF}\!\left(\sum_{\mathfrak{t} \in \binom{[N)}{L}} x^{\Sigma\mathfrak{t}}\,\widetilde{\Delta}\mathfrak{t}\,\mathbf{e}_{\mathfrak{t}}\right) = 0.$$
- **Note**: The vanishing argument relies on $\omega(x) \wedge \omega(x) = 0$ inside the
  $M$-fold wedge power $\omega(x)^{\wedge M}$, which holds only when $M \ge 2$. At $M = 1$
  ($N = L$), there is a unique $L$-element subset $[L)$ with $\widetilde{\Delta}[L) = 1$, so
  $\mathrm{PF}(\omega(x)) = x^{\Sigma[L)} \ne 0$ for $x \ne 0$ (and equals $1 \ne 0$ for all $x$
  under the Lemma 1 shifted exponent $\Sigma\mathfrak{t} - L(L-1)/2$).
- **Lean counterexample**: `Papers.arxiv_2509_05487.erratum6_vanishing_blade_missing_M_ge_two_counterexample`
  (`SourceErrata.lean`) at $L = 2, M = 1, x = 1$, yielding $\mathrm{PF} = 1 \ne 0$ for both shifted
  and unshifted monomial sums.
- **Formalization**: `Papers.arxiv_2509_05487.hyperpfaffianVec_monomial_vanishing_shifted` and
  `hyperpfaffianVec_monomial_vanishing` (`HyperpfaffianEvaluations.lean`), requiring `2 ≤ M`.

### 7. Pair-Correlation $\frac{1}{2\pi}$ Normalization Factor (`Section 4.2.1`, line 1077; `Appendix`, lines 1439, 1469, 1514)

- **Source statement**: Line 1077 in Section 4.2.1 and lines 1439, 1469, 1514 in Appendix Cases
  I–III include an explicit factor $\frac{1}{2\pi}$ in front of the formula for $R_2(\theta)$
  (echoing the remark on lines 316–317).
- **Note**: Throughout Sections 2.4, 4.2, and 4.3 (lines 302, 987, and Corollary 2 /
  line 1046), $\mu$ is explicitly specified as the normalized Haar probability measure
  $d\mu(\theta) = \frac{d\theta}{2\pi}$ on $\mathbb{T}$, under which $R_1(y) = M$ and
  $\int_{\mathbb{T}} R_2(y_1, y_2)\,d\mu(y_2) = (M - 1)R_1(y_1) = M(M - 1)$. Directly substituting
  $y_1 = e^{i\theta}, y_2 = e^{-i\theta}$ into Corollary 2 gives the exact formula without any
  $\frac{1}{2\pi}$ factor; dividing by $2\pi$ switches instead to the unnormalized arc-length
  measure $d\theta$ without adjusting $Z$ or $R_1$, causing
  $\frac{1}{2\pi}\int_0^{2\pi} R_2(\theta)\,d\theta$ to equal $\frac{M(M-1)}{2\pi}$ instead of
  $M(M - 1)$.
- **Lean counterexample**: `Papers.arxiv_2509_05487.erratum7_pair_correlation_spurious_two_pi_counterexample`
  (`SourceErrata.lean`) at $L = 2, M = 2, \beta = 4, \theta = \pi/2$, where the Haar-normalized
  pair correlation equals $16/3$ whereas the $\frac{1}{2\pi}$-scaled expression evaluates to
  $\frac{8}{3\pi} \ne \frac{16}{3}$. (Moreover, `integral_circularPairCorrelationAngle_zeroTwoPi`
  and `integral_circularPairCorrelationAngle_four_sixteen_zeroTwoPi` in `CircularEnsemble.lean`
  verify $\int_0^{2\pi} R_2(\theta)\,\frac{d\theta}{2\pi} = M(M - 1)$.)
- **Formalization**: `Papers.arxiv_2509_05487.circularPairCorrelationAngle_eq_sum_unordered`,
  `circularPairCorrelationAngle_eq_sum_sorted`, and
  `circularPairCorrelationAngle_{four,five,six}_sixteen_{poly,fourier}` (`CircularEnsemble.lean`),
  matching Corollary 2 under Haar probability measure.

## Source & Attribution

- **Title**: *Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer*
- **Author(s)**: Christopher D. Sinclair, Jonathan M. Wells
- **Copyright**: Copyright © 2026 Christopher D. Sinclair, Jonathan M. Wells (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05487 (`arXiv:2509.05487v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic and analytic constructions, numbered and
unnumbered theorems, lemmas, propositions, corollaries, proofs, and Appendix evaluations compiled
in `pfaffianext2_revised.tex` (lines 1–1585). Every result in
both `Papers.arxiv_2509_05487` and its supporting `PaperLib` modules is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
custom axioms, zero megatheorems, and zero assumed open conjectures.

The five PDF figures in `pfaffianext2_revised.tex` (`fig:2pt`, `fig:2pt2`, `fig:m4fourier`,
`fig:m5fourier`, `fig:m6fourier`) plot the pair-correlation functions `R_2(θ)` and Fourier cosine
coefficients for small `β` and `M`; the underlying exact algebraic and trigonometric formulas for
`R_2(θ)` at `β = 4, M = 2` and `β = 16, M ∈ {4, 5, 6}` are formally proved in full.

Seven mathematical statement discrepancies in `arXiv:2509.05487v2` (exponent shifts, sign and
normalization conventions, double-factorial parity, and boundary hypotheses) are documented with
compiling counterexamples on genuine carriers under all standing paper assumptions and repaired
mathematically; see `## Formalization Notes` and `SourceErrata.lean`.

## Main Results

All paper declarations live strictly inside `namespace Papers.arxiv_2509_05487` and are
re-exported by `Papers/arxiv-2509.05487.lean`.

| Source Item (`arXiv:2509.05487v2`) | Key Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Sec. 2.1 (`subsec:point-process`): point processes, cylinder `σ`-algebra, exchangeability, `m`-point correlation & occupation moments | `occupationCount`, `cylinderMeasurableSpace`, `map_perm_withDensity_eq_iff`, `marginalCorrelation`, `marginalCorrelationReal`, `integral_prod_occupationCount_mul` | `BetaEnsemble.lean` |
| Sec. 2.2 (`subsec:beta-ensemble`): `β`-ensembles, gauge `c(x)`, unified complex weight `u(x)` | `betaPartitionFn`, `betaCorrelationFn`, `IsBetaGauge`, `realBetaGauge`, `circleBetaGauge`, `complexEnsembleWeight`, `ofReal_betaPartitionFn_eq_unifiedPartitionFn`, `ofReal_betaCorrelationFn_eq_unifiedCorrelationFn` | `BetaEnsemble.lean` |
| Sec. 2.4 & Sec. 4.3 (`R_1 = M`): circular Haar measure, rotational invariance, `R_1(y) = M`, `β = 4, M = 2` witness | `circularPartitionFn`, `circularCorrelationFn`, `circularPairCorrelationAngle`, `circularPartitionFn_eq_multinomial`, `circularCorrelationFn_mul_left`, `circularCorrelationFn_one`, `circularPairCorrelationAngle_two_four` | `BetaEnsemble.lean` |
| Sec. 3.1–3.4: set partitions, Hodge star, dual pairing, hyperpfaffian `PF`, `L = 2` Pfaffian & examples `(3.1)`, confluent Vandermonde blades | `subsetSum`, `subsetVandermonde`, `hodgeStar`, `exteriorDotPairing`, `hyperpfaffianVec`, `hyperpfaffianVec_two_matrixBivectorVec`, `matrixBivectorVec_blockDiagSkew2`, `matrixBivectorVec_upperOnesAlt`, `hyperpfaffianVec_diagonal`, `hyperpfaffianVec_upperOnes_two`, `polyBlade`, `wronskianEval`, `topIntegral_prod_polyBlade` | `WronskianBlade.lean` |
| Sec. 3.5, Lemma 1 (L559–568, repaired): monomial Wronskian with `- L(L - 1)/2` exponent shift | `monomialFamily`, `hasseWronskian_monomialFamily`, `wronskianEval_monomialFamily`, `polyBlade_monomialFamily` | `WronskianBlade.lean` |
| Sec. 5.1, Lemma 2 (`lemma:wrons`, L1291–1306): Wronskian gauge-scaling for polynomials and `(L - 1)`-differentiable functions | `wronskianEval_mul_scalar`, `analyticWronskian`, `analyticWronskian_mul_scalar`, `analyticWronskian_mul_scalar_of_contDiff` | `WronskianBlade.lean` |
| Sec. 4 opening & `(4.1)` (`eq:Z`, L571–615): weighted blade `\widetilde{\omega}`, multivector integral & Fubini, Gram `L`-vector `\gamma`, `Z = PF(\gamma)` | `weightedPolyBlade`, `integralExteriorPower`, `gramVector`, `realGramVector`, `unifiedPartitionFn_eq_hyperpfaffianVec`, `betaPartitionFn_eq_hyperpfaffianVec_real`, `unifiedCorrelationFn_eq_topIntegral_gramVector`, `hyperpfaffianVec_gramVector_eq` | `MainTheorem.lean` |
| Sec. 4, Theorem 1 (`thm:main`, L616–628) & Sec. 5.1 proof (L1308–1383): adapted family `\mathbf{q}_{\mathbf{y}}`, `\eta_{\mathbf{y}}`, `\gamma_{\mathbf{y}}`, hyperpfaffian `R_m(\mathbf{y})` | `adaptedMonicFamily`, `prod_polyBlade_adaptedMonicFamily`, `shiftedTailBlade`, `correlationGramVector`, `realCorrelationGramVector`, `unifiedCorrelationFn_eq_hyperpfaffian`, `betaCorrelationFn_eq_norm_mul_hyperpfaffian_of_isBetaGauge`, `betaCorrelationFn_eq_hyperpfaffian_real` | `MainTheorem.lean` |
| Sec. 4.1 & Corollary 1 (L630–737, repaired L547 Wronskian sign): `β = 4` skew inner product, Gram Pfaffian `Z = Pf(G)`, and `R_m` Pfaffian formula | `skewInnerPoly`, `realSkewInnerPoly`, `gramMatrix`, `realGramMatrix`, `unifiedPartitionFn_two_eq_pfaffian`, `corrGramMatrix`, `unifiedCorrelationFn_two_eq_pfaffian`, `betaCorrelationFn_two_eq_norm_mul_pfaffian_of_isBetaGauge`, `betaCorrelationFn_two_eq_pfaffian_real` | `PfaffianReduction.lean` |
| Sec. 4.1 (L739–984): jet evaluation `J_y`, `ker J_y`, Jacobi reduction, `2 × 2` Pfaffian kernel `K_M`, skew-orthogonal prekernel, general-`L` jet kernel | `jetEvalMap`, `mem_ker_jetEvalMap_iff`, `kerEquivNodesProd`, `adaptedBasisMatrix`, `confluentJetBlockMatrix`, `prod_sub_mul_pfaffian_corrGramMatrix_div_gramMatrix`, `scalarPrekernel`, `pfaffianKernelMatrix`, `unifiedCorrelationFn_two_eq_pfaffian_kernel`, `betaCorrelationFn_two_eq_pfaffian_kernel_real`, `IsSkewOrthogonal`, `scalarPrekernel_of_isSkewOrthogonal` | `PfaffianReduction.lean` |
| Sec. 4.2, Theorem 2 (`thm:circ-thm`, L1002–1016) & Sec. 5.2 (L1384–1412): circular Gram `L`-vector and centered Laurent correlation formula | `centeredSubsetSum`, `circularGramVector`, `circularPartitionFn_eq_hyperpfaffianVec`, `centeredLaurentCoeff`, `circularCorrelationGramVector`, `circularCorrelationFn_eq_hyperpfaffian`, `circularCorrelationFn_eq_hyperpfaffian_laurent` | `CircularEnsemble.lean` |
| Sec. 4.2, Corollary 2 (`cor:moduli`, L1018–1048): shift `L`-vectors `\epsilon^j`, conjugate-reciprocal symmetry, moduli correlation formula | `circularShiftVec`, `circularLaurentShiftSum`, `circularCorrelationFn_eq_hyperpfaffian_moduli`, `star_centeredLaurentCoeff_neg_of_prod_eq_one` | `CircularEnsemble.lean` |
| Sec. 4.2.1 (`sec:pair-cor`, L1050–1082, repaired Haar normalization): centered Laurent polynomials `b_j(θ)`, unordered & sorted pair-correlation expansions, normalization integral | `pairLaurentCoeffPoly`, `pairLaurentCoeff`, `IsSortedShiftTuple`, `sortedShiftTuples`, `shiftTupleMult`, `circularPairCorrelationAngle_eq_sum_unordered`, `circularPairCorrelationAngle_eq_sum_sorted`, `integral_circularPairCorrelationAngle_zeroTwoPi` | `AppendixPolynomials.lean`, `CircularEnsemble.lean` |
| Appendix Cases I–III (L1417–1564, repaired Haar normalization): exact `β = 16`, `M = 4, 5, 6` degree-`4` hyperpfaffian evaluations and polynomial/Fourier `R_2(θ)` formulas | `appendixPolyM{4,5,6}`, `appendixFourierM{4,5,6}`, `{two,three,four}_factorial_mul_hyperpfaffian_appendixGamma_M{4,5,6}`, `circularPairCorrelationAngle_{four,five,six}_sixteen_{poly,fourier}` | `AppendixPolynomials.lean`, `AppendixHyperpfaffianBridge.lean`, `AppendixHyperpfaffian.lean`, `CircularEnsemble.lean` |
| Sec. 4.3 (L1101–1111): diagonal multivectors and basis permutations | `hyperpfaffian_diagonal_ιMulti`, `hyperpfaffianVec_diagonal_ιMulti`, `hyperpfaffianVec_map_perm`, `hyperpfaffianVec_diagonal_perm` | `HyperpfaffianEvaluations.lean` |
| Sec. 4.3, Proposition 1 (L1131–1136, repaired): Selberg / Beta-moment hyperpfaffian evaluation | `betaPartitionFn_selberg_eval`, `hyperpfaffianVec_selberg_eval`, `hyperpfaffianVec_selberg_eval_normalized` | `HyperpfaffianEvaluations.lean` |
| Sec. 4.3, Proposition 2 (L1144–1153, repaired): Mehta / standard-normal odd-double-factorial moment hyperpfaffian | `betaPartitionFn_gaussian_eval`, `hyperpfaffianVec_mehta_moments`, `hyperpfaffianVec_mehta_moments_filter` | `HyperpfaffianEvaluations.lean` |
| Sec. 4.3, Proposition 3 (`thm:hermite-eval`, L1158–1165): Hermite polynomial Wronskian Mehta hyperpfaffian | `hermiteℝ_eq_map_hermite`, `isCompleteMonicFamily_hermiteℝ`, `hyperpfaffianVec_hermite_gaussian_eval` | `HyperpfaffianEvaluations.lean` |
| Sec. 4.3, Proposition 4 (`thm:eval`, L1189–1196): Dyson/Gunson circular multinomial hyperpfaffian | `hyperpfaffianVec_circular_dyson_eval`, `hyperpfaffianVec_circular_dyson_eval_filter`, `hyperpfaffianVec_circular_dyson_eval_real`, `hyperpfaffianVec_circular_dyson_eval_int` | `HyperpfaffianEvaluations.lean` |
| Sec. 4.3, Proposition 5 (L1207–1213, repaired): one-point circular hyperpfaffian evaluation | `hyperpfaffianVec_circular_one_point_circle`, `hyperpfaffianVec_circular_one_point_eval`, `hyperpfaffianVec_circular_one_point_eval_filter` | `HyperpfaffianEvaluations.lean` |
| Sec. 4.3, Proposition 6 (L1217–1222, repaired): self-wedge vanishing hyperpfaffian for `2 ≤ M` | `hyperpfaffianVec_monomial_vanishing_shifted`, `hyperpfaffianVec_monomial_vanishing` | `HyperpfaffianEvaluations.lean` |
| Compiling counterexamples to the 7 source discrepancies | `erratum1_monomial_wronskian_counterexample` – `erratum7_pair_correlation_spurious_two_pi_counterexample` | `SourceErrata.lean` |

## Supporting Library Modules

General paper-independent prerequisites verified under standard Lean axioms in `PaperLib/` (together with canonical upstream `TauCeti.haarProb Circle`, `Matrix.blockDiagSkew2`, and `Matrix.upperOnesAlt`):

- `PaperLib/LinearAlgebra/ExteriorPower/Hyperpfaffian.lean`: characteristic-free recursive
  definition `exteriorPower.hyperpfaffian`, divided-power top-integral theorem `(m!) * PF(ω) = topIntegral (ω^m)`.
- `PaperLib/LinearAlgebra/ExteriorPower/HyperpfaffianEquivariance.lean`: agreement with matrix
  Pfaffians (`L = 2`), diagonal and upper-ones evaluations, `det(f)` equivariance over arbitrary
  commutative rings, index-reversal invariance, and decomposable-blade vanishing (`m ≥ 2`).
- `PaperLib/LinearAlgebra/ExteriorPower/HyperpfaffianProjection.lean`: complementary block-split
  projection of `topIntegral` onto suffix quotients and even-degree multinomial expansions.
- `PaperLib/LinearAlgebra/ExteriorPower/Pfaffian/JacobiComplementary.lean`: characteristic-free
  inversion preservation for alternating matrices, Jacobi's complementary minor identity for
  Pfaffians, congruence invariance, and jet-projection reduction.
- `PaperLib/LinearAlgebra/Determinant/ConfluentVandermondeExt.lean`: Hasse-Wronskian gauge
  scaling, exact monomial Hasse-Wronskian formula, and confluent Vandermonde determinant for
  arbitrary complete monic polynomial families.
- `PaperLib/Combinatorics/Enumerative/DysonConstantTerm.lean`: Dyson's constant term theorem
  via Good's Lagrange-interpolation recurrence.
- `PaperLib/Probability/RandomMatrix/GunsonTorusIntegral.lean`: pushforward identification of
  `zeroTwoPiProbMeasure.map Circle.exp` with `TauCeti.haarProb Circle` and Gunson's circular torus
  integral on `(0, 2π]^M` and `Circle^M`.
- `PaperLib/Analysis/SpecialFunctions/SelbergIntegral.lean`: Dixon's interlacing integral and
  Selberg's integral via Anderson's change of variables.
- `PaperLib/Analysis/SpecialFunctions/MehtaIntegral.lean`: Mehta's Gaussian Vandermonde
  integral via rescaled Selberg asymptotics and standard-normal odd-double-factorial moments.
