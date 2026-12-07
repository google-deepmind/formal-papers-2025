# On the Rigidity of the Roots of Power Series with Constrained Coefficients (`arXiv:2505.18317v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jacob Kewarth, *On the Rigidity of the Roots of Power Series with Constrained Coefficients* (`arXiv:2505.18317v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms or conditional conjecture hypotheses.

## Formalization Notes

The notes below record statement discrepancies and minor typographical notes encountered while formalizing `Sigma_Sets.tex` (`arXiv:2505.18317v1`, Jacob Kewarth, *On the Rigidity of the Roots of Power Series with Constrained Coefficients*). Every item below refers to the compiled `arXiv:2505.18317v1` TeX source and is accompanied by a machine-checked counterexample or comparison theorem in `namespace Papers.arxiv_2505_18317`.

---

### 1. Nonemptiness of $\Sigma_S \setminus \mathbb{R}$ in Definition 1.2 and $\rho_{\mathrm{out}}(S) \le \rho_{\mathrm{inn}}(S)$ (`Sigma_Sets.tex`, lines 93–101)

- **Source statement (`arXiv:2505.18317v1`, lines 93–101)**: For any nonempty normalized finite set $S \subseteq \mathbb{R}$, defines $\rho_{\mathrm{out}}(S) = \sup \{ R > 0 \mid (\Sigma_S \setminus \mathbb{R}) \subseteq A_R \}$ and remarks that $\rho_{\mathrm{out}}(S) \le \rho_{\mathrm{inn}}(S)$.
- **Note**: The singleton $S = \{1\}$ is a nonempty normalized finite set of real numbers, but every nonzero-leading series with coefficients in $\{1\}$ equals $(1 - z)^{-1}$ and has no roots in $\mathbb{D}$. Consequently $\Sigma_{\{1\}} = \emptyset$, so $\{ R > 0 \mid (\Sigma_{\{1\}} \setminus \mathbb{R}) \subseteq A_R \} = (0, \infty)$ is unbounded above.
- **Formalization & counterexample (`Papers/arxiv-2505.18317/Defs.lean`)**:
  - Counterexamples: `sigmaSet_image_ofReal_singleton_one` and `not_bddAbove_outerRadius_set_singleton_one`.
  - Amended theorems: `outerRadius_le_innerRadius_of_nonempty` (assuming $(\Sigma_S \setminus \mathbb{R}) \neq \emptyset$) and `outerRadius_le_innerRadius` (assuming `IsNormalizedCoeffSet S` and `IsSymmetricCoeffSet S`, under which `(1 + i) / 2 ∈ \Sigma_S \setminus \mathbb{R}` via `half_one_add_I_mem_unitSigmaSet_sdiff_real`).

---

### 2. Normalization Hypothesis in Theorem 3.9 (Section 3.1, `Sigma_Sets.tex`, lines 86–89 and 404–408)

- **Source statement (`arXiv:2505.18317v1`, lines 86–89, 404–408)**: States that for any symmetric nonempty finite set $S \subseteq \mathbb{R}$ with total gap $1$ and $M = \max_{s \in S} |s|$, the annulus $\{ z \in \mathbb{C} \mid M^{-1/2} \le |z| < 1 \}$ is contained in $\Sigma_S$ (and $\Sigma_S^1$) and $\rho_{\mathrm{inn}}(S) \le M^{-1/2}$. The proof begins "Without loss of generality assume $S$ is normalized".
- **Note**: Rescaling $S$ to its normalization preserves $\Sigma_S$ and $\mathrm{totalGap}(S)$ but changes $M = \max_{s \in S} |s|$ (and leaves $\Sigma_S^1 = \emptyset$ when $1 \notin S$). For $S = \{-10, 0, 10\}$, $\mathrm{totalGap}(S) = 1$ and $M = 10$, yet $\Sigma_S = \Sigma_{\{-1,0,1\}} \subseteq \{ |z| \ge 1/2 \}$, so $z = 2/5$ satisfies $10^{-1/2} \le |z| < 1$ while $2/5 \notin \Sigma_S$.
- **Formalization & counterexample (`Papers/arxiv-2505.18317/Recursion.lean`)**:
  - Counterexample: `counterexample_thm39_unnormalized`.
  - Amended theorems: `annulus_inv_sqrt_subset_unitSigmaSet`, `annulus_inv_sqrt_subset_sigmaSet`, and `innerRadius_le_inv_sqrt` (adding `IsNormalizedCoeffSet S`).

---

### 3. Pairwise Distinctness and $k \ge 1$ in Theorem 4.1 (Section 4.1, `Sigma_Sets.tex`, lines 106–111 and 500–508)

- **Source statement (`arXiv:2505.18317v1`, lines 500–508)**: States $\prod_{j=1}^k (|\lambda_j|^{-1} - 1) \le \sup_j |p_j|$ for "any roots $\lambda_1, \dots, \lambda_k \in \mathbb{D}$" of $P(z) = 1 + \sum_{j=1}^\infty p_j z^j$, and concludes that $P$ cannot have $k$ roots strictly inside $(M^{1/k} + 1)^{-1} \mathbb{D}$.
- **Note**: The inductive division proof divides by $(1 - z/\lambda_j)$ at each step, which requires $\lambda_1, \dots, \lambda_k$ to be pairwise distinct (or counted with multiplicity), and the strict root-depth obstruction requires $k \ge 1$. Repeating a simple root violates the inequality: for $S = \{-3, 0, 1\}$, $P(z) = 1 - 3z$ vanishes at $\lambda_1 = \lambda_2 = 1/3$, giving $(3 - 1)(3 - 1) = 4 > 3$.
- **Formalization & counterexample (`Papers/arxiv-2505.18317/DepthProd.lean`)**:
  - Counterexample: `counterexample_thm41_repeated_root`.
  - Amended theorems: `prod_inv_norm_sub_one_le_div_norm_lead`, `prod_inv_norm_sub_one_le_sup`, `prod_inv_norm_sub_one_le_maxAbsCoeff` (assuming `Function.Injective lam`), and `not_forall_norm_lt_of_tsum_eq_zero` (with `1 ≤ k` and `Function.Injective lam`).

---

### 4. Normalization Hypothesis in Corollary 4.2 (`Sigma_Sets.tex`, lines 529–531)

- **Source statement (`arXiv:2505.18317v1`, lines 529–531)**: States that if $S$ is a symmetric nonempty finite set of real numbers and $M = \max(S)$, then $\rho_{\mathrm{out}}(S) \ge (\sqrt{M} + 1)^{-1}$.
- **Note**: Without normalization (which is assumed in the preceding paragraph on line 526), $M = \max(S)$ scales while $\Sigma_S$ is scale-invariant. For $S = \{-1/100, 1/100\}$, $M = 1/100$ gives $(\sqrt{M} + 1)^{-1} = 10/11$, whereas $(1 + i)/2 \in \Sigma_S \setminus \mathbb{R}$ has modulus $\sqrt{2}/2 < 10/11$.
- **Formalization & counterexample (`Papers/arxiv-2505.18317/DepthProd.lean`)**:
  - Counterexample: `counterexample_cor42_unnormalized`.
  - Amended theorems: `inv_sqrt_coeffRatioMax_add_one_le_outerRadius` (scale-invariant ratio formulation) and `inv_sqrt_maxAbsCoeff_add_one_le_outerRadius` (under `IsNormalizedCoeffSet S` and `IsSymmetricCoeffSet S`).

---

### 5. Multiplicity in Lemma 4.3(1) and Positive-Sign Convergence in Lemma 4.3(3) (`Sigma_Sets.tex`, lines 536–545)

- **Source statement (`arXiv:2505.18317v1`, lines 536–545)**:
  1. Part (1) assumes $P$ has "two roots $\lambda_1, \lambda_2$ with $|\lambda_j| = (\sqrt{M}+1)^{-1}$ and such that $\lambda_1 = \overline{\lambda_2}$" with $\mathrm{Re}\,\lambda_1 \ge 0$, and concludes $\lambda_1 = \lambda_2 = (\sqrt{M}+1)^{-1}$ and $P(z) = \pm(1 - (2\sqrt{M}+1)z + \sum_{j=2}^\infty M z^j)$.
  2. Part (3) assumes each $P_n$ has two distinct roots $\lambda_{n,1} \neq \lambda_{n,2}$ with $|\lambda_{n,j}| \to (\sqrt{M}+1)^{-1}$ and concludes that eventually $P_n$ starts with $\pm(1, -(2\sqrt{M}+1))$.
- **Note**:
  1. In Part (1), when $\lambda_1 = \lambda_2 \in \mathbb{R}$, $\lambda_1 = \overline{\lambda_2}$ holds automatically even for a simple real root, which need not force extremal coefficients: for $S = \{-4, -3, -1, 0, 1, 3, 4\}$ ($M = 4$), $P(z) = 1 - 3z$ vanishes at $\lambda_1 = \lambda_2 = 1/3 = (\sqrt{4}+1)^{-1}$ with $p_1 = -3 \neq -5$. Either $\lambda_1 \neq \lambda_2$ (a non-real conjugate pair) or $P'(\lambda_1) = 0$ (a double root) is needed.
  2. In Part (3), $|\lambda_{n,j}| \to (\sqrt{M}+1)^{-1}$ allows two distinct real roots converging to $-(\sqrt{M}+1)^{-1}$, which flips the sign of $p_1$: for $S = \{-9, -7, -1, 0, 1, 7, 9\}$ ($M = 9$), $P_n(z) = (1 + 4z)^2/(1 + z) - 9 z^{2n+6}$ has coefficients in $S$, two distinct real roots converging to $-1/4$, $p_{n,0} = 1$, and $p_{n,1} = +7 \neq -7$. In Theorem 4.4 (Section 4.1), Part (3) is applied only after first-quadrant reduction to conjugate non-real pairs with $\mathrm{Re}\,\lambda_n \ge 0$, so Theorem 4.4 holds as stated.
- **Formalization & counterexamples (`Papers/arxiv-2505.18317/DepthOuter.lean`)**:
  - Counterexamples: `counterexample_lemma43_part1_simple_root` and `counterexample_lemma43_part3_negative_real`.
  - Amended lemmas: `lemma43_part1` (with `lam₁ ≠ lam₂ ∨ deriv P lam₁ = 0`), `lemma43_part3` (with convergence to `((Real.sqrt M + 1)⁻¹ : ℂ)`), and `lemma43_part3_conj` (conjugate-pair specialization for `0 ≤ (lam n).re` and `(lam n).im ≠ 0`).

---

### 6. Minor Typographical Note in Corollary 4.7 (`Sigma_Sets.tex`, lines 686–691)

- **Source statement (`arXiv:2505.18317v1`, line 689)**: Writes $\rho_\theta(S) \ge (\cos\theta + \sqrt{\cos\theta + M + 1})^{-1}$ for $\theta \in (0, \pi/2]$.
- **Note**: Solving the quadratic $r^2 - 2 r \cos\theta - 1 = M$ from Definition 4.5 yields the sharp bound $(\cos\theta + \sqrt{\cos^2\theta + M + 1})^{-1}$. Because $0 \le \cos\theta \le 1$ on $(0, \pi/2]$, $\cos^2\theta \le \cos\theta$, so the printed bound is a valid (slightly weaker) consequence of the sharp bound. Both bounds are proved in `Papers/arxiv-2505.18317/DepthAngle.lean` as `inv_cos_add_sqrt_sq_le_angleRadius` and `inv_cos_add_sqrt_le_angleRadius`.

---

### 7. Normalization, Integrality, and Symmetry Hypotheses in Propositions 5.2, 5.4 and Corollary 5.3 (`Sigma_Sets.tex`, lines 761–830)

- **Source statements (`arXiv:2505.18317v1`, lines 761–830)**:
  1. Proposition 5.2 states that for a symmetric nonempty finite set $S \subseteq \mathbb{R}$ with $\mathrm{totalGap}(S) \ge 3$, $\Sigma_S \cap \mathbb{R}_+$ and $\Sigma_S^1 \cap \mathbb{R}_+$ are disconnected because $1/M$ and $1/(M+1)$ lie in different components.
  2. Corollary 5.3 states that for a normalized nonempty finite set $S \subseteq \mathbb{R}$ with $\mathrm{totalGap}(S) \ge 3$, $\Sigma_S$ is disconnected.
  3. Proposition 5.4 states that for a normalized finite set of integers $S$ containing $0$ with $\mathrm{totalGap}(S) \in \{1, 2\}$, $\Sigma_S^1$ is connected and locally connected.
- **Note**: Section 5 opens by restricting attention to symmetric normalized finite sets of integers containing $0$ (Theorem 5.1, line 724), and the proofs of Propositions 5.2–5.4 implicitly rely on those standing hypotheses:
  1. Without normalization ($S = \{-8, -2, 2, 8\}$), neither $1/8$ nor $1/9$ belongs to $\Sigma_S$ and $\Sigma_S^1 = \emptyset$; without integrality ($S = \{0, \pm 1\} \cup \{k/2 \mid 8 \le |k| \le 24\}$), $\mathrm{totalGap}(S) = 3$ while $[1/13, 1) \subseteq \Sigma_S^1$, so $\Sigma_S \cap \mathbb{R}_+$ and $\Sigma_S^1 \cap \mathbb{R}_+$ are connected.
  2. Without symmetry in Corollary 5.3, $S_1 = \{-2, 1\}$ violates $(\sqrt{M}+1)^{-1} \ge M^{-1}$, and $S_2 = \{-4, -3, -2, -1, 0, 1, 4\}$ has $\mathrm{totalGap}(S_2) = 3$ while $[1/5, 1) \subseteq \Sigma_{S_2}^1$.
  3. Without symmetry in Proposition 5.4, the proof's step $2S \subseteq S - S$ fails: for $S = \{-10, -8, -6, -4, -2, -1, 0, 1\}$, $\mathrm{totalGap}(S) = 2$, $1/10, 1/2 \in \Sigma_S^1$, and no $z$ with $|z| = 2/19$ lies in $\Sigma_S^1$, so $\Sigma_S^1$ is disconnected.
- **Formalization & counterexamples (`Papers/arxiv-2505.18317/Connectedness.lean`)**:
  - Counterexamples: `counterexample_prop52_unnormalized`, `counterexample_prop52_nonint`, `counterexample_cor53_asymmetric`, and `counterexample_prop54_asymmetric`.
  - Amended statements: `exists_not_mem_sigmaSet_Ioo_inv`, `not_isPreconnected_sigmaSet_inter_pos_real`, `not_isPreconnected_unitSigmaSet_inter_pos_real`, `not_isPreconnected_sigmaSet_of_three_le_totalGap`, `not_isPreconnected_unitSigmaSet_of_three_le_totalGap`, `isConnected_unitSigmaSet_of_totalGap_le_two`, and `locallyConnectedSpace_unitSigmaSet_of_totalGap_le_two`. Both main theorems of Section 5 (Theorem 5.1 `sigmaSet_connectedness_criterion` and Theorem 5.5 `unitSigmaSet_connectedness_dichotomy`) already state all required hypotheses explicitly in the source and hold verbatim.

---

### 8. Symmetry Hypothesis in Proposition 6.1 and Theorem 6.3, and Spike Box Sign Convention in Section 6.1 (`Sigma_Sets.tex`, lines 140–142, 901–903, 975–978, 1097)

- **Source statements (`arXiv:2505.18317v1`, lines 140–142, 901–903, 975–978, 1097)**:
  1. Proposition 6.1 (lines 901–903) states that if $S$ and $T$ are finite nonempty normalized sets of real numbers with $\Sigma_S = \Sigma_T$, then $\max S = \max T$.
  2. Theorem 6.3 (Section 6, lines 975–978, together with its restatement in Section 1 on lines 140–142) states that if $S$ and $T$ are finite nonempty normalized sets of integers with $\Sigma_S = \Sigma_T$ and $k \in S$, then $\{k-1, k, k+1\} \cap T \neq \emptyset$.
  3. Section 6.1 (line 1097) writes the angular coordinate of the $k$-th spike box as $(-k - E_2)/(2r) \le \cos\theta \le (-k + E_2)/(2r)$.
- **Discrepancy / Note**:
  1. Since $\Sigma_{-S} = \Sigma_S$, asymmetric normalized sets $S$ and $T = -S$ share the same root set without sharing $\max S$ or unit-distance membership: $S = \{-2, -1, 1\}$ and $T = \{-1, 1, 2\}$ satisfy $\Sigma_S = \Sigma_T$ with $\max S = 1 \neq 2 = \max T$, and $S = \{-5, -1, 1\}$ and $T = \{-1, 1, 5\}$ satisfy $\Sigma_S = \Sigma_T$ and $-5 \in S$ while $\{-6, -5, -4\} \cap T = \emptyset$. Symmetry ($S = -S, T = -T$) is stated as Section 6's standing convention in the opening prose (line 899), assumed explicitly in Proposition 6.1's proof (line 906), and used implicitly in Theorem 6.3's proof (lines 981 and 986).
  2. In Section 6.1, setting $p_0 = 1$ and $p_1 = -k$ places the quadratic root `earlyQuadRoot M k` in the first quadrant ($\cos\theta \approx +k/(2r)$), whereas $p_1 = +k$ gives `-earlyQuadRoot M k` in the second quadrant, matching the $-k$ numerator written on line 1097.
- **Formalization & counterexamples (`Papers/arxiv-2505.18317/Rigidity.lean`)**:
  - Counterexamples: `counterexample_prop61_asymmetric` and `counterexample_thm63_asymmetric`.
  - Amended statements and spike box theorems: `maxAbsCoeff_eq_of_sigmaSet_eq`, `sSup_eq_of_sigmaSet_eq`, `quasi_rigidity` (assuming `IsSymmetricCoeffSet S` and `IsSymmetricCoeffSet T`), `earlyQuadRoot_mem_nthSpike`, `nthSpikeBox`, `cos_angle_bounds_of_tsum_unit_eq_zero`, and `neg_earlyQuadRoot_mem_nthSpikeBox`.

## Source & Attribution

- **Title**: *On the Rigidity of the Roots of Power Series with Constrained Coefficients*
- **Author(s)**: Jacob Kewarth
- **Copyright**: Copyright © 2025 Jacob Kewarth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.18317 (`arXiv:2505.18317v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a bounded coefficient alphabet $S \subseteq \mathbb{C}$, let $\Sigma_S \subseteq \mathbb{D}$ denote the set of roots in the open unit disc of power series $\sum_{j=0}^\infty p_j z^j$ with $p_j \in S$ and $p_0 \neq 0$, let $\Sigma_S^1$ restrict to unit leading coefficient $p_0 = 1$, and let $\Sigma_S^{(\mathrm{fin})}$ restrict to polynomials. Every definition, lemma, proposition, theorem, and corollary in `Sigma_Sets.tex` (`arXiv:2505.18317v1`) is formalized under standard Lean axioms:

1. **Foundations and shared carriers (`ConstrainedPowerSeries`)**: The general complex-alphabet root loci `sigmaSet`, `unitSigmaSet`, and `polySigmaSet`, normal-family compactness, Hurwitz's closure identity $\Sigma_S = \mathbb{D} \cap \overline{\Sigma_S^{(\mathrm{fin})}}$, Bousch's ternary annulus $\{2^{-1/2} \le |z| < 1\} \subseteq \Sigma_{\{-1,0,1\}}^1$, and Nakajima's graph criterion for local connectedness and connectedness of $\Sigma_S^1$ are developed in `PaperLib/Analysis/Complex/ConstrainedSeries/Basic.lean` and `PaperLib/Analysis/Complex/ConstrainedSeries/Connectedness.lean`.
2. **Coefficient sets, radii, and Cauchy bounds (Sections 1–2)**: Symmetry (`IsSymmetricCoeffSet`), normalization (`IsNormalizedCoeffSet`, `IsNormalizationOf`), relative and total gaps (`relativeGap`, `totalGap`), integer alphabets (`IsIntCoeffSet`), the inner, outer, and angular radii (`innerRadius`, `outerRadius`, `angleRadius`), `outerRadius_le_innerRadius`, and the Cauchy outer annulus containment `sigmaSet_subset_annulus_coeffRatioMax` with opposite-sign sharpness (`inv_coeffRatioMax_add_one_mem_sigmaSet_of_opposite_sign`).
3. **1-step and 2-step recursive criteria (Section 3)**: The 1-step recursion (`oneStepSeq`, `one_div_mem_sigmaSet_iff_exists_isBounded_oneStepSeq`), 1-step escape threshold (`oneStepThreshold`) and boundary-equality forcing, real root intervals $[(M+1)^{-1}, 1) \subseteq \Sigma_S^1$ for total gap at most $2$ (`real_Ico_subset_unitSigmaSet_of_totalGap_le_two`), the 2-step recursion for non-real roots of real power series (`twoStepSeq`, `polar_mem_sigmaSet_ofReal_iff_exists_isBounded_twoStepSeq`), the complex annulus $\{M^{-1/2} \le |z| < 1\} \subseteq \Sigma_S^1$ and bound $\rho_{\mathrm{inn}}(S) \le M^{-1/2}$ for total gap $1$ (`annulus_inv_sqrt_subset_unitSigmaSet`, `innerRadius_le_inv_sqrt`), and the polynomial 1-step root criterion (`polynomial_eval_inv_eq_zero_iff_oneStepSeq_eq_zero`).
4. **Depth of complex roots and angular bounds (Section 4)**: The root product inequality $\prod_{i=1}^k (|\lambda_i|^{-1} - 1) \le M / |p_0|$ (`prod_inv_norm_sub_one_le_div_norm_lead`), the lower bound $(\sqrt{M}+1)^{-1} \le \rho_{\mathrm{out}}(S)$ (`inv_sqrt_maxAbsCoeff_add_one_le_outerRadius`), the three-part extremal rigidity analysis at $(\sqrt{M}+1)^{-1}$ (`lemma43_part1`, `lemma43_part2`, `lemma43_part3`), the strict outer-radius bounds $(\sqrt{M}+1)^{-1} < \rho_{\mathrm{out}}(S) \le (M+k)^{-1/2}$ (`not_tendsto_norm_sigmaSet_sdiff_real`, `inv_sqrt_maxAbsCoeff_add_one_lt_outerRadius`, `outerRadius_le_inv_sqrt_add`), and the angled escape threshold (`angledEscapeThreshold`) with both the sharp $\cos^2\theta$ and printed $\cos\theta$ lower bounds on `angleRadius S θ`.
5. **Connectedness dichotomy (Section 5)**: Positive-real trace disconnectedness and global disconnectedness when $\mathrm{totalGap}(S) \ge 3$ (`not_isPreconnected_sigmaSet_inter_pos_real`, `not_isPreconnected_sigmaSet_of_three_le_totalGap`), Nakajima graph connectedness and local/global connectedness of $\Sigma_S^1$ when $\mathrm{totalGap}(S) \in \{1, 2\}$ (`isConnected_unitSigmaSet_of_totalGap_le_two`, `locallyConnectedSpace_unitSigmaSet_of_totalGap_le_two`, `unitSigmaSet_connectedness_dichotomy`), the annulus $\{(\sqrt{M/2}+1)^{-1} \le |z| < 1\} \subseteq \Sigma_S^1$ and identity $\Sigma_S^1 = \Sigma_S$ for $M \ge 40$ (`annulus_inv_sqrt_half_subset_unitSigmaSet`, `unitSigmaSet_eq_sigmaSet_of_totalGap_le_two`), and the main connectedness criterion (`sigmaSet_connectedness_criterion`).
6. **Rigidity and spikes (Section 6)**: Rigidity of $\max S$ (`maxAbsCoeff_eq_of_sigmaSet_eq`, `sSup_eq_of_sigmaSet_eq`), early coefficient rigidity for $1 < k < 2\sqrt{\max S} + 1$ (`early_rigidity`), quasi-rigidity $k \in S \implies \{k-1, k, k+1\} \cap T \neq \emptyset$ (`quasi_rigidity`), isolated-gap rigidity (`isolated_gap_rigidity`), and the spike components and coordinate boxes of Section 6.1 (`nthSpike`, `nthSpikeBox`, `cos_angle_bounds_of_tsum_unit_eq_zero`, `coeff_one_bounds_of_tsum_unit_eq_zero`).

Statement discrepancies identified during formalization (such as omitted symmetry, normalization, integrality, or distinct-root hypotheses) are documented with machine-checked counterexamples in `## Formalization Notes`.

## Module Map

All paper-specific declarations reside in `namespace Papers.arxiv_2505_18317` and are re-exported by `Papers/arxiv-2505.18317.lean`:

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2505.18317/CoeffSet.lean` | Symmetry, normalization, extrema, gaps, integer alphabets, Cauchy polynomial annulus, polynomial 1-step recursion |
| `Papers/arxiv-2505.18317/Defs.lean` | Real-alphabet bridges, `innerRadius`, `outerRadius`, `angleRadius`, symmetries, Cauchy outer annulus & sharpness |
| `Papers/arxiv-2505.18317/Recursion.lean` | 1-step and 2-step recursive criteria, escape thresholds, real intervals, total-gap-1 annulus containment |
| `Papers/arxiv-2505.18317/DepthProd.lean` | Disc-root product inequality, 2-step double-root bridge, `(√M + 1)⁻¹ ≤ outerRadius S` |
| `Papers/arxiv-2505.18317/DepthOuter.lean` | Extremal forcing at `(√M + 1)⁻¹`, asymptotic root/coefficient forcing, strict bounds on `outerRadius S` |
| `Papers/arxiv-2505.18317/DepthAngle.lean` | Angled 2-step escape threshold and ray-by-ray lower bounds on `angleRadius S θ` |
| `Papers/arxiv-2505.18317/Connectedness.lean` | Positive-real gap witnesses, Nakajima graph connectedness, connectedness dichotomy for `unitSigmaSet` and `sigmaSet` |
| `Papers/arxiv-2505.18317/Rigidity.lean` | Supremum rigidity, early rigidity, quasi-rigidity, isolated-gap rigidity, spike components and coordinate boxes |
