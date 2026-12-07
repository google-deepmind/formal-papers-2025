# Spectral Gap for the Stochastic Exchange Model (`arXiv:2504.13533v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Spectral Gap for the Stochastic Exchange Model* by Eric A. Carlen,
Gustavo Posta, and Imre Péter Tóth (`arXiv:2504.13533v2`, `SESGv2.tex`).

## Formalization Notes

The notes below record seven localized statement discrepancies identified while formalizing
Eric A. Carlen, Gustavo Posta, and Imre Péter Tóth, *Spectral Gap for the Stochastic Exchange
Model*, `arXiv:2504.13533v2` (`SESGv2.tex`). Each item below is accompanied by a formally
verified Lean 4 counterexample or degeneracy witness on the paper's actual state space and Hilbert
spaces, and by the corresponding amended statement used in the formalization. None of these items
affect the validity of the paper's main uniform spectral gap bounds (Theorems 2.5 and 1.3) or the
Section 7 Gamma density characterization theorem.

---

### 1. Post-collision energy repartition formula (Eq. (1.2), `SESGv2.tex` L180–182)

- **Source statement (`arXiv:2504.13533v2`, L180–182)**:
  Equation (1.2) writes
  $$(\boldsymbol{\eta}^*_{i,j,\alpha})_i = (1-\alpha)\eta_i + \alpha\eta_j, \qquad
    (\boldsymbol{\eta}^*_{i,j,\alpha})_j = \alpha\eta_i + (1-\alpha)\eta_j.$$
- **Note**:
  The surrounding text (L174) describes uniformly repartitioning the total pair energy
  $\eta_i + \eta_j$ as $\alpha(\eta_i + \eta_j)$ and $(1-\alpha)(\eta_i + \eta_j)$, which is
  required for $[f]^{(i,j)} = \mathbb{E}[f \mid \mathcal{F}_{i,j}]$ (L244), the Dirichlet form
  identity (L295), and the two-particle gap $\Delta_{\gamma,2} = 2^{\gamma+1}$ (Lemma 1.2). By
  contrast, the convex-averaging map in Eq. (1.2) does not yield an orthogonal projection and
  produces a strictly smaller quadratic form on $N = 2$, $\gamma = 0$.
- **Formal counterexample**:
  `Papers.arxiv_2504_13533.mixingCollision_counterexample_Delta2` (`ScalingGap.lean`) takes
  $f_0(\eta_0, \eta_1) = (\eta_0 - 1)^2 - \frac{1}{3} \in \mathcal{H}_{2,1}$ with
  $\langle f_0, 1 \rangle = 0$ and $\|f_0\|_2^2 = \frac{4}{45}$, and proves for the literal
  Eq. (1.2) averaging operator $M$ that
  $$2\langle f_0, f_0 - M f_0 \rangle = \tfrac{4}{3}\|f_0\|_2^2 < 2\|f_0\|_2^2, \qquad
    2\int (f_0 - M f_0)^2\,\mathrm{d}\sigma_{2,1} = 2\|f_0\|_2^2 \neq 2\langle f_0, f_0 - M f_0 \rangle.$$
- **Formalization**:
  The uniform energy-repartition map `exchangeCollision` (`Generator.lean`) assigns
  $\alpha(\eta_i + \eta_j)$ to particle $i$ and $(1-\alpha)(\eta_i + \eta_j)$ to particle $j$,
  recovering `[f]^{(i,j)} = E[f | F_{i,j}]` (`coeFn_pairAvgOp_eq_intervalIntegral`), the
  Dirichlet form identity (`dirichletForm_eq_sum_integral`), and Lemma 1.2 (`spectralGap_two`).

---

### 2. Continuous spectrum point `1/N` of `P^{(0)}` (Lemma 3.8, `SESGv2.tex` L781–786)

- **Source statement (`arXiv:2504.13533v2`, L781–786)**:
  Lemma 3.8 states: *"For all $N \ge 3$, the spectrum of $P^{(0)}$ consists
  entirely of eigenvalues. Let $\mu_N$ denote the second largest eigenvalue of $P^{(0)}$ after
  the eigenvalue $1$. Then for $N \ge 3$, $\mu_N = \frac{1}{N} + \frac{2}{N^2}$."*
- **Note**:
  Since the correlation operator $K$ on the infinite-dimensional Hilbert space $\mathcal{K}_N$
  is compact with nonzero eigenvalues $\kappa_n \to 0$ (Theorem 3.3), the
  eigenvalues $(1 - \kappa_n)/N$ of $P^{(0)}$ converge to $1/N$, so $1/N$ belongs to the
  (closed) spectrum $\sigma(P^{(0)})$. However, because $\ker(K) = \{0\}$, the equation
  $P^{(0)} f = \frac{1}{N} f$ has only the trivial solution $f = 0$; hence $1/N$ is in the
  continuous spectrum of $P^{(0)}$ rather than an eigenvalue.
- **Formal counterexample**:
  `Papers.arxiv_2504_13533.one_div_mem_spectrum_not_eigenvalue` (`SpectrumP0.lean`) proves
  for every $N \ge 3$ that
  $$\frac{1}{N} \in \sigma(P^{(0)}) \quad\text{and}\quad
    \forall f \in \mathcal{H}_N,\ P^{(0)} f = \frac{1}{N} f \implies f = 0.$$
- **Formalization**:
  `spectrum_weightedProjOp_zero_eq`, `isEigenvalue_weightedProjOp_zero_iff`,
  `second_largest_eigenvalue_weightedProjOp_zero`, and `inner_weightedProjOp_zero_le`
  (`SpectrumP0.lean`) prove the exact decomposition of $\sigma(P^{(0)})$ into its eigenvalues
  together with the accumulation point $1/N$, confirm that $\mu_N = \frac{1}{N} + \frac{2}{N^2}$
  is indeed the second largest eigenvalue (and largest element of $\sigma(P^{(0)}) \setminus \{1\}$),
  and establish the spectral bound $\langle f, P^{(0)} f \rangle \le \mu_N \|f\|_2^2$ on
  $\{1\}^\perp$.

---

### 3. Closure of the range of `\widetilde{P}^{(\gamma)}` (Lemma 5.1, `SESGv2.tex` L1081–1085)

- **Source statement (`arXiv:2504.13533v2`, L1081–1085)**:
  Lemma 5.1 states that for all $\gamma \in [0, 1]$, the null space of
  $\widetilde{P}^{(\gamma)}$ is $\bigcap_{k=1}^N \ker(P_k)$ and *"the closure of the range of
  $\widetilde{P}^{(\gamma)}$ is the subspace $\mathcal{A}_N$ of $\mathcal{H}_N$ given in
  Definition 3.4."*
- **Note**:
  Definition 3.4 (L702–708) includes the zero-mean condition $\mathbb{E}[f] = 0$
  in $\mathcal{A}_N$. However, $\widetilde{P}^{(\gamma)}(1) = \widetilde{W}^{(\gamma)}$ has
  strictly positive expectation (for all $N \ge 3$ and $\gamma \in [0, 1]$), so
  $\widetilde{P}^{(\gamma)}(1) \in \mathrm{range}(\widetilde{P}^{(\gamma)}) \setminus \mathcal{A}_N$.
  Since $\widetilde{P}^{(\gamma)}$ is self-adjoint,
  $\overline{\mathrm{range}(\widetilde{P}^{(\gamma)})} = (\ker \widetilde{P}^{(\gamma)})^\perp
  = \mathcal{A}_N \oplus \mathbb{R}\cdot 1$.
- **Formal counterexample**:
  `Papers.arxiv_2504_13533.polyWeightedProjOp_constOne_not_mem_additiveSubspace` and
  `closure_range_polyWeightedProjOp_ne_additiveSubspace` (`TrialDecomposition.lean`) prove for
  all $N \ge 3$ and $\gamma \in [0, 1]$ that
  $\widetilde{P}^{(\gamma)}(1) \notin \mathcal{A}_N$ and hence
  $\overline{\mathrm{range}(\widetilde{P}^{(\gamma)})} \neq \mathcal{A}_N$.
- **Formalization**:
  `ker_polyWeightedProjOp_eq_iInf_ker_coordProjOp` and `closure_range_polyWeightedProjOp_eq`
  (`TrialDecomposition.lean`) prove $\ker(\widetilde{P}^{(\gamma)}) = \bigcap_k \ker(P_k)$ and
  $\overline{\mathrm{range}(\widetilde{P}^{(\gamma)})} = \mathcal{A}_N \oplus \mathbb{R}\cdot 1$.
  Since $h = f - p$ lies in $\mathcal{A}_N^\perp \cap \{1\}^\perp = (\mathcal{A}_N \oplus
  \mathbb{R}\cdot 1)^\perp$, the downstream identity $\widetilde{P}^{(\gamma)} h = 0$ holds
  unchanged.

---

### 4. Sign discrepancy in the lower bound for `\widetilde{\mathcal{G}}_{\gamma,N}(h, h)` (Lemma 6.2, `SESGv2.tex` L1479–1490)

- **Source statement (`arXiv:2504.13533v2`, L1479–1490)**:
  Lemma 6.2 writes
  $$\widetilde{\mathcal{G}}_{\gamma,N}(h, h) \ge \|h\|_2^2 \left(1 - \frac{\gamma - 1}{N - 1}\right).$$
- **Note**:
  Equation (4.11) (L1061) establishes the pointwise lower bound
  $\widetilde{W}^{(\gamma)}(\boldsymbol{\eta}) \ge 1 - \frac{1 - \gamma}{N - 1}$ together with
  $\widetilde{W}^{(\gamma)}(\boldsymbol{\eta}) \le 1$. In Eq. (6.8) (L1482) and its
  proof (L1488), $1 - \gamma$ was printed with reversed sign as $\gamma - 1$, yielding
  $1 + \frac{1 - \gamma}{N - 1} > 1$ for $\gamma \in [0, 1)$, which exceeds $\|h\|_2^2 \ge
  \int \widetilde{W}^{(\gamma)} h^2\,\mathrm{d}\sigma_N = \widetilde{\mathcal{G}}_{\gamma,N}(h, h)$
  for every nonzero $h \in \mathcal{A}_N^\perp \cap \{1\}^\perp$.
- **Formal counterexample**:
  `Papers.arxiv_2504_13533.hhbnd_literal_counterexample` (`LargeN.lean`) proves for every
  $N \ge 3$ and $\gamma \in [0, 1)$ that there exists $f \in \mathcal{H}_N$ orthogonal to $1$
  with $h \neq 0$ (constructed from the Vandermonde polynomial
  $(\eta_0 - \eta_1)(\eta_1 - \eta_2)(\eta_2 - \eta_0)$) such that
  $$\widetilde{\mathcal{G}}_{\gamma,N}(h, h) < \|h\|_2^2 \left(1 - \frac{\gamma - 1}{N - 1}\right).$$
- **Formalization**:
  `polyReducedForm_trialH_ge` (`LargeN.lean`) proves the intended inequality
  $$\widetilde{\mathcal{G}}_{\gamma,N}(h, h) \ge \|h\|_2^2 \left(1 - \frac{1 - \gamma}{N - 1}\right).$$
  Because $1 - \frac{1 - \gamma}{N - 1} \ge 1 - \frac{1}{N} - \frac{2}{N^2}$ for all
  $\gamma \in [0, 1]$ and $N \ge 3$, Theorem 2.5 follows without modification.

---

### 5. Direction of the scaling map `S_t` in Section 7 (`SESGv2.tex` L1606–1617)

- **Source statement (`arXiv:2504.13533v2`, L1606–1617)**:
  Line 1607 defines $S_t(\boldsymbol{\eta}) = t^{-1}\boldsymbol{\eta}$ and states that $S_t$
  maps $\mathcal{S}_{N,E}$ onto $\mathcal{S}_{N,tE}$ and that $S_t\#\sigma_{f,N,E} =
  \sigma_{f,N,tE}$ for all $t > 0$ if and only if $f$ is a Gamma density.
- **Note**:
  The map $\boldsymbol{\eta} \mapsto t^{-1}\boldsymbol{\eta}$ carries $\mathcal{S}_{N,E}$ to
  $\mathcal{S}_{N,t^{-1}E}$ rather than $\mathcal{S}_{N,tE}$ (and the proof at L1621 uses
  $F(t\boldsymbol{\eta}) / F(t\boldsymbol{\xi})$, corresponding to multiplication by $t$). For
  any $t \neq 1$, the pushforward of $\sigma_{f,N,E}$ under $\boldsymbol{\eta} \mapsto
  t^{-1}\boldsymbol{\eta}$ is supported on $\mathcal{S}_{N,t^{-1}E}$, which is disjoint from
  $\mathcal{S}_{N,tE}$.
- **Formal counterexample**:
  `Papers.arxiv_2504_13533.literalScaleMap_counterexample` (`GammaCharacterization.lean`)
  evaluates the exponential Gamma density $f(x) = e^{-x}$ (`gammaPDFReal 1 1`) at $E = 1$,
  $t = 2$ and proves for every $N \ge 2$ that
  `((condProductMeasure (gammaPDFReal 1 1) N 1).map (fun η ↦ (2 : ℝ)⁻¹ • η)) ≠ condProductMeasure (gammaPDFReal 1 1) N (2 * 1)`.
- **Formalization**:
  `scale_invariance_iff_gammaPDF` (`GammaCharacterization.lean`) uses the scaling map
  $\boldsymbol{\eta} \mapsto t \cdot \boldsymbol{\eta}$ and proves the exact characterization
  of Gamma densities for all $N \ge 2$ and $E > 0$.

---

### 6. Domain restriction in Lemma 7.2 (`SESGv2.tex` L1640–1647)

- **Source statement (`arXiv:2504.13533v2`, L1640–1642)**:
  Lemma 7.2 states: *"Let $\varphi$ be $C^1$ on $(0, \infty)$ and suppose that
  $\sum_{j=1}^N \varphi(\eta_j)$ is constant on $\mathcal{S}_{N,E}$. Then for some
  $a, b \in \mathbb{R}$, $\varphi(\eta) = a\eta + b$."*
- **Note**:
  1. For a fixed $E > 0$, every point $\boldsymbol{\eta} \in \mathcal{S}_{N,E}$ satisfies
     $\eta_j \in [0, NE]$, so constancy of $\sum_{j=1}^N \varphi(\eta_j)$ on
     $\mathcal{S}_{N,E}$ places no constraint on $\varphi(\eta)$ for $\eta > NE$.
  2. Furthermore, at $N = 2$ (outside the paper's standing assumption $N \ge 3$ from L331),
     any function odd about $E$ satisfies $\varphi(\eta_1) + \varphi(\eta_2) = 0$ on
     $\mathcal{S}_{2,E}$ without being affine even on $(0, 2E)$.
- **Formal counterexamples**:
  - `Papers.arxiv_2504_13533.lemma_Gamma_counterexample_unbounded`
    (`GammaCharacterization.lean`): for all $N \ge 1$ and $E > 0$,
    $\varphi(\eta) = (\max(0, \eta - NE))^2$ is $C^1$ on $(0, \infty)$, satisfies
    $\sum_{j=1}^N \varphi(\eta_j) = 0$ on $\mathcal{S}_{N,E}$, and is not affine on
    $(0, \infty)$.
  - `Papers.arxiv_2504_13533.lemma_Gamma_counterexample_two` (`GammaCharacterization.lean`):
    for $N = 2$ and $E > 0$, $\varphi(\eta) = (\eta - E)^3$ is $C^1$ on $(0, \infty)$,
    satisfies $\varphi(\eta_0) + \varphi(\eta_1) = 0$ on $\mathcal{S}_{2,E}$, and is not affine
    on $(0, 2E)$.
- **Formalization**:
  `affine_of_sum_const_on_energySimplex` (and its continuous generalization
  `affine_of_sum_const_on_energySimplex_continuous`, `GammaCharacterization.lean`) proves that
  for $N \ge 3$ and $E > 0$, constancy of $\sum_{j=1}^N \varphi(\eta_j)$ on the open simplex
  $\mathcal{S}_{N,E} \cap (0, \infty)^N$ implies $\varphi(\eta) = a\eta + b$ for all
  $\eta \in (0, NE)$. In `scale_invariance_iff_gammaPDF`, differentiating the scaling identity
  at every $t > 0$ yields constancy on $\mathcal{S}_{N,tE}$ for all $t > 0$, hence affineness
  on all of $(0, \infty)$ (and a direct midpoint argument covers $N = 2$ as well).

---

### 7. Non-degeneracy condition `N ≥ 2` in spectral gap scaling (Lemma 1.1, `SESGv2.tex` L281–285)

- **Source statement (`arXiv:2504.13533v2`, L281–285)**:
  Lemma 1.1 states: *"For all $N > 0$, $\gamma \in [0, 1]$, and $E, E' > 0$,
  $\Delta_{\gamma,N,E} = \left(\frac{E}{E'}\right)^\gamma \Delta_{\gamma,N,E'}$."*
- **Note**:
  For $N = 1$, $\binom{1}{2} = 0$, so the jump-rate normalization $N\binom{N}{2}^{-1}$ in
  Eqs. (1.3), (1.6), and (1.10) divides by zero, the pair sum over $i < j$ is empty, and the
  state space $\mathcal{S}_{1,E} = \{(E)\}$ is a singleton. Consequently, every function in
  $\mathcal{H}_{1,E} = L^2(\mathcal{S}_{1,E}, \sigma_{1,E})$ is a.e. constant, so the
  spectral gap candidate set
  $\{f \in \mathcal{H}_{1,E} : \|f\|_2 = 1,\, \langle f, 1 \rangle = 0\}$ in Eq. (1.8) is
  empty and the generator and spectral gap are degenerate for $N = 1$.
- **Formal witness**:
  `Papers.arxiv_2504_13533.spectralGap_one_degenerate` (`ScalingGap.lean`) proves for every
  $E > 0$ that $\binom{1}{2} = 0$, the pair index filter $\{(i, j) : i < j\}$ on `Fin 1` is
  empty, $\mathcal{S}_{1,E} = \{(E)\}$, every $f \in \mathcal{H}_{1,E}$ orthogonal to $1$
  vanishes, and $\{f \in \mathcal{H}_{1,E} : \|f\|_2 = 1,\, \langle f, 1 \rangle = 0\} = \emptyset$.
- **Formalization**:
  `kacGenerator`, `dirichletForm` (`Generator.lean`), `spectralGap`, and
  `spectralGap_scaling` (`ScalingGap.lean`) explicitly require $N \ge 2$ (`hN : 2 ≤ N`).

## Source & Attribution

- **Title**: *Spectral Gap for the Stochastic Exchange Model*
- **Author(s)**: Eric A. Carlen, Gustavo Posta, Imre Péter Tóth
- **Copyright**: Copyright © 2025 Eric A. Carlen, Gustavo Posta, Imre Péter Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13533 (`arXiv:2504.13533v2`); DOI: https://doi.org/10.1016/j.spa.2025.104769; *Stochastic Processes and their Applications* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2504.13533v2`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Status

Every definition, lemma, theorem, and remark across Sections 1–7 of `arXiv:2504.13533v2`
(`SESGv2.tex`) is formalized inside `namespace Papers.arxiv_2504_13533` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no
additional axioms.

Seven localized statement discrepancies in `arXiv:2504.13533v2` (a convex-averaging typo in
Eq. (1.2), the `N ≥ 2` non-degeneracy requirement in Lemma 1.1, `1/N` lying in the continuous
spectrum rather than the point spectrum of `P^{(0)}` in Lemma 3.8, `1` lying in
`closure(range(P̃^{(γ)}))` in Lemma 5.1, a sign typo in Lemma 6.2, `t⁻¹` vs `t` in the
Section 7 scaling map `S_t`, and the `(0, NE)` domain restriction in Lemma 7.2) are repaired in
the main formalization and accompanied by formal Lean counterexamples or degeneracy witnesses in
`## Formalization Notes`. None of these affect the main uniform spectral gap theorems
(Theorems 2.5 and 1.3) or the Section 7 Gamma density characterization theorem, all of which are
proved unconditionally under standard Lean axioms.

## Module Overview

All modules live under `Papers/arxiv_2504_13533/`:

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Simplex.lean` | Sections 1–3 | Energy simplex `S_{N,E}`, uniform measure `σ_{N,E}`, `EnergySpace`, `scaleOp`, Beta marginal `ν_N`, `MarginalSpace`, `coordEmbed`, `coordProjOp` (`P_k`) |
| `Slice.lean` | Sections 2–3 | Slice map `T_N` (Eq. (3.1)), measure preservation `T_N#(ν_N ⊗ σ_{N-1}) = σ_N`, slice averaging `sliceAvgOp`, one- and two-coordinate conditional expectations |
| `Generator.lean` | Section 1 | Uniform binary exchange `exchangeCollision`, pair-averaging `[f]^{(i,j)}`, Kac generator `L_{γ,N,E}`, Dirichlet form `E_{γ,N,E}`, Dirichlet form scaling (Eq. (1.10)) |
| `ScalingGap.lean` | Section 1 | Spectral gap `Δ_{γ,N,E}`, Lemma 1.1 (with `N = 1` degeneracy witness), Lemma 1.2, and Eq. (1.2) counterexample |
| `ReducedForm.lean` | Sections 2 & 4 | Weights `w_N^{(γ)}`, `W^{(γ)}`, `P^{(γ)}`, reduced form `G_{γ,N}` & gap `Γ_{γ,N}`, Lemmas 4.2, 4.4, 4.5, polynomial form `G̃_{γ,N}`, Remark 4.6 |
| `Induction.lean` | Section 2 | Conditional Dirichlet form (Eqs. (2.1), (2.3), (2.4)), Theorem 2.3, inductive inequality (Eq. (2.11)) |
| `CorrelationOp.lean` | Section 3 | Correlation operator `K` (Definition 3.2), orthogonal polynomial `HilbertBasis` `{ϕ_n}`, Theorem 3.3, Lemma 3.9 |
| `Chaoticity.lean` | Section 3 | Additive subspace `A_N` (Definition 3.4), Lemma 3.5, Theorem 3.6, Remark 3.7 (`sumOpEquiv`, closedness of `A_N`) |
| `SpectrumP0.lean` | Section 3 | Exact spectrum of `P^{(0)}`, second largest eigenvalue `μ_N = 1/N + 2/N^2` (Lemma 3.8), and `1/N` continuous-spectrum counterexample |
| `SmallN.lean` | Sections 2 & 4 | Theorem 4.1, Theorem 4.3, Lemma 2.6, infinite-product positivity helpers |
| `TrialDecomposition.lean` | Section 5 | Lemma 5.1 (repaired + counterexample), Definition 5.2 (`f = s + g + h`), Lemmas 5.3, 5.4, 5.5, 5.6 |
| `LargeN.lean` | Sections 1, 2 & 6 | Lemma 6.1, Lemma 6.2 (repaired + counterexample), Lemmas 6.3, 6.4, Theorem 2.5, Theorem 1.3 |
| `GammaCharacterization.lean` | Section 7 | Conditioned product measures `σ_{f,N,E}`, exact disintegration, scaling map counterexample, Lemma 7.2 (repaired + counterexamples), Gamma density characterization theorem |

## Theorem & Definition Correspondence (`SESGv2.tex`)

All declarations below are inside `namespace Papers.arxiv_2504_13533`:

- **Section 1 (Introduction)**:
  - State space `S_{N,E}`, measure `σ_{N,E}`, `H_{N,E}` → `energySimplex`, `uniformSimplexMeasure`, `EnergySpace` (`Simplex.lean`)
  - Collision, generator `L_{γ,N,E}`, Dirichlet form `E_{γ,N,E}`, gap `Δ_{γ,N,E}` → `exchangeCollision`, `pairAvgOp`, `kacGenerator`, `dirichletForm` (`Generator.lean`), `spectralGap` (`ScalingGap.lean`)
  - Lemma 1.1 (Eq. (1.9)) → `spectralGap_scaling`, `spectralGap_one_degenerate` (`ScalingGap.lean`)
  - Lemma 1.2 (Eq. (1.11)) → `kacGenerator_two`, `spectralGap_two` (`ScalingGap.lean`)
  - Theorem 1.3 (Eq. (1.12)) → `spectralGap_uniform_lower_bound`, `spectralGap_uniform_lower_bound_of_energy`, `spectralGap_half_uniform_lower_bound` (`LargeN.lean`)
- **Section 2 (The induction)**:
  - Marginal (Eq. (2.2)) → `marginalMeasure`, `map_coordProj_uniformSimplexMeasure`, `integral_pow_marginalMeasure_le_factorial` (`Simplex.lean`)
  - Definition 2.1 → `coordProjOp` (`Simplex.lean`)
  - Conditional form (Eqs. (2.1), (2.3), (2.4)) → `condDirichletForm`, `dirichletForm_eq_avg_condDirichletForm`, `condDirichletForm_eq_slice` (`Induction.lean`)
  - Definition 2.2 (Eqs. (2.7), (2.8)) → `sliceWeight`, `reducedForm` (`ReducedForm.lean`)
  - Theorem 2.3 (Eq. (2.9)) → `dirichletForm_ge_reducedForm` (`Induction.lean`)
  - Definition 2.4 (Eq. (2.10)) and Eq. (2.11) → `reducedGap` (`ReducedForm.lean`), `spectralGap_inductive_step` (`Induction.lean`)
  - Theorem 2.5 (Eq. (2.14)) → `reducedGap_uniform_lower_bound`, `reducedGap_uniform_lower_bound_univ` (`LargeN.lean`)
  - Lemma 2.6 (Eq. (2.15)) → `spectralGap_poly_lower_bound`, `spectralGap_poly_lower_bound_explicit` (`SmallN.lean`)
- **Section 3 (Chaoticity bounds)**:
  - Definition 3.1 → `MarginalSpace` (`Simplex.lean`)
  - Map (Eq. (3.1)) → `sliceMap`, `measurePreserving_sliceMap` (`Slice.lean`)
  - Definition 3.2 (Eqs. (3.2), (3.3)) → `corrOp`, `coordProjOp_coordEmbed_ne`, `coeFn_corrOp_eq_integral` (`CorrelationOp.lean`)
  - Theorem 3.3 (Eqs. (3.6), (3.7), (3.8)) → `orthoPolyBasis`, `corrEigenval`, `corrOp_orthoPoly`, `abs_corrEigenval_antitone`, `corrEigenval_zero`/`one`/`two`, `orthoPoly_zero`, `coeFn_orthoPoly_one` (`CorrelationOp.lean`)
  - Definition 3.4 (Eq. (3.9)) → `additiveSubspace` (`Chaoticity.lean`)
  - Lemma 3.5 (Eq. (3.11)) → `exists_canonical_rep`, `exists_canonical_rep_integral` (`Chaoticity.lean`)
  - Theorem 3.6 (Eq. (3.12)) → `chaoticity_bounds` (`Chaoticity.lean`)
  - Remark 3.7 → `canonicalCoeffSpace`, `sumOp`, `sumOpEquiv`, `isClosed_additiveSubspace` (`Chaoticity.lean`)
  - Lemma 3.8 (Eq. (3.13)) → `muN`, `spectrum_weightedProjOp_zero_eq`, `second_largest_eigenvalue_weightedProjOp_zero`, `inner_weightedProjOp_zero_le`, `one_div_mem_spectrum_not_eigenvalue` (`SpectrumP0.lean`)
  - Lemma 3.9 → `condExp_coord_sq_given_coord`, `condExp_coord_sq_given_coord_le`, `condExp_coord_sq_given_pair`, `condExp_coord_sq_given_pair_le`, `condExp_coord_pow_four_given_coord`, `condExp_coord_pow_four_given_coord_le` (`CorrelationOp.lean`)
- **Section 4 (Bounds for small `N`)**:
  - Theorem 4.1 (Eq. (4.1)) → `reducedGap_zero_ge`, `reducedGap_zero_pos`, `spectralGap_zero_ge` (`SmallN.lean`)
  - Lemma 4.2 (Eq. (4.3)) → `inner_weightedProjOp_le` (`ReducedForm.lean`)
  - Theorem 4.3 → `reducedGap_one_ge`, `reducedGap_one_pos`, `spectralGap_one_const_pos`, `spectralGap_one_ge` (`SmallN.lean`)
  - Lemma 4.4 (Eq. (4.6)) → `avgWeight_bounds` (`ReducedForm.lean`)
  - Lemma 4.5 (Eq. (4.8)) → `rpow_one_add_ge_quadratic`, `rpow_one_add_ge_quadratic_Icc` (`ReducedForm.lean`)
  - Modified form (Eqs. (4.9)–(4.13)) and Remark 4.6 → `polyWeight`, `polyAvgWeight`, `polyWeightedProjOp`, `polyReducedForm`, `reducedForm_ge_polyReducedForm`, `le_reducedGap_of_polyReducedForm` (`ReducedForm.lean`)
- **Section 5 (The trial function decomposition)**:
  - Lemma 5.1 → `ker_polyWeightedProjOp_eq_iInf_ker_coordProjOp`, `closure_range_polyWeightedProjOp_eq`, `polyWeightedProjOp_constOne_not_mem_additiveSubspace` (`TrialDecomposition.lean`)
  - Definition 5.2 (Eqs. (5.5)–(5.7)) → `trialP`, `trialH`, `trialRho`, `trialAlpha`, `trialPsi`, `trialPhi`, `trialS`, `trialG`, `trial_decomp`, `norm_sq_trial_decomp` (`TrialDecomposition.lean`)
  - Lemma 5.3 (Eq. (5.9)) → `inner_polyWeightedProjOp_trialG_le` (`TrialDecomposition.lean`)
  - Lemma 5.4 (Eq. (5.12)) and Eq. (5.13) → `coordProjOp_trialS`, `inner_polyWeightedProjOp_trialS_eq` (`TrialDecomposition.lean`)
  - Lemma 5.5 (Eq. (5.14)) → `memLp_four_trialS`, `eLpNorm_four_trialS_le` (`TrialDecomposition.lean`)
  - Lemma 5.6 (Eqs. (5.16), (5.17)) → `sum_integral_sq_mul_trialG_sq_le`, `sum_integral_sq_mul_trialS_sq_le` (`TrialDecomposition.lean`)
- **Section 6 (Improved bound for large `N`)**:
  - Lemma 6.1 (Eq. (6.3)) → `polyReducedForm_cross_terms_le` (`LargeN.lean`)
  - Lemma 6.2 (Eq. (6.8)) → `polyReducedForm_trialH_ge`, `hhbnd_literal_counterexample` (`LargeN.lean`)
  - Lemma 6.3 (Eq. (6.9)) → `polyReducedForm_trialG_ge` (`LargeN.lean`)
  - Lemma 6.4 (Eq. (6.14)) → `polyReducedForm_trialS_ge` (`LargeN.lean`)
- **Section 7 (A broader class of models)**:
  - Product & conditioned measures → `productDensityMeasure`, `condProductNormConst`, `condProductMeasure`, `lintegral_productDensityMeasure_eq_disintegration` (`GammaCharacterization.lean`)
  - Gamma characterization Theorem 7.1 → `scale_invariance_iff_gammaPDF` (`GammaCharacterization.lean`)
  - Lemma 7.2 → `affine_of_sum_const_on_energySimplex`, `affine_of_sum_const_on_energySimplex_continuous` (`GammaCharacterization.lean`)
