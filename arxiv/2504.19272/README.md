# Formalization of `arXiv:2504.19272`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Patrick Fischer and Claudio F. Paganini, *Causal Fermion
Systems: Spacetime as the web of correlations of a many-body quantum system* (`arXiv:2504.19272v1`,
*Class. Quantum Grav.* **43**, 045005 (2026), DOI `10.1088/1361-6382/ae2379`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Patrick Fischer and
Claudio F. Paganini, *Causal Fermion Systems: Spacetime as the web of correlations of a many-body
quantum system* (`arXiv:2504.19272v1`, DOI `10.1088/1361-6382/ae2379`). Every disproof and
amended theorem below is formally verified in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), and all downstream arguments in the paper hold under the sharp
repairs.

---

### 1. Proposition 3.6, part (2): Equivalence $\mathcal{O}(\mathcal{U}) = 0 \Leftrightarrow M \cap \mathcal{U} = \emptyset$

* **Source location**: `main.tex:623, 636-642` (`prop:positivity-of-the-spacetime-observables`, `arXiv:2504.19272v1`).
* **Source statement**: For an arbitrary subset $\mathcal{U} \subseteq \mathcal{F}_n$, $\mathcal{O}(\mathcal{U}) = 0 \Leftrightarrow M \cap \mathcal{U} = \emptyset$.
* **Note**: The forward implication ($\mathcal{O}(\mathcal{U}) = 0 \Rightarrow M \cap \mathcal{U} = \emptyset$) fails for two independent reasons:
  1. By Definition `def:cfs` (`main.tex:267`), $\mathcal{F}_n$ includes the zero operator $0$ (`zero_mem_cfsOperatorSet`), whose spin projection $\pi_0 = 0$ vanishes identically. When $0 \in M$ (for example $\rho = \delta_0$) and $\mathcal{U} = \{0\}$, we have $\mathcal{O}(\mathcal{U}) = 0$ even though $M \cap \mathcal{U} = \{0\} \neq \emptyset$.
  2. Even when $0 \notin M$ (so $\pi_x \neq 0$ for every $x \in M$), an atomless measure $\rho$ gives $\rho(\{x_0\}) = 0$ on any singleton $\mathcal{U} = \{x_0\} \subseteq M$; hence $\mathcal{O}(\{x_0\}) = 0$ despite $M \cap \{x_0\} = \{x_0\} \neq \emptyset$ and $\pi_{x_0} \neq 0$. (The proof at `main.tex:636-638` deduces $M \cap \mathcal{U} = \emptyset$ from $\rho(\mathcal{U}) = 0$, which holds for open sets $\mathcal{U}$ rather than arbitrary subsets.)
* **Formalized disproofs** (`Papers/arxiv_2504_19272/SubsystemsAndObservables.lean`):
  * `Papers.arxiv_2504_19272.errata_positivity_two_disproof_zero_op`
  * `Papers.arxiv_2504_19272.errata_positivity_two_disproof_non_atomic_point`
* **Adjusted formulations**:
  * `Papers.arxiv_2504_19272.prop_positivity_two_repair_iff`: for any finite-measure subset $\mathcal{U}$ ($\rho(\mathcal{U}) < \infty$), $\mathcal{O}(\mathcal{U}) = 0 \Leftrightarrow \rho(\mathcal{U} \setminus \{0\}) = 0$.
  * `Papers.arxiv_2504_19272.prop_positivity_two_repair_open`: for any open finite-measure set $\mathcal{U}$ satisfying $0 \notin \mathcal{U} \cap M$, $\mathcal{O}(\mathcal{U}) = 0 \Leftrightarrow \mathcal{U} \cap M = \emptyset$.

---

### 2. Proposition 3.11, part (2): Pointwise Union $\bigcup_{i=1}^N M_i = M$

* **Source location**: `main.tex:727, 741-744` (`prop:superposition`, `arXiv:2504.19272v1`).
* **Source statement**: For a basis $(|u_i\rangle)$ of $\mathcal{H}$, $\bigcup_{i=1}^N M_i = M$.
* **Note**: The claim fails in two distinct ways even on genuine causal fermion systems:
  1. If $0 \in M$ (for instance $\rho = \delta_0$), then $\pi_0 = 0$ forces $\rho_i = 0$ for every basis vector $u_i$, giving $\bigcup_i M_i = \emptyset \neq \{0\} = M$.
  2. When $\mathcal{H} = \ell^2(\mathbb{N})$ is infinite-dimensional separable (`N = \infty`), even if $\rho$ is a probability measure supported strictly on regular points ($\rho(\mathcal{F}_1^{\mathrm{reg}})^c = 0$, so $0 \notin \mathcal{F}_1^{\mathrm{reg}}$ and $\rho(\{0\}) = 0$), an infinite sequence of regular points $x_k \to 0$ supported on orthogonal subspaces puts $0 \in \mathrm{supp}\,\rho = M$ while $0 \notin M_i$ for every $i \in \mathbb{N}$. A countable union of closed supports $M_i$ need not be closed, so only its closure equals $M$. (Indeed, `main.tex:742` contains an author comment `% TODO Check with Felix if this holds or if there are more steps required.`.)
* **Formalized disproofs** (`Papers/arxiv_2504_19272/Superposition.lean`):
  * `Papers.arxiv_2504_19272.errata_superposition_two_disproof_zero_op`
  * `Papers.arxiv_2504_19272.errata_superposition_two_disproof_infinite_dim`
* **Adjusted formulations**:
  * `Papers.arxiv_2504_19272.prop_superposition_two_repair_closure`: for any Hilbert basis $(b_i)$ of a separable Hilbert space $\mathcal{H}$ with $n > 0$ and $\rho(\{0\}) = 0$, $\overline{\bigcup_i M_i} = M$.
  * `Papers.arxiv_2504_19272.prop_superposition_two_repair_finiteDimensional`: when $\mathcal{H}$ is finite-dimensional, $n > 0$, and $\rho(\{0\}) = 0$, $\bigcup_i M_i = M$.
  * `Papers.arxiv_2504_19272.prop_superposition_two_repair_regular`: when $\mathcal{H}$ is finite-dimensional, $n > 0$, and $\rho((\mathcal{F}_n^{\mathrm{reg}})^c) = 0$, $\bigcup_i M_i = M$.

---

### 3. Lemma 3.18: Conjugate Symmetry and Reality of $b_u(x, y)$

* **Source location**: `main.tex:952-975` (`arXiv:2504.19272v1`).
* **Source statement**: For $x, y \in M$ and $|u\rangle \in \mathcal{H}$:
  1. $\overline{b_u(x, y)} = b_u(y, x)$, and
  2. if $A_{xy}$ is diagonalizable and $x, y$ are timelike separated, then $b_u(x, y) \in \mathbb{R}$.
* **Note**: Both parts fail on concrete timelike pairs $(x, y) \in M \times M$ for unit vectors $u \in \mathcal{H}$:
  1. By Definition `def:1Pcorrelation` (`main.tex:944`), $b_u(x, y) = \frac{1}{2n}\langle \psi^u(x) \mid yx \psi^u(x)\rangle$ when $x, y$ are not spacelike separated. Taking the complex conjugate yields $\frac{1}{2n}\langle \psi^u(x) \mid xy \psi^u(x)\rangle$, which differs from $b_u(y, x) = \frac{1}{2n}\langle \psi^u(y) \mid xy \psi^u(y)\rangle$ whenever $\psi^u(x) \neq \psi^u(y)$. Explicitly, for rank-one projections $x = |e_0\rangle\langle e_0|$, $y = |v\rangle\langle v|$ with $v = (e_0 + e_1)/\sqrt{2}$, and $u = v$ ($n = 1$), $x$ and $y$ are timelike separated with $b_v(x, y) = 1/8$ and $b_v(y, x) = 1/4$.
  2. Even when $x, y \in \mathcal{F}_1^{\mathrm{reg}} \cap M$ are timelike separated and $A_{xy}$ is diagonalizable with distinct real eigenvalues and a complete eigenbasis over $\mathbb{C}^2$, $A_{xy}$ is symmetric with respect to the indefinite spin inner product $\prec \cdot \mid \cdot \succ_x$ (`prop:properties-of-closed-chain`), not with respect to the Hilbert inner product $\langle \cdot \mid \cdot \rangle$. Non-orthogonal eigenvectors prevent $\langle u \mid A_{xy} u\rangle$ from being real in general; taking $x = \mathrm{diag}(1, -1)$, $y = \begin{pmatrix} 4 & i \\ -i & -1 \end{pmatrix}$, and $u = (e_0 + e_1)/\sqrt{2}$ gives $b_u(x, y) = \frac{5}{4} - \frac{1}{2}i \notin \mathbb{R}$.
* **Formalized disproofs** (`Papers/arxiv_2504_19272/CausalCorrelations.lean`):
  * `Papers.arxiv_2504_19272.errata_oneParticleCorrelation_conj_disproof`
  * `Papers.arxiv_2504_19272.errata_oneParticleCorrelation_real_disproof`
* **Adjusted formulations**:
  * `Papers.arxiv_2504_19272.oneParticleCorrelationStrength_conj_eq`: exact conjugate formula $\overline{b_u(x, y)} = \frac{1}{2n}\langle \psi^u(x) \mid x y \psi^u(x)\rangle$ outside spacelike pairs.
  * `Papers.arxiv_2504_19272.oneParticleCorrelationStrength_conj_eq_swap_of_waveFunction_eq`: $\overline{b_u(x, y)} = b_u(y, x)$ when $\psi^u(x) = \psi^u(y)$.
  * `Papers.arxiv_2504_19272.oneParticleCorrelationStrength_comm_of_commute`: both parts hold when $x$ and $y$ commute.
  * `Papers.arxiv_2504_19272.oneParticleCorrelationStrength_im_eq_zero_of_eigenvector`: $b_u(x, y) \in \mathbb{R}$ when $x, y$ are timelike separated and $u$ is an eigenvector of $A_{xy}$.
  * Note: the total two-point correlation strength $b(x, y)$ (Lemma 3.20, `main.tex:992-999`) is unaffected and holds unconditionally (`lemma_totalCorrelationStrength_real`).

---

### 4. Sign in the $i\varepsilon$-Regularized Momentum Integral

* **Source location**: `main.tex:1201` (`arXiv:2504.19272v1`).
* **Source formula**: Equation (4.11) at `main.tex:1201` prints
  $$P(x, y) = \int \frac{d^4 k}{(2\pi)^4} (\slashed{k} + m)\,\delta(k^2 + m^2)\,\Theta(-k_0)\,e^{k_0 \varepsilon}\,e^{-ik(x-y)}.$$
* **Note**: Throughout Section 4 (`main.tex:1013-1025, 1095`), the metric signature is $(+,-,-,-)$ so on-shell momenta satisfy $k^2 = k_0^2 - |\vec{k}|^2 = m^2$, and `eq:p-sea` (`main.tex:1095`) uses $\delta(k^2 - m^2)$. For $m \neq 0$, $k^2 + m^2 > 0$ on all causal momenta ($k^2 \ge 0$), vanishing only on tachyonic spacelike momenta. The closed-form evaluation in `main.tex:1206-1209` uses the intended $\delta(k^2 - m^2)$ mass-shell measure.
* **Formalized verification** (`Papers/arxiv_2504_19272/ContinuumLimit.lean`):
  * `Papers.arxiv_2504_19272.errata_regularized_integral_delta_sign`

---

### 5. Power of $|\alpha|$ in the $i\varepsilon$-Regularized Lagrangian

* **Source location**: `main.tex:1220, 1231, 1245` (`eq:total-variance`, `arXiv:2504.19272v1`).
* **Source formula**: `main.tex:1220` states $\mathcal{L}(x, y) = 4\,\mathrm{Var}[\tilde{A}_{xy}] = 16 |\alpha|^2 (X_\mu X^\mu - \varepsilon^2 r^2)$, and the same $16 |\alpha|^2$ prefactor appears in `main.tex:1231` and `main.tex:1245` (`eq:total-variance`).
* **Note**: From `main.tex:1214-1215`, $a_\mu = 2|\alpha|^2 X_\mu$ and $c_{0i} = -2|\alpha|^2 \varepsilon (y_i - x_i)$ are quadratic in $\alpha$. Substituting into $a_\mu a^\mu + 2 c_{\mu\nu} c^{\mu\nu}$ (`main.tex:1171, 1177`) therefore yields $4|\alpha|^4 (X_\mu X^\mu - \varepsilon^2 r^2)$, so for $X_\mu X^\mu > \varepsilon^2 r^2$,
  $$\mathcal{L}(x, y) = 4\,\mathrm{Var}[\tilde{A}_{xy}] = 16|\alpha|^4 \bigl(X_\mu X^\mu - \varepsilon^2 r^2\bigr),$$
  with $|\alpha|^4$ in place of $|\alpha|^2$. (Note also two minor typographical slips: `main.tex:1177` drops the factor $4$ in front of $a_\mu a^\mu + 2 c_{\mu\nu} c^{\mu\nu}$ in an intermediate equality before writing $4\,\mathrm{Var}_\Omega[\tilde{A}_{xy}]$, and `main.tex:1444` prints $\mathcal{H}_b$ for $\mathcal{H}_B$.)
* **Formalized disproofs** (`Papers/arxiv_2504_19272/ContinuumLimit.lean`):
  * `Papers.arxiv_2504_19272.errata_regularized_lagrangian_alpha_power_disproof` (explicit numerical witness $\alpha = 2, \beta = 1, \varepsilon = 1, x = 0, y = (1,0,0,0)$ giving $\mathcal{L}(x,y) = 64 \neq 16$)
  * `Papers.arxiv_2504_19272.errata_regularized_sea_lagrangian_alpha_power_disproof` (Dirac-sea witness for any $m > 0$ at sufficiently small $\varepsilon > 0$ where $|\alpha| > 1$)
* **Sharp formula**:
  * `Papers.arxiv_2504_19272.closedChainDiscriminant_regVec`
  * `Papers.arxiv_2504_19272.regularized_lagrangian_eq_sixteen_norm_pow_four`

---

### 6. Omitted Outer $d\rho(y)$ Integral in the Boundedness Constraint (`main.tex:414`)

* **Source location**: `main.tex:414` vs. `eq:el-equation-l` (`main.tex:423`, `arXiv:2504.19272v1`).
* **Source formula**: `main.tex:414` prints $\int_{\mathcal{F}_n} \left( \sum_{j=1}^{2n} \lvert\lambda^{xy}_j\rvert \right)^2 d\rho(x) \le \mathrm{const}$ with a free variable $y$.
* **Note**: The standard boundedness constraint in causal fermion systems whose first variation yields the $\kappa \int_M (\sum_{j=1}^{2n} \lvert\lambda^{xy}_j\rvert)^2 d\rho(y)$ term in `eq:el-equation-l` (`main.tex:423`) is the double integral $\iint_{\mathcal{F}_n \times \mathcal{F}_n} (\sum_{j=1}^{2n} \lvert\lambda^{xy}_j\rvert)^2\, d\rho(x)\, d\rho(y) \le C$. Moreover, using an extended-real Lebesgue integral avoids Bochner `integral_undef` collapse on divergent non-integrable probability measures (`exists_volumeConstraint_not_boundednessConstraint`), while Dirac measures satisfy all three constraints simultaneously (`exists_satisfiesAllConstraints_witness`).
* **Adjusted formulation** (`Papers/arxiv_2504_19272/Defs.lean`):
  * `Papers.arxiv_2504_19272.SatisfiesBoundednessConstraint`
  * `Papers.arxiv_2504_19272.exists_satisfiesAllConstraints_witness`
  * `Papers.arxiv_2504_19272.exists_volumeConstraint_not_boundednessConstraint`

## Source & Attribution

- **Title**: *Causal Fermion Systems: Spacetime as the web of correlations of a many-body quantum system*
- **Author(s)**: Patrick Fischer, Claudio F. Paganini
- **Copyright**: Copyright © 2025 Patrick Fischer, Claudio F. Paganini (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.19272 (`arXiv:2504.19272v1`); DOI: https://doi.org/10.1088/1361-6382/ae2379; *Class. Quantum Grav.* **43**, 045005 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

* **Born's Rule Conjecture (`BornsRuleConjecture`, Conjecture 3.8, `main.tex:669-674`)**:
  > *Let $(\mathcal{M}, g)$ be a classical globally hyperbolic spacetime. Let $B$ be a compact simply connected subset of a Cauchy surface $\mathcal{N}$. Suppose that $\mathcal{U} = D(B)$ is the domain of dependence of $B$. Then Proposition 3.1 of Finster and Reintjes (Adv. Theor. Math. Phys. 19 (2015), 761–803; `arXiv:1301.5420`) can be applied to pull back the spacetime observable of $\mathcal{U}$ to an observable on $B$.*

  This open conjecture is formalized as an explicit `Prop` hypothesis `Papers.arxiv_2504_19272.BornsRuleConjecture` on Lorentzian Cauchy developments (`PaperLib.Geometry.Lorentzian.CauchyDevelopment`) with a fixed hypersurface measure assignment `μ : Set X → Measure X` and a single positive-operator-valued spatial density `K : X → H →L[ℂ] H` per Cauchy surface `N` (uniform across all compact simply connected `B ⊆ N`). The conditional consequences `Papers.arxiv_2504_19272.exists_hypersurface_null_vanishing_of_bornsRuleConjecture` and `Papers.arxiv_2504_19272.hypersurface_union_add_of_bornsRuleConjecture` take `BornsRuleConjecture` explicitly for the fixed `μ N`, while positivity of the domain-of-dependence position observable `Papers.arxiv_2504_19272.isPositive_positionObservable_cauchyDevelopment` is proved unconditionally.

## Scope

All declarations in `Papers/arxiv_2504_19272/` live inside `namespace Papers.arxiv_2504_19272` and
typecheck cleanly with zero `sorry`s strictly **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) — no custom external theorem axioms are introduced.

Three mathematical scope notes apply directly to the source preprint (`arXiv:2504.19272v1`):

1. **Open conjecture (`## Conditional Hypotheses`)**: Conjecture 3.8 (`main.tex:669-674`) is
   explicitly carried as the `: Prop` predicate `Papers.arxiv_2504_19272.BornsRuleConjecture`.
2. **Numerical quadrature plot (`fig:total-variance`, `main.tex:1254-1283`)**: Section 4.3 plots
   `numerical-integration.dat` for $m\varepsilon \in [10^{-20}, 10^{-12}]$ and reports an empirical
   power-law fit $l_\varepsilon(x) \approx 2.7 \times 10^{-8} (m\varepsilon)^8 \to 0$. The
   formalization proves the analytical closed-chain formulas, the $i\varepsilon$-regularized
   timelike condition and Lagrangian, and basepoint independence `regularizedTotalVariance_independent`
   of $l_\varepsilon(x)$, while noting that the numerical quadrature fit itself is an empirical
   experiment rather than a theorem.
3. **Statement discrepancies (`## Formalization Notes`)**: Six discrepancies in the
   source text (Proposition 3.6(2), Proposition 3.11(2), Lemma 3.18(1)–(2), the $\delta(k^2 + m^2)$
   sign in `main.tex:1201`, the $|\alpha|^2$ vs. $|\alpha|^4$ prefactor in `main.tex:1220, 1231, 1245`,
   and the omitted outer $d\rho(y)$ integral in `main.tex:414`) are accompanied by formalized
   witnesses/counterexamples on genuine causal fermion systems and sharp amended formulations.

## Module Structure

### Paper Modules (`Papers/arxiv_2504_19272/`)

* `Papers/arxiv_2504_19272/Defs.lean` — **Section 2**: Operator manifold $\mathcal{F}_n$
  (`cfsOperatorSet`, closedness in operator norm `isClosed_cfsOperatorSet`), regular points
  $\mathcal{F}_n^{\mathrm{reg}}$ (`cfsRegularSet`), `CausalFermionSystem`, local correlation
  pushforward, spacetime $M = \mathrm{supp}\,\rho$, spin spaces and physical wave functions, causal
  trichotomy (`IsSpacelike`, `IsTimelike`, `IsLightlike`), causal Lagrangian and action (including
  `setIntegral_causalLagrangian_eq_zero_of_isSpacelike`), constraints, Euler–Lagrange function, and
  the concrete witness `exists_cfs_not_transitive_timelike` showing non-transitivity of timelike
  separation.
* `Papers/arxiv_2504_19272/SubsystemsAndObservables.lean` — **Section 3.0–3.1**: Auxiliary Hilbert
  spaces (`finrank_lt_finrank_of_auxiliaryHilbertSpace`), subsystems, particle and occupation numbers
  (`particleNumber_totalSystem`, `totalSystem_proj_eq_sum_rankOne`,
  `occupationNumber_totalSystem_eq_zero_iff`), Pauli exclusion principle (`pauliExclusionPrinciple`),
  spacetime position observables (`positionObservable`, trace-class membership
  `positionObservable_mem_traceClass`), positivity for all subsystems and one-particle states,
  restriction to $U \cap M$, total-system volume law (`prop_total_volume_of_subset_regular`) on
  arbitrary separable Hilbert spaces, disproofs and adjusted formulations for Proposition 3.6(2), and
  `BornsRuleConjecture`.
* `Papers/arxiv_2504_19272/Superposition.lean` — **Section 3.2**: Subsystem and one-particle
  measures/spacetimes, countable and finite-dimensional measure superposition
  (`prop_superposition_measure_tsum`, `prop_superposition_expectationValue_sum`), disproofs and
  adjusted formulations for Proposition 3.11(2), causal-structure invariance (`cor_fixcausalstructure`),
  localized states (with Figure 1 witness `exists_localized_not_delocalized_witness`), and delocalized
  states (`IsDelocalized`).
* `Papers/arxiv_2504_19272/CausalCorrelations.lean` — **Section 3.3**: One-particle information
  transfer (`informationTransferOp`, `sum_informationTransferOp_eq_fermionicProjector`), fermionic
  projector $P(x, y)$ (`fermionicProjector`) and closed chain $A_{xy}$ (`closedChain`), basis
  expansions, spin-inner-product symmetry (`prop_properties_of_closed_chain_one`,
  `prop_properties_of_closed_chain_two`), isospectrality (`paddedCharpoly_closedChain_eq`), causal
  correlation operator $\tilde{A}_{xy}$ (`causalCorrelationOperator`), one-particle and total
  two-point correlation strengths, disproofs and adjusted formulations for Lemma 3.18, and unconditional
  reality of $b(x, y)$ (`lemma_totalCorrelationStrength_real`).
* `Papers/arxiv_2504_19272/ContinuumLimit.lean` — **Section 4**: Dirac equation in $1+3$
  Minkowski spacetime, general separable-Hilbert-space local correlation map and continuum CFS
  (`localCorrelationMapOfEval`, `localCorrelationCFSOfEval`) and finite-dimensional specialization
  (`localCorrelationMap`, `localCorrelationCFS`), negative-energy Dirac sea projector
  `minkowskiSeaKernel` via modified Bessel functions $K_1, K_2$, vector-scalar closed chain and
  unconditional variance identity $\mathcal{L}(x, y) = 4\,\mathrm{Var}_\Omega[\tilde{A}_{xy}]$
  (`prop_causalLagrangian_eq_four_operatorVariance`, `matrixVariance4_closedChainMatrix`),
  $i\varepsilon$-regularization with $\mathrm{Re}(z) > 0$, timelike characterization
  (`isTimelike_regVec_iff`), verification of the $\delta(k^2 + m^2)$ sign typo, disproof and
  correction of the $|\alpha|^4$ Lagrangian prefactor (`regularized_lagrangian_eq_sixteen_norm_pow_four`),
  and basepoint independence of $l_\varepsilon(x)$ (`regularizedTotalVariance_independent`).
* `Papers/arxiv_2504_19272/Experiments.lean` — **Section 5**: Regular-point dimension lower bound
  $\dim\mathcal{H} \ge 2n$ (`two_mul_le_rank_of_mem_cfsRegularSet`), probe–background orthogonal
  splits (`ProbeBackgroundSplit`) and single-fermion probe obstruction, Corollary 5.1 delocalization
  in the Minkowski continuum limit (`cor_minkowski_continuum_delocalized` on arbitrary separable
  Hilbert spaces via composing Hegerfeldt's $L^2$ open-set non-vanishing theorem
  `eq_zero_of_negEnergyDiracEvolution_ae_zero_on_open` with
  `isDelocalized_localCorrelationCFSOfEval_of_dense_nonzero`, infinite-dimensional $\ell^2(\mathbb{N})$
  witness `exists_minkowski_l2_negEnergy_delocalized_witness`, and 4-state Dirac-sea witness
  `exists_minkowski_diracSea_all_delocalized_witness`), preferred reference-frame bases
  (`IsPreferredBasis`, `exists_preferredBasis`), quasi-delocalized states (`IsQuasiDelocalized`),
  and three-sector probe–Earth–background splits (`ProbeEarthBackgroundSplit`,
  `subsystemSpacetime_causal_invariance`, `IsSpatialSuperpositionState`).

### Reusable Background Modules (`PaperLib/`)

* `PaperLib.Analysis.Spectral.FiniteRankInertia` — Finite-rank self-adjoint eigenvalue counts,
  Sylvester variational characterization and congruence bounds, Borel/strong measurability of range
  projections, and isospectrality of finite-rank operator products.
* `PaperLib.LinearAlgebra.CliffordAlgebra.DiracGamma` — $4 \times 4$ Dirac gamma algebra,
  $\gamma^5$, spin tensor $\sigma_{\mu\nu}$, Feynman slash, Dirac adjoint, $(2,2)$ inertia of
  $\gamma^0$, closed-chain bilinear decomposition and discriminant positivity, and Dirac Hamiltonian.
* `PaperLib.Analysis.Fourier.HegerfeldtSpreading` — Relativistic dispersion $\sqrt{m^2 + |k|^2}$,
  Hegerfeldt upper-half-plane analytic continuation, open-set non-vanishing for negative-energy
  evolutions, and non-compactness of single-time spatial supports.
* `PaperLib.Geometry.Lorentzian.CauchyDevelopment` — Future/past Cauchy developments and domain
  of dependence $D(B)$ on smooth Lorentzian manifolds with time orientation.

## Verification

```bash
lake build
lake exe axioms --module Papers.arxiv_2504_19272.Defs \
  --module Papers.arxiv_2504_19272.SubsystemsAndObservables \
  --module Papers.arxiv_2504_19272.Superposition \
  --module Papers.arxiv_2504_19272.CausalCorrelations \
  --module Papers.arxiv_2504_19272.ContinuumLimit \
  --module Papers.arxiv_2504_19272.Experiments
lake exe runLinter --no-build \
  Papers.arxiv_2504_19272.Defs Papers.arxiv_2504_19272.SubsystemsAndObservables \
  Papers.arxiv_2504_19272.Superposition Papers.arxiv_2504_19272.CausalCorrelations \
  Papers.arxiv_2504_19272.ContinuumLimit Papers.arxiv_2504_19272.Experiments
lake exe module-system \
  Papers.arxiv_2504_19272.Defs Papers.arxiv_2504_19272.SubsystemsAndObservables \
  Papers.arxiv_2504_19272.Superposition Papers.arxiv_2504_19272.CausalCorrelations \
  Papers.arxiv_2504_19272.ContinuumLimit Papers.arxiv_2504_19272.Experiments
```
