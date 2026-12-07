# Formalization of `arXiv:2506.22966v1` (*Inverse Fleet Assignment Theory*)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Grzegorz Jamróz and Rafał Kucharski, *"Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet assignment theory"*, `arXiv:2506.22966v1` (https://arxiv.org/abs/2506.22966, `InverseTheory.tex`, licensed under `CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/).

Each numbered entry below records a statement discrepancy in compiled `arXiv:2506.22966v1`, verified by a compiled Lean 4 counterexample satisfying the paper's standing assumptions alongside the corresponding amended theorem. Routine regularity and domain clarifications are listed separately under [Minor Exposition & Formalization Notes](#minor-exposition--formalization-notes).

---

### 1. Altruistic Boundary $(\lambda^{\mathrm{HDV}}, \lambda^{\mathrm{CRV}}) = (1, 0)$ in Proposition 11(i)

1. **Source location** (`arXiv:2506.22966v1`, `InverseTheory.tex`, Section 2.2, Proposition 11(i), lines 278–286):
   Assuming continuously differentiable, strictly increasing, convex independent link delays $\tau_\alpha$, Proposition 11(i) states:
   *"$\Phi(\boldsymbol{\eta}, \cdot)$ is convex if $\lambda^{HDV}, \lambda^{CRV} \ge 0$ and $\lambda^{HDV} + \lambda^{CRV} > 0$. Consequently, $\Gamma(\boldsymbol{\eta}^{HDV})$ is a one-element set, i.e. to every $\boldsymbol{\eta}^{HDV} = \Lambda(\mathbf{q}^{HDV})$ it assigns a unique fleet link flow."*
2. **Note**:
   Convexity of $\Phi(\boldsymbol{\eta}, \cdot)$ holds across the entire region $\lambda^{\mathrm{HDV}}, \lambda^{\mathrm{CRV}} \ge 0$, $\lambda^{\mathrm{HDV}} + \lambda^{\mathrm{CRV}} > 0$, including the altruistic boundary $(\lambda^{\mathrm{HDV}}, \lambda^{\mathrm{CRV}}) = (1, 0)$. However, uniqueness of the optimal fleet link flow can fail at $(1, 0)$, where $\Phi(\boldsymbol{\eta}, \boldsymbol{\phi}) = \sum_\alpha \eta_\alpha \tau_\alpha(\eta_\alpha + \phi_\alpha)$ loses the strictly convex $2\lambda^{\mathrm{CRV}} \tau'_\alpha$ contribution:
   - If two available links carry zero HDV flow ($\eta_\alpha = 0$), $\Phi((0, 0, 40), \boldsymbol{\phi}) = 40\tau_2(40)$ on $\mathbb{R}^3$ is constant across $(30, 0, 0)$ and $(0, 30, 0)$ even for smooth, strictly increasing, strictly convex delays $\tau_\alpha(x) = 1 + x + x^2$, so multiple feasible link flows belong to $\Gamma((0, 0, 40))$.
   - Even when every link carries strictly positive HDV flow ($\eta = (20, 20) > \mathbf{0}$ with $q^{\mathrm{CRV}} = 10$), under smooth, strictly increasing, convex affine BPR delays $\tau_\alpha(x) = 1 + x$, $\Phi(\boldsymbol{\eta}, \boldsymbol{\phi}) = 1040$ is constant across all feasible splits $\boldsymbol{\phi} \in \mathrm{feasibleLinkFlows}(I, 10)$.
3. **Lean counterexamples** ([`Convexity.lean`](Papers/arxiv_2506_22966/Convexity.lean)):
   - `Papers.arxiv_2506_22966.altruistic_linkFleetAssign_nonunique_zero_hdv`
   - `Papers.arxiv_2506_22966.altruistic_linkFleetAssign_nonunique_affine`
4. **Repaired Lean theorems** ([`Convexity.lean`](Papers/arxiv_2506_22966/Convexity.lean)):
   - `Papers.arxiv_2506_22966.convexOn_fleetObj_indepLinkDelayVec` (convexity for $\lambda^{\mathrm{HDV}}, \lambda^{\mathrm{CRV}} \ge 0$)
   - `Papers.arxiv_2506_22966.existsUnique_mem_linkFleetAssign_indepLinkDelayVec` (strict convexity and unique optimal fleet link flow whenever $\lambda^{\mathrm{HDV}} \ge 0$ and $\lambda^{\mathrm{CRV}} > 0$)
   - `Papers.arxiv_2506_22966.existsUnique_mem_linkFleetAssign_altruistic` (unique optimal fleet link flow at $(1, 0)$ when $\eta_\alpha > 0$ and $\tau_\alpha$ is strictly convex on $[0, \infty)$ for every link $\alpha$)

---

### 2. Quartic BPR Coefficient and Local-Convexity Sign in Appendix B

1. **Source location** (`arXiv:2506.22966v1`, `InverseTheory.tex`, Appendix B, lines 1179–1187):
   - Following the convexity condition $\lambda^{\mathrm{CRV}} > \frac{1 - \gamma_\alpha}{2}\lambda^{\mathrm{HDV}}$ (line 1180), line 1182 states: *"For instance, if all the links in the network have $\gamma_\alpha = 4$ then $\lambda^{CRV} > -0.75 \lambda^{HDV}$ guarantees convexity of $\Phi$."*
   - Lines 1183–1186 state that $\Phi$ is locally convex at $(\boldsymbol{\eta}, \boldsymbol{\phi})$ if for every $\alpha$,
     $$\phi_\alpha > \frac{2\lambda^{CRV} + (\gamma_\alpha - 1)\lambda^{HDV}}{\lambda^{CRV}(1 + \gamma_\alpha)}\,\eta_\alpha.$$
2. **Note**:
   - Substituting $\gamma_\alpha = 4$ into $(1 - \gamma_\alpha)/2$ yields $-3/2 = -1.5$ rather than $-0.75$. At $(\lambda^{\mathrm{HDV}}, \lambda^{\mathrm{CRV}}) = (-1, 1)$ with $\eta = 1$ and $\tau(q) = 1 + q^4$, the condition $\lambda^{\mathrm{CRV}} > -0.75\lambda^{\mathrm{HDV}}$ holds ($1 > 0.75$), yet $\partial^2_{\phi\phi}\Phi(1, 0) = -4 < 0$ and $\Phi(1, \cdot)$ fails to be convex on $[0, \infty)$.
   - Rearranging $(2\lambda^{\mathrm{CRV}} + (\gamma_\alpha - 1)\lambda^{\mathrm{HDV}})\eta_\alpha + \lambda^{\mathrm{CRV}}(1 + \gamma_\alpha)\phi_\alpha > 0$ (line 1174, for $\lambda^{\mathrm{CRV}} > 0$ and $\gamma_\alpha > 1$) for $\phi_\alpha$ requires a leading minus sign:
     $$\phi_\alpha > -\frac{2\lambda^{\mathrm{CRV}} + (\gamma_\alpha - 1)\lambda^{\mathrm{HDV}}}{\lambda^{CRV}(1 + \gamma_\alpha)}\,\eta_\alpha.$$
     At $\gamma = 2$, $\lambda^{\mathrm{HDV}} = -1$, $\lambda^{\mathrm{CRV}} = 1/4$, $\eta = 3$, and $\phi = 1$, the unnegated inequality holds ($-2 < 1$), whereas $\partial^2_{\phi\phi}\Phi(3, 1) = -3/2 < 0$ and $\Phi(3, \cdot)$ is strictly concave on $[1/2, 3/2]$.
3. **Lean counterexamples** ([`BPRConvexity.lean`](Papers/arxiv_2506_22966/BPRConvexity.lean)):
   - `Papers.arxiv_2506_22966.bprDelay_quartic_half_threshold_counterexample`
   - `Papers.arxiv_2506_22966.bprDelay_unnegated_local_convexity_counterexample`
4. **Repaired Lean theorems** ([`BPRConvexity.lean`](Papers/arxiv_2506_22966/BPRConvexity.lean)):
   - `Papers.arxiv_2506_22966.strictConvexOn_fleetObj_bprDelay_quartic` (convexity threshold $-(3/2)\lambda^{\mathrm{HDV}} \le \lambda^{\mathrm{CRV}}$ for $\gamma_\alpha = 4$)
   - `Papers.arxiv_2506_22966.deriv_deriv_singleLinkObj_bprDelay_pos_iff` and `Papers.arxiv_2506_22966.bprDelay_local_bound_nonpos`

---

### 3. Link-Derivative Hypothesis in Theorem 28

1. **Source location** (`arXiv:2506.22966v1`, `InverseTheory.tex`, Section 3.1, Theorem 28, lines 598–602):
   *"Let $\mathbf{t} = (t_1(\mathbf{q}), t_2(\mathbf{q}), \dots, t_R(\mathbf{q}))^T$ be continuously differentiable delay functions (travel times) of routes $1,\dots, R$ in a link-additive system. If $\lambda^{HDV} < \lambda^{CRV}$ then for every $\mathbf{q}$ such that the gradient matrix $\nabla \mathbf{t}(\mathbf{q})$ is positive definite $\mathbf{q}^{CRV} \in G(\mathbf{q} - \mathbf{q}^{CRV})$ and $\tilde{\mathbf{q}}^{CRV} \in G(\mathbf{q} - \tilde{\mathbf{q}}^{CRV})$ implies $\mathbf{q}^{CRV}, \tilde{\mathbf{q}}^{CRV}$ give rise to the same fleet link flows. Consequently, for $\lambda^{HDV} < \lambda^{CRV}$ total route flow $\mathbf{q}$ (or equivalently total link flow) uniquely determines $CRV$ link flow optimizing the fleet objective."*
2. **Note**:
   - In a separable link-additive system with linearly dependent routes (`RoutesLinearlyDependent I`), Proposition 27(ii) shows that $\nabla\mathbf{t}(\mathbf{q})$ annihilates any nonzero kernel route vector and is never positive definite on $\mathbb{R}^R$, rendering a literal positive-definiteness hypothesis on $\nabla\mathbf{t}(\mathbf{q})$ vacuous whenever routes are linearly dependent.
   - Conversely, the second sentence omits positivity of the link-delay derivatives $\tau'_\alpha$: under smooth constant link delays $\tau_\alpha(x) = 1$ with $\lambda^{\mathrm{HDV}} = 0 < 1 = \lambda^{\mathrm{CRV}}$, distinct optimal CRV link flows arise from the same total flow. As the proof of Theorem 28 itself uses ($d_{\alpha_0} = \tau'_{\alpha_0}((\Lambda\mathbf{q})_{\alpha_0}) > 0$, lines 605–607), the sharp hypothesis is strict positivity of the link-delay derivatives $\tau'_\alpha((\Lambda\mathbf{q})_\alpha) > 0$ for all links $\alpha$.
3. **Lean counterexamples** ([`LinkAdditive.lean`](Papers/arxiv_2506_22966/LinkAdditive.lean)):
   - `Papers.arxiv_2506_22966.not_isPosDefOp_fderiv_indepLinkRouteDelay_of_dependent`
   - `Papers.arxiv_2506_22966.nonunique_inverse_linkFlow_const_delay`
4. **Repaired Lean theorems** ([`LinkAdditive.lean`](Papers/arxiv_2506_22966/LinkAdditive.lean)):
   - `Papers.arxiv_2506_22966.routeToLink_eq_of_mem_localRouteFleetAssign_indepLinkRouteDelay`
   - `Papers.arxiv_2506_22966.routeToLink_eq_of_mem_routeFleetAssign_indepLinkRouteDelay`
   - `Papers.arxiv_2506_22966.subsingleton_image_routeToLink_inverseCRVSet`
   - `Papers.arxiv_2506_22966.routeToLink_eq_of_same_total_linkFlow`

---

### 4. Forward Non-Injectivity of $G$ vs. Fiber Disjointness of $H = \mathrm{Id} + G$ in Theorem 38

1. **Source location** (`arXiv:2506.22966v1`, `InverseTheory.tex`, Section 3.2, Theorem 38, lines 689–693):
   *"Then the mapping $\mathbf{q} \mapsto \mathbf{q}^{CRV}$ (defined for $\mathbf{q}$ such that $|q^{Tot,s}| \ge |q^{CRV,s}|$ for every $s$) is single-valued if $\lambda^{HDV} < \lambda^{CRV}$. Equivalently, the fleet assignment operator $G$ is 1-1."*
2. **Note**:
   Single-valuedness of the inverse recovery map $\mathbf{q} \mapsto \mathbf{q}^{\mathrm{CRV}}$ (equivalently $\mathbf{q} \mapsto \mathbf{q}^{\mathrm{HDV}} = \mathbf{q} - \mathbf{q}^{\mathrm{CRV}}$) means that distinct HDV route flows $\mathbf{h}_1 \neq \mathbf{h}_2$ have disjoint total-flow images under $H = \mathrm{Id} + G$ (as stated in Theorem 18 via $H^{-1}(\mathbf{q})$ having at most one element). By contrast, the forward fleet assignment operator $G$ itself is not one-to-one even for a single two-route unit at fixed total HDV demand under $\lambda^{\mathrm{HDV}} < \lambda^{\mathrm{CRV}}$ and smooth, strictly increasing, strictly convex BPR delays $\tau(x) = 1 + x^2$:
   - Under the malicious strategy $(-1, 0)$ with $q^{\mathrm{CRV}} = 50$, both $\mathbf{h}_1 = (26, 24)$ and $\mathbf{h}_2 = (27, 23)$ satisfy $|\mathbf{h}_1| = |\mathbf{h}_2| = 50$ and map to $G(\mathbf{h}_1) = G(\mathbf{h}_2) = \{(50, 0)\}$.
   - Under the selfish strategy $(0, 1)$ with $q^{\mathrm{CRV}} = 10$, both $\mathbf{h}_1 = (0, 40)$ and $\mathbf{h}_2 = (1, 39)$ satisfy $|\mathbf{h}_1| = |\mathbf{h}_2| = 40$ and map to the same boundary fleet assignment $\{(10, 0)\}$.
3. **Lean counterexamples** ([`MultiUnit.lean`](Papers/arxiv_2506_22966/MultiUnit.lean)):
   - `Papers.arxiv_2506_22966.not_injective_routeFleetAssign_malicious`
   - `Papers.arxiv_2506_22966.not_injective_routeFleetAssign_selfish`
4. **Repaired Lean theorems** ([`MultiUnit.lean`](Papers/arxiv_2506_22966/MultiUnit.lean)):
   - `Papers.arxiv_2506_22966.CRVUnit.subsingleton_multiUnitInverseCRVSet`
   - `Papers.arxiv_2506_22966.subsingleton_multiUnitInverseCRVSet_of_isMultiUnitZeroSumPosDefOp`
   - `Papers.arxiv_2506_22966.CRVUnit.forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign`

---

### 5. Route Linear Dependence and Zero-Sum Degeneracy on the Two-OD Network in Appendix C.4

1. **Source location** (`arXiv:2506.22966v1`, `InverseTheory.tex`, Appendix C.4, lines 1380–1393):
   For two units $u^1 = \{O, D_1, q^1, \{ac, bc\}\}$ and $u^2 = \{O, D_2, q^2, \{ad, bd\}\}$, Appendix C.4 states (noting also a minor subscript typo $t_d = t_d(q^1_2 + q^2_2)$ for $t_d(q^2_1 + q^2_2)$ on line 1383):
   *"In contrast to Appendix C.2 (Network '8'), however, where the routes were linearly dependent, here they are not. Indeed, a simple calculation reveals, that for a general feasible direction $\mathbf{g} = (\gamma^1, -\gamma^1, \gamma^2, -\gamma^2)$, we have $\mathbf{g} \cdot \nabla\mathbf{t}\,\mathbf{g} = (\gamma^1 + \gamma^2)^2(t_c' + t_d')$ which is positive for $\mathbf{g} \neq 0$ and falls into the framework of Theorem 38."*
2. **Note**:
   - The four route incidence rows $(ac, bc, ad, bd)$ satisfy $r_{ac} - r_{bc} - r_{ad} + r_{bd} = 0$, so the routes are linearly dependent.
   - Along any unitwise zero-sum direction $\mathbf{g} = (\gamma^1, -\gamma^1, \gamma^2, -\gamma^2)$, link perturbations on $c$ ($\gamma^1 - \gamma^1 = 0$) and $d$ ($\gamma^2 - \gamma^2 = 0$) vanish identically, leaving $\mathbf{g} \cdot \nabla\mathbf{t}\,\mathbf{g} = (\gamma^1 + \gamma^2)^2(t_a' + t_b')$ rather than $(\gamma^1 + \gamma^2)^2(t_c' + t_d')$.
   - At the nonzero unitwise zero-sum direction $\mathbf{g} = (1, -1, -1, 1)$ ($\gamma^1 = 1, \gamma^2 = -1$), $\gamma^1 + \gamma^2 = 0$, so the quadratic form vanishes and Theorem 38 does not apply at the route level. Indeed, for selfish $(0, 1)$ routing with smooth, strictly increasing, strictly convex delays $\tau_\alpha(x) = 1 + x^2$, unit fleet sizes $(50, 50)$, and total route flow $\mathbf{q} = (100, 100, 100, 100)$, both $(50, 0, 0, 50)$ and $(0, 50, 50, 0)$ are optimal inverse CRV route flows, while the induced CRV link flow $(50, 50, 50, 50)$ is unique by the multi-OD link-additive generalization of Remark 39.
3. **Lean counterexamples** ([`TwoUnitExamples.lean`](Papers/arxiv_2506_22966/TwoUnitExamples.lean)):
   - `Papers.arxiv_2506_22966.routesLinearlyDependent_twoODTwoUnitIncidence`
   - `Papers.arxiv_2506_22966.inner_fderiv_twoODTwoUnit_zeroSum`
   - `Papers.arxiv_2506_22966.not_isMultiUnitZeroSumPosDefOp_twoODTwoUnit`
   - `Papers.arxiv_2506_22966.twoODTwoUnit_selfish_nonunique_route_unique_link`
4. **Repaired Lean theorems** ([`MultiUnit.lean`](Papers/arxiv_2506_22966/MultiUnit.lean), [`TwoUnitExamples.lean`](Papers/arxiv_2506_22966/TwoUnitExamples.lean)):
   - `Papers.arxiv_2506_22966.CRVUnit.subsingleton_image_routeToLink_multiUnitInverseCRVSet` (unique CRV link-flow recovery on multi-unit link-additive networks)
   - `Papers.arxiv_2506_22966.twoODTwoUnit_selfish_nonunique_route_unique_link` (uniqueness of the link flow `vec4 50 50 50 50`)

---

### 6. Strict Convexity Requirement and Mixed-Fleet Nash Equilibrium in Appendix A

1. **Source location** (`arXiv:2506.22966v1`, `InverseTheory.tex`, Appendix A):
   - Example 47 (lines 1027–1042), Proposition 48 (lines 1044–1047), and Remark 49(i) (line 1086) state under convex delays $t_1 = t_2$ that all optimal malicious Stackelberg strategies are boundary mixtures supported on $\{(q^{\mathrm{CRV}}, 0), (0, q^{\mathrm{CRV}})\}$ with mixing probability $p \in (0, 1)$, strictly dominate every pure strategy, and admit no pure-HDV Nash equilibrium (whereas line 1071 inside the proof of Proposition 48 invokes strict convexity of $t_r$).
   - Section A.1 (line 965) states: *"under the reasonable practical assumption of only pure HDV strategies the Nash equilibrium and consequently Nash routing (even for mixed fleet strategies) may not exist, see Example 47."*
2. **Note**:
   - For the smooth, strictly increasing, convex affine BPR delay $\tau(x) = 1 + x$ (`affineBPR`, studied in Appendix B line 1152) with $q^{\mathrm{HDV}} = q^{\mathrm{CRV}} = Q > 0$, every fleet probability measure $p$ on $[0, 1]$ with mean $m$ induces unique Wardrop equilibrium $((1 - m)Q, mQ)$ with identical expected HDV travel time $Q(1 + Q)$; consequently, the pure interior strategy $\delta_{1/2}$ ($(Q/2, Q/2)$, not supported on $\{(Q, 0), (0, Q)\}$) and pure corner strategies $\delta_0, \delta_1$ are all optimal Stackelberg strategies, and $((Q/2, Q/2), (Q/2, Q/2))$ is a pure simultaneous Wardrop–Nash equilibrium. Under strict convexity of $t_r$ on $[0, \infty)$, boundary support, strict mixing $p \in (0, 1)$, and non-existence of pure Wardrop–Nash equilibria all hold.
   - Example 47 rules out simultaneous Nash equilibria only for pure fleet strategies. When mixed fleet strategies are permitted alongside pure HDV Wardrop routing in the symmetric setting of Example 47 ($t_1 = t_2 = t$ continuous, strictly increasing, and convex on $[0, \infty)$), the pair $(\frac{1}{2}\delta_0 + \frac{1}{2}\delta_1, (q^{\mathrm{HDV}}/2, q^{\mathrm{HDV}}/2))$ is a mixed-fleet, pure-HDV simultaneous Wardrop–Nash equilibrium.
3. **Lean counterexamples** ([`StackelbergSymmetric.lean`](Papers/arxiv_2506_22966/StackelbergSymmetric.lean)):
   - `Papers.arxiv_2506_22966.expectedHDVTravelTime_affineBPR_eq`
   - `Papers.arxiv_2506_22966.isMaliciousStackelbergEq_affineBPR_dirac_half`
   - `Papers.arxiv_2506_22966.isPureWardropNashEq_affineBPR_half`
   - `Papers.arxiv_2506_22966.isMixedFleetPureHDVNashEq_symm`
4. **Repaired Lean theorems** ([`Stackelberg.lean`](Papers/arxiv_2506_22966/Stackelberg.lean), [`StackelbergSymmetric.lean`](Papers/arxiv_2506_22966/StackelbergSymmetric.lean)):
   - `Papers.arxiv_2506_22966.exists_cornerMixMeasure_strict_dominates` and `Papers.arxiv_2506_22966.isMaliciousStackelbergEq_supported_on_corners` ([`Stackelberg.lean`](Papers/arxiv_2506_22966/Stackelberg.lean))
   - `Papers.arxiv_2506_22966.isMaliciousStackelbergEq_symm_exists_prob_Ioo` and `Papers.arxiv_2506_22966.isMaliciousStackelbergEq_quadBPR_iff` ([`StackelbergSymmetric.lean`](Papers/arxiv_2506_22966/StackelbergSymmetric.lean))
   - `Papers.arxiv_2506_22966.not_exists_isPureWardropNashEq_malicious` ([`StackelbergSymmetric.lean`](Papers/arxiv_2506_22966/StackelbergSymmetric.lean))

---

### Minor Exposition & Formalization Notes

These routine clarifications make standing assumptions or sign conventions explicit without altering the mathematical content of the paper's results:

- **Zero-sum kernel condition in Proposition 12** (`InverseTheory.tex`, line 325, [`Convexity.lean`](Papers/arxiv_2506_22966/Convexity.lean)): Perturbing $\mathbf{q}^{\mathrm{CRV}}$ by $\varepsilon\mathbf{a}$ within the simplex $|\mathbf{f}| = q^{\mathrm{CRV}}$ requires $\sum_r a_r = 0$ (`Papers.arxiv_2506_22966.exists_ne_mem_routeFleetAssign_of_routeToLink_eq_zero`), which holds automatically for every $\mathbf{a} \in \ker \Lambda$ whenever the network admits a unit origin-destination link cut (`Papers.arxiv_2506_22966.flowSum_eq_zero_of_routeToLink_eq_zero`), as in Network `'8'`.
- **Rayleigh coercivity of the symmetric part in Theorem 22** (`InverseTheory.tex`, lines 504–513, [`InverseTheorem.lean`](Papers/arxiv_2506_22966/InverseTheorem.lean)): Since $\nabla\mathbf{t}(\mathbf{q})$ need not be symmetric under Definition 17, `Papers.arxiv_2506_22966.rayleighModulus` defines $\rho(\nabla\mathbf{t})$ directly as the minimum of the quadratic form $\mathbf{u} \cdot \nabla\mathbf{t}(\mathbf{q})\mathbf{u}$ (equivalently the smallest eigenvalue of the symmetric part $(\nabla\mathbf{t} + \nabla\mathbf{t}^T)/2$) over $|\mathbf{q}| = q$ and $\|\mathbf{u}\|_2 = 1$.
- **Explicit differentiability and strict convexity in Section 3.3 Examples 41–42** (`InverseTheory.tex`, lines 733–738, [`Discrete.lean`](Papers/arxiv_2506_22966/Discrete.lean)): `Papers.arxiv_2506_22966.inverseCRVSet_selfish_two_equiv_routes` includes `DifferentiableAt ℝ t 50` (matching the standing $C^1$ regularity of Theorem 18) for continuous uniqueness at $(9.5, 9.5)$, and `Papers.arxiv_2506_22966.discreteInverseCRVSet_malicious_eq_inverseCRVSet` makes strict convexity of $\tau_r$ and positive residual HDV flows explicit so interior points cannot tie with simplex corners.
- **Link-space vs. two-route spillover sign in Appendix C.3** (`InverseTheory.tex`, lines 1322–1349, [`NetworkExamples.lean`](Papers/arxiv_2506_22966/NetworkExamples.lean)): On $\mathbb{R}^4$, the symmetric part of $\nabla\boldsymbol{\tau}$ for `interdepLinkDelay δ₁ δ₂` is positive definite if and only if $|\delta_1 + \delta_2| < 2$ (`Papers.arxiv_2506_22966.isPosDefOp_fderiv_interdepLinkDelay_iff`), reducing to $\delta_1 + \delta_2 < 2$ under nonnegative spillover $\delta_1 + \delta_2 \ge 0$ (`Papers.arxiv_2506_22966.isPosDefOp_fderiv_interdepLinkDelay_iff_of_nonneg`), whereas on two-route zero-sum directions $(1, -1)$ positive definiteness holds if and only if $\delta_1 + \delta_2 < 2$ for all real $\delta_1, \delta_2$ (`Papers.arxiv_2506_22966.isZeroSumPosDefOp_fderiv_twoRoute_interdepLinkDelay_iff`), exemplified at $\delta_1 = \delta_2 = -2$ (`Papers.arxiv_2506_22966.interdepLinkDelay_neg_two_zeroSumPosDef_not_posDef`).

## Source & Attribution

- **Title**: *Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet assignment theory*
- **Authors**: Grzegorz Jamróz and Rafał Kucharski (Faculty of Mathematics and Computer Science, Jagiellonian University, Kraków, Poland)
- **Copyright**: Copyright © 2025 Grzegorz Jamróz and Rafał Kucharski, retained under the Creative Commons Attribution 4.0 International license. (Original research financed by the European Union within the Horizon Europe Framework Programme, ERC Starting Grant COeXISTENCE no. 101075838.)
- **Source**: https://arxiv.org/abs/2506.22966 (formalized version: `arXiv:2506.22966v1`, dated 2025-06-28; staged source in `InverseTheory.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed under `CC BY 4.0` and provided "as-is" without warranties or representations of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of https://creativecommons.org/licenses/by/4.0/legalcode.
- **Modifications / Adaptation Notice**: These Lean 4 modules ([`Papers/arxiv-2506.22966.lean`](Papers/arxiv_2506_22966/) and `Papers/arxiv-2506.22966/*.lean`), together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2506.22966v1` by translating its mathematical definitions, theorems, examples, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors, Jagiellonian University, the European Union, or the European Research Council Executive Agency is implied.

## Scope

This directory provides a complete, unconditional formalization of all mathematical definitions, propositions, theorems, corollaries, quantitative remarks, and worked network examples across Sections 1–3 and Appendices A–C of `arXiv:2506.22966v1` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, external pillar megatheorems, or conditional open-conjecture hypotheses are used.

All paper declarations reside strictly inside `namespace Papers.arxiv_2506_22966`. Carriers are modeled directly on Mathlib's Euclidean spaces (`EuclideanSpace ℝ R`, `EuclideanSpace ℝ A`), Fréchet and higher derivatives (`HasFDerivAt`, `fderiv`, `ContDiff`), constrained optimization (`IsMinOn`, `IsLocalMinOn`), `{0, 1}` route-link incidence matrices (`Matrix R A ℝ`), Borel probability measures on `ℝ` (`MeasureTheory.Measure ℝ`, `IsProbabilityMeasure`, Bochner set integrals), and zero-sum saddle-point / minimax primitives (`IsSaddlePointOn` from `Mathlib.Order.SaddlePoint` and `GameTheory.maximinValue`, `GameTheory.minimaxValue` from `PaperLib.Optimization.GameTheory.ZeroSum`).

## Module Inventory

| Module | Scope |
|:--- |:--- |
| [`Papers/arxiv-2506.22966.lean`](Papers/arxiv_2506_22966/) | Top-level paper umbrella re-exporting all eleven submodules |
| [`Defs.lean`](Papers/arxiv_2506_22966/Defs.lean) | Feasible route/link flow simplices, parameterized myopic fleet objective $F(\mathbf{h}, \mathbf{f})$, operators $G$, $H = \mathrm{Id} + G$, $\Lambda$, and $\Gamma$, forward stability of strict local minimizers, operator positive definiteness, and social/altruistic/degenerate examples (Sections 1.1–1.3, 2.1–2.2, 3.1, 3.4) |
| [`Convexity.lean`](Papers/arxiv_2506_22966/Convexity.lean) | Separable link-delay convexity/concavity and optimal link-flow uniqueness, altruistic boundary counterexamples at $(1, 0)$, kernel perturbations under linearly dependent routes, and malicious switching discontinuity (Section 2.2) |
| [`BPRConvexity.lean`](Papers/arxiv_2506_22966/BPRConvexity.lean) | Second-derivative formulas and global, feasible-line, and local convexity/concavity regimes for affine, quadratic, and general power-law BPR delays, plus the Remark 35(iv) neither-convex-nor-concave disruptive regime and Appendix B threshold/sign counterexamples (Section 2.2, Appendix B) |
| [`InverseTheorem.lean`](Papers/arxiv_2506_22966/InverseTheorem.lean) | First-order variational inequalities on the simplex, continuous inverse fleet assignment uniqueness for $\lambda^{\mathrm{HDV}} < \lambda^{\mathrm{CRV}}$ (local and global minimizers, ambient and zero-sum positive definiteness), Rayleigh coercivity modulus, and quantitative $C^2$ Lipschitz continuity of $\mathrm{Id} - H^{-1}$ and $H^{-1}$ (Section 3.1) |
| [`Discrete.lean`](Papers/arxiv_2506_22966/Discrete.lean) | Metric-projection recovery bounds for rounded continuous global and local fleet assignments, integer feasible simplices, discrete selfish inverse non-uniqueness vs. continuous uniqueness at $(9.5, 9.5)$, continuous-discrete coincidence for malicious routing, and degenerate discrete operator images (Sections 3.3–3.4) |
| [`LinkAdditive.lean`](Papers/arxiv_2506_22966/LinkAdditive.lean) | Route linear dependence/independence, link-flow invariance of $F$, rank-one route Jacobian decomposition $\nabla \mathbf{t} = \sum_\alpha \tau'_\alpha M_\alpha$, positive semidefiniteness/definiteness criteria, and link-flow inverse uniqueness for linearly dependent routes and dependent link-additive systems (Section 3.1, Appendix C.2) |
| [`NetworkExamples.lean`](Papers/arxiv_2506_22966/NetworkExamples.lean) | Two-route `c-a-d` / `c-b-d` network, four-route Network `'8'` with selfish subcases `(a)` and `(b)`, interdependent cross-link affine delays (including zero-sum vs. ambient definiteness at $\delta_1 = \delta_2 = -2$ and inverse failure at $\delta_1 = 2, \delta_2 = 1$), and Webster–Cobbe signalized intersection delay analysis (Appendix C.1–C.3) |
| [`MultiUnit.lean`](Papers/arxiv_2506_22966/MultiUnit.lean) | CRV-controlled traffic units `CRVUnit`, product-simplex feasible flows, unitwise zero-sum positive definiteness, `CRVUnit`-indexed multi-OD route-level and link-level inverse uniqueness, fiber disjointness of $H$, and fixed-demand non-injectivity of $G$ (Section 3.2) |
| [`TwoUnitExamples.lean`](Papers/arxiv_2506_22966/TwoUnitExamples.lean) | Restricted two-unit, three-link two-unit, and two-OD four-route concrete network topologies, zero-sum quadratic form identity, and route-level non-uniqueness vs. link-level uniqueness (Appendix C.4) |
| [`Stackelberg.lean`](Papers/arxiv_2506_22966/Stackelberg.lean) | Pure and Borel-mixed Wardrop user equilibria, Stackelberg and simultaneous Wardrop–Nash routing definitions, existence and uniqueness of induced mixed Wardrop equilibria, and boundary support of optimal malicious Stackelberg strategies (Appendix A.1, Proposition 48) |
| [`StackelbergSymmetric.lean`](Papers/arxiv_2506_22966/StackelbergSymmetric.lean) | Symmetric two-route malicious Stackelberg vs. myopic routing, Corollary 50 delay-oscillation vs. unbalanced myopic superiority, `quadBPR` characterization, affine strict-convexity sharpness counterexamples, mixed-fleet Nash existence, and zero-sum group-HDV saddle-point coincidence (Appendix A, Example 47, Remark 49, Corollary 50) |

## Section-to-Module Correspondence

| Source Location (`arXiv:2506.22966v1`) | Mathematical Content | Module & Principal Declarations |
|:--- |:--- |:--- |
| Sections 1.1–1.2 & Section 2.1 (Remark 4) | Flow vectors, simplex, parameterized fleet objective $F(\mathbf{h}, \mathbf{f})$, continuity and Lipschitz regularity | [`Defs.lean`](Papers/arxiv_2506_22966/Defs.lean): `Papers.arxiv_2506_22966.flowSum`, `Papers.arxiv_2506_22966.feasibleFlows`, `Papers.arxiv_2506_22966.fleetObj`, `Papers.arxiv_2506_22966.continuous_fleetObj_uncurry`, `Papers.arxiv_2506_22966.lipschitzOnWith_fleetObj` |
| Section 1.3 (Examples 2–3) & Section 3.4 (Examples 43–45) | Social and altruistic inverse non-uniqueness; operator images at $q^{\mathrm{CRV}} = 0$, $\mathbf{q}^{\mathrm{HDV}} = \mathbf{0}$, and $\mathbf{q}^{\mathrm{SO}}$ | [`Defs.lean`](Papers/arxiv_2506_22966/Defs.lean): `Papers.arxiv_2506_22966.sub_mem_routeFleetAssign_social`, `Papers.arxiv_2506_22966.exists_social_nonunique_inverse`, `Papers.arxiv_2506_22966.totalFlowAssign_altruistic_nonunique`, `Papers.arxiv_2506_22966.biUnion_totalFlowAssign_zero_qCRV`, `Papers.arxiv_2506_22966.routeFleetAssign_zero_hdv`, `Papers.arxiv_2506_22966.totalFlowAssign_social_eq_singleton_iff` |
| Section 2.2 (Definitions 5–8, Propositions 9–10) | Operators $G$, $H$, $\Lambda$, $\Gamma$; convexity, compactness, nonemptiness, and singleton link-flow transfer | [`Defs.lean`](Papers/arxiv_2506_22966/Defs.lean): `Papers.arxiv_2506_22966.routeFleetAssign`, `Papers.arxiv_2506_22966.totalFlowAssign`, `Papers.arxiv_2506_22966.routeToLink`, `Papers.arxiv_2506_22966.linkFleetAssign`, `Papers.arxiv_2506_22966.convex_feasibleFlows`, `Papers.arxiv_2506_22966.convex_feasibleLinkFlows`, `Papers.arxiv_2506_22966.routeFleetAssign_nonempty`, `Papers.arxiv_2506_22966.linkFleetAssign_nonempty`, `Papers.arxiv_2506_22966.linkFleetAssign_eq_singleton_of_routeFleetAssign_eq_singleton` |
| Section 2.2 (Proposition 11(i, ii)) | Convexity, concavity, and optimal link-flow uniqueness for independent links; altruistic boundary counterexamples | [`Convexity.lean`](Papers/arxiv_2506_22966/Convexity.lean): `Papers.arxiv_2506_22966.convexOn_fleetObj_indepLinkDelayVec`, `Papers.arxiv_2506_22966.concaveOn_fleetObj_indepLinkDelayVec`, `Papers.arxiv_2506_22966.existsUnique_mem_linkFleetAssign_indepLinkDelayVec`, `Papers.arxiv_2506_22966.existsUnique_mem_linkFleetAssign_altruistic`, `Papers.arxiv_2506_22966.altruistic_linkFleetAssign_nonunique_zero_hdv`, `Papers.arxiv_2506_22966.altruistic_linkFleetAssign_nonunique_affine` |
| Section 2.2 (Proposition 11(iii)), Remark 35(iv) & Appendix B | Second-derivative formulas and convexity/concavity regimes for affine, quadratic, and general BPR delays | [`BPRConvexity.lean`](Papers/arxiv_2506_22966/BPRConvexity.lean): `Papers.arxiv_2506_22966.deriv_deriv_singleLinkObj`, `Papers.arxiv_2506_22966.strictConvexOn_fleetObj_affineBPR`, `Papers.arxiv_2506_22966.convexOn_singleLinkObj_quadBPR_iff`, `Papers.arxiv_2506_22966.not_convexOn_singleLinkObj_quadBPR_quarter`, `Papers.arxiv_2506_22966.not_concaveOn_singleLinkObj_quadBPR_quarter`, `Papers.arxiv_2506_22966.convexOn_fleetObj_quadBPR_line`, `Papers.arxiv_2506_22966.strictConvexOn_fleetObj_bprDelay`, `Papers.arxiv_2506_22966.deriv_deriv_singleLinkObj_bprDelay_pos_iff` |
| Section 2.2 (Proposition 12, Example 13, Definition 14, Proposition 15, Corollary 16) | Multi-valuedness under linearly dependent routes; malicious switching discontinuity at $(25, 25)$; stability of strict local minimizers | [`Convexity.lean`](Papers/arxiv_2506_22966/Convexity.lean): `Papers.arxiv_2506_22966.exists_ne_mem_routeFleetAssign_of_routeToLink_eq_zero`, `Papers.arxiv_2506_22966.triangle_dependent_routes_singleton_assign`, `Papers.arxiv_2506_22966.routeFleetAssign_malicious_symm`, `Papers.arxiv_2506_22966.not_continuousWithinAt_malicious_selection`; [`Defs.lean`](Papers/arxiv_2506_22966/Defs.lean): `Papers.arxiv_2506_22966.IsStrictLocalFleetMin`, `Papers.arxiv_2506_22966.eventually_norm_sub_lt_of_mem_restrictedRouteFleetAssign`, `Papers.arxiv_2506_22966.routeFleetAssign_tendsto_of_eq_singleton` |
| Section 3.1 (Definition 17, Theorem 18, Corollary 19, Remarks 20–21) | Non-symmetric positive definiteness; continuous inverse uniqueness for $\lambda^{\mathrm{HDV}} < \lambda^{\mathrm{CRV}}$ (local/global and zero-sum directions) | [`Defs.lean`](Papers/arxiv_2506_22966/Defs.lean): `Papers.arxiv_2506_22966.IsPosDefOp`, `Papers.arxiv_2506_22966.IsZeroSumPosDefOp`, `Papers.arxiv_2506_22966.inner_eq_inner_symmPart`; [`InverseTheorem.lean`](Papers/arxiv_2506_22966/InverseTheorem.lean): `Papers.arxiv_2506_22966.eq_of_mem_localRouteFleetAssign_sub`, `Papers.arxiv_2506_22966.subsingleton_inverseCRVSet`, `Papers.arxiv_2506_22966.subsingleton_inverseHDVSet`, `Papers.arxiv_2506_22966.subsingleton_inverse_selfish`, `Papers.arxiv_2506_22966.subsingleton_inverse_malicious`, `Papers.arxiv_2506_22966.subsingleton_inverse_disruptive` |
| Section 3.1 (Theorem 22, Remark 23) | Quantitative Lipschitz stability and continuity of $\mathrm{Id} - H^{-1}$ and $H^{-1}$ on total-flow slices | [`InverseTheorem.lean`](Papers/arxiv_2506_22966/InverseTheorem.lean): `Papers.arxiv_2506_22966.rayleighModulus`, `Papers.arxiv_2506_22966.inverseLipConst`, `Papers.arxiv_2506_22966.norm_sub_le_of_mem_inverseCRVSet`, `Papers.arxiv_2506_22966.lipschitzOnWith_inverseCRVOp`, `Papers.arxiv_2506_22966.lipschitzOnWith_inverseHDVOp`, `Papers.arxiv_2506_22966.continuousOn_inverseCRVOp`, `Papers.arxiv_2506_22966.malicious_switching_continuous_inverse` |
| Section 3.1 (Definitions 24–25, Propositions 26–27, Theorem 28, Definition 29, Theorem 31, Corollary 32) | Link-additive objective invariance, rank-one Jacobian decomposition, PSD/PD criteria, and link-flow inverse uniqueness | [`LinkAdditive.lean`](Papers/arxiv_2506_22966/LinkAdditive.lean): `Papers.arxiv_2506_22966.RoutesLinearlyIndependent`, `Papers.arxiv_2506_22966.fleetObj_indepLinkRouteDelay_congr`, `Papers.arxiv_2506_22966.fderiv_indepLinkRouteDelay`, `Papers.arxiv_2506_22966.inner_fderiv_indepLinkRouteDelay_nonneg`, `Papers.arxiv_2506_22966.isPosDefOp_fderiv_indepLinkRouteDelay_iff`, `Papers.arxiv_2506_22966.routeToLink_eq_of_mem_localRouteFleetAssign_indepLinkRouteDelay`, `Papers.arxiv_2506_22966.routeToLink_eq_of_same_total_linkFlow`, `Papers.arxiv_2506_22966.subsingleton_inverse_linkFleetAssign`, `Papers.arxiv_2506_22966.isPosDefOp_fderiv_indepLinkDelayVec_iff` |
| Section 3.2 (Definitions 36–37, Theorem 38, Remark 39) | Multi-unit / multi-OD fleet assignment operators and route-level / link-level inverse uniqueness | [`MultiUnit.lean`](Papers/arxiv_2506_22966/MultiUnit.lean): `Papers.arxiv_2506_22966.CRVUnit`, `Papers.arxiv_2506_22966.multiUnitFeasibleFlows`, `Papers.arxiv_2506_22966.IsMultiUnitZeroSumPosDefOp`, `Papers.arxiv_2506_22966.CRVUnit.subsingleton_multiUnitInverseCRVSet`, `Papers.arxiv_2506_22966.CRVUnit.forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign`, `Papers.arxiv_2506_22966.CRVUnit.subsingleton_image_routeToLink_multiUnitInverseCRVSet`, `Papers.arxiv_2506_22966.subsingleton_inverse_multiUnitLinkFleetAssign` |
| Sections 3.3–3.4 (Proposition 40, Examples 41–42) | Rounded-continuous metric projection error bounds; discrete selfish non-uniqueness vs. malicious corner coincidence; discrete degenerate regimes | [`Discrete.lean`](Papers/arxiv_2506_22966/Discrete.lean): `Papers.arxiv_2506_22966.discrete_inverse_error_bound`, `Papers.arxiv_2506_22966.discrete_inverse_error_bound_inverseHDVOp`, `Papers.arxiv_2506_22966.discrete_local_inverse_error_bound`, `Papers.arxiv_2506_22966.inverseCRVSet_selfish_two_equiv_routes`, `Papers.arxiv_2506_22966.discreteRouteFleetAssign_selfish_two_equiv_routes`, `Papers.arxiv_2506_22966.discreteInverseCRVSet_malicious_eq_inverseCRVSet` |
| Appendix A.1 (Definition 46, Proposition 48) | Pure and mixed Wardrop/Stackelberg/Nash equilibria, mixed Wardrop existence/uniqueness, and boundary support | [`Stackelberg.lean`](Papers/arxiv_2506_22966/Stackelberg.lean): `Papers.arxiv_2506_22966.IsWardropUE`, `Papers.arxiv_2506_22966.IsMaliciousStackelbergEq`, `Papers.arxiv_2506_22966.existsUnique_isMixedWardropUE`, `Papers.arxiv_2506_22966.exists_cornerMixMeasure_strict_dominates`, `Papers.arxiv_2506_22966.isMaliciousStackelbergEq_supported_on_corners`, `Papers.arxiv_2506_22966.exists_isMaliciousStackelbergEq` |
| Appendix A (Example 47, Remark 49, Corollary 50) | Strict mixing, `quadBPR` equilibrium, Corollary 50 delay oscillation vs. myopic routing, pure Nash non-existence, affine sharpness, and zero-sum saddle point | [`StackelbergSymmetric.lean`](Papers/arxiv_2506_22966/StackelbergSymmetric.lean): `Papers.arxiv_2506_22966.isMaliciousStackelbergEq_symm_exists_prob_Ioo`, `Papers.arxiv_2506_22966.isMaliciousStackelbergEq_quadBPR_iff`, `Papers.arxiv_2506_22966.route_delay_oscillation_stackelberg_vs_myopic`, `Papers.arxiv_2506_22966.not_exists_isPureWardropNashEq_malicious`, `Papers.arxiv_2506_22966.isMixedFleetPureHDVNashEq_symm`, `Papers.arxiv_2506_22966.stackelberg_nash_coincidence`, `Papers.arxiv_2506_22966.isSaddlePointOn_expectedHDVTravelTime_symm` |
| Appendix C.1–C.3 (Network '8', Proposition 51) | Two-route network, Network `'8'` subcases `(a)` and `(b)`, interdependent affine delays, Webster–Cobbe intersection delay | [`NetworkExamples.lean`](Papers/arxiv_2506_22966/NetworkExamples.lean): `Papers.arxiv_2506_22966.subsingleton_inverseCRVSet_twoRouteIncidence`, `Papers.arxiv_2506_22966.fderiv_network8_row_sum`, `Papers.arxiv_2506_22966.network8_selfish_case_a`, `Papers.arxiv_2506_22966.network8_selfish_case_b`, `Papers.arxiv_2506_22966.isZeroSumPosDefOp_fderiv_twoRoute_interdepLinkDelay_iff`, `Papers.arxiv_2506_22966.interdepLinkDelay_neg_two_zeroSumPosDef_not_posDef`, `Papers.arxiv_2506_22966.nonunique_inverse_interdepLinkDelay_two_one`, `Papers.arxiv_2506_22966.subsingleton_inverse_linkFleetAssign_websterDelay`; [`LinkAdditive.lean`](Papers/arxiv_2506_22966/LinkAdditive.lean): `Papers.arxiv_2506_22966.routesLinearlyDependent_of_card_lt` |
| Appendix C.4 (Two-OD and Two-Unit Networks) | Restricted two-unit, three-link two-unit, and two-OD two-unit networks | [`TwoUnitExamples.lean`](Papers/arxiv_2506_22966/TwoUnitExamples.lean): `Papers.arxiv_2506_22966.subsingleton_multiUnitInverseCRVSet_restrictedTwoUnit`, `Papers.arxiv_2506_22966.subsingleton_multiUnitInverseCRVSet_threeLinkTwoUnit`, `Papers.arxiv_2506_22966.inner_fderiv_twoODTwoUnit_zeroSum`, `Papers.arxiv_2506_22966.twoODTwoUnit_selfish_nonunique_route_unique_link` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2506_22966'
lake exe module-system 'Papers.arxiv_2506_22966'
```
