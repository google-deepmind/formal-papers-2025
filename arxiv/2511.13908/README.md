# Delsarte-Type Extremal Problems and Convolution Roots on Homogeneous Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### Mathematical Notes and Errata for `arXiv:2511.13908v1`

This document records six mathematical clarifications and edge-case refinements encountered while formalizing Mita D. Ramabulana, *"Delsarte-type extremal problems and convolution roots on homogeneous spaces"* (`arXiv:2511.13908v1`, *Journal of Fourier Analysis and Applications*, DOI: `10.1007/s00041-026-10251-5`). None of these affect the main thrust of the paper's arguments; in each case, we formalize both a concrete witness showing why the literal wording needs adjustment and the sharp amended statement intended by the paper's proofs.

---

### 1. Equivariance vs. Invariance of $\operatorname{supp}_g \Phi$ (`main.tex:253–256, 387`)

- **Paper statement**: For a kernel $\Phi : G/K \times G/K \to \mathbb{C}$ and $g \in G$, `main.tex:253` defines $\operatorname{supp}_g \Phi := \overline{\{x \in G : \Phi(gK, xK) \neq 0\}}$, and `main.tex:255` states that when $\Phi$ is $G$-invariant, $\operatorname{supp}_g \Phi = \operatorname{supp}_h \Phi$ for all $g, h \in G$, thereafter writing $\operatorname{supp}\Phi$ without subscript (`main.tex:256, 387, 396`).
- **Clarification**: Because $G$-invariance gives $\Phi(gK, xK) = \Phi(eK, g^{-1}xK)$, the set $\{x \in G : \Phi(gK, xK) \neq 0\} = g \cdot \{y \in G : \Phi(eK, yK) \neq 0\}$ translates on the left by $g$ rather than remaining independent of $g$. Thus $\operatorname{supp}_g \Phi = g \cdot \operatorname{supp}_e \Phi$. While Theorem 6(ii) states the pointwise sign equivalence $\Phi(K, gK) \le 0 \iff \varphi(g) \le 0$ and $\Phi(K, gK) \ge 0 \iff \varphi(g) \ge 0$ for $\varphi(x) = \Phi(eK, xK)$, the support equality $\operatorname{supp}\Phi_\pm = \operatorname{supp}\varphi_\pm$ used in Theorem 7 requires anchoring $\operatorname{supp}\Phi := \operatorname{supp}_e \Phi$.
- **Lean formalization (`Correspondence.lean`)**:
  - Non-vacuity and counterexample on $G = \mathbb{Z}^\times$, $K = \perp$: `nonvacuous_standing_kernelSupportAt` and `exists_P1G_quot_kernelSupportAt_ne` construct $\Phi \in P_1^G(\mathbb{Z}^\times / \perp)$ with $\operatorname{supp}_1 \Phi = \{1\} \neq \{-1\} = \operatorname{supp}_{-1} \Phi$.
  - Sharp equivariance and anchored definition: `kernelSupport K Φ := kernelSupportAt K Φ 1` in `Defs.lean`, together with `IsGInvariantKernel.kernelSupportAt_eq_smul` ($\operatorname{supp}_g \Phi = g \cdot \operatorname{supp}_1 \Phi$), Theorem 6(ii)'s pointwise sign equivalence (`support_sign_iff`), and the anchored support equality $\operatorname{supp}\Phi_\pm = \operatorname{supp}\varphi_\pm$ (`kernelSupport_posNegPart_eq_tsupport`).

---

### 2. Unimodularity in Pier's Theorem 8.9(ii') (`main.tex:499, 554`)

- **Paper statement**: In `main.tex:499` and at the start of the proof of Theorem 11 (`main.tex:554`), Pier [Theorem 8.9] is cited for the assertion that on an amenable locally compact group $G$, every integrable positive definite function $f \in L^1(G) \cap P(G)$ satisfies $\int_G f(g)\,d\mu(g) \ge 0$ with respect to left Haar measure $\mu$.
- **Clarification**: Pier's characterization of amenability via positive definite functions weights the integral by $\Delta_G^{-1/2}$ (so $(h * h^\sharp)(x) = \int_G h(y)\overline{h(x^{-1}y)}\,d\mu(y)$ integrates to $|\int_G h\,\Delta_G^{-1/2}\,d\mu|^2$ only when $\Delta_G \equiv 1$, whereas $\int_G (h * \check{h})(x)\,d\mu(x) = (\int_G h\,d\mu)(\int_G h(z^{-1})\,d\mu(z))$ can be strictly negative when $G$ is non-unimodular). On the groups appearing in Theorems 11, 17, and 18, $G$ actually *is* unimodular whenever it admits a $K$-bi-invariant finite-measure neighborhood $U$ of $1$ with $U^{-1} = U$ (since $\mu(U) = \mu(U^{-1})$ forces $G$ to be unimodular, or more generally via `QuotientCompactHaar.lean`), and moreover Theorem 11 does not even require amenability because $\mathcal{C}_G^K(U, V) > 0$ already provides a maximizing sequence with uniformly positive integrals.
- **Lean formalization (`AmenableNegativeIntegral.lean`, `ExtremalSigmaCompact.lean`)**:
  - Non-vacuity and counterexample on the amenable $\sigma$-compact locally compact dyadic affine group `DyadicAffReal` ($\mathbb{Z} \ltimes_{2^n} \mathbb{R}$): `nonvacuous_pier_8_9_hypotheses` and `exists_integrable_P1_GK_integral_neg_amenable` construct a compactly supported $f \in P_1(\mathrm{DyadicAffReal}, \perp) \cap L^1(\mu)$ with $\int f\,d\mu < 0$.
  - Theorem 11 (`Ksigmacompactcase` in `ExtremalSigmaCompact.lean`) and Theorems 17–18 (`generalKtheorem`, `generalKtheorem_quot` in `ExtremalExistence.lean`) avoid Pier's inequality altogether using $0 < \mathcal{C}_G^K(U, V)$, holding on arbitrary locally compact Hausdorff groups without assuming amenability.

---

### 3. Closedness of $V$ in Theorem 11 (`main.tex:550–552, 569`)

- **Paper statement**: Theorem 11 (`main.tex:550–552`) states that an extremal function for $\mathcal{C}_G^K(U, V)$ exists when $U$ is a closed $K$-bi-invariant neighborhood of $e_G$ of finite Haar measure and $V$ is a $K$-bi-invariant subset of $G$ (without stating that $V$ is closed). By contrast, Theorem 17 (`main.tex:699`) and Theorem 18 (`main.tex:712`) explicitly assume both $U$ and $V$ are closed, and the proof of Theorem 11 explicitly uses closedness of $V$ at `main.tex:569` (asserting that $G \setminus V$ is open so continuous test functions compactly supported in $G \setminus V$ detect nonnegativity of the weak-$L^2$ limit outside $V$).
- **Clarification**: Without `IsClosed V`, a maximizing sequence in $\mathcal{F}_G^K(U, V)$ can concentrate negative values arbitrarily close to $\partial V \setminus V$; its limit then has negative values on $\partial V \setminus V$ and fails $\operatorname{supp}(\varphi_-) \subseteq V$.
- **Lean formalization (`ExtremalCounterexamples.lean`, `ExtremalSigmaCompact.lean`)**:
  - Non-vacuity and counterexample on the compact abelian group $G = (\mathrm{Fin}\,5 \to \mathbb{Z}^\times) \times \mathbb{T}$ with $K = \perp$: `nonvacuous_theorem11_without_isClosed_V` and `not_exists_extremal_without_isClosed_V` show that for closed $U = \{(x, z) : |x| \le 2 \text{ and } \operatorname{Re} z \ge 0\}$ and open non-closed $V = \{(x, z) : \operatorname{Re} z > 0\}$, $\mathcal{C}_G^\perp(U, V) = 1/16$ and no function in $\mathcal{F}_G^\perp(U, V)$ attains $1/16$.
  - Sharp amended statement: `Ksigmacompactcase` in `ExtremalSigmaCompact.lean` includes `(hV_closed : IsClosed V)`, matching line 569 of the proof and Theorems 17–18.

---

### 4. Antipodal Endpoint $c = \pi$ in the Spherical Turán Reduction (`main.tex:82–86, 448–452, 715–716`)

- **Paper statement**: In `main.tex:82–86`, $\Psi_{\mathbb{S}^d}(c)$ consists of isotropic positive definite profiles $\psi$ with $\psi(0) = 1$ and $\psi(t) = 0$ for $t \in [c, \pi]$, defining $\mathcal{T}_{\mathbb{S}^d}(c)$ for $0 < c \le \pi$. In `main.tex:448–452`, the spherical cap neighborhood is defined as $U_c := \{g \in \mathrm{SO}(d+1) : d(x_0, gx_0) \le c\}$, claiming $\mathcal{T}_{\mathrm{SO}(d+1)/\mathrm{SO}(d)}(U_c) = \mathcal{T}_{\mathbb{S}^d}(c)$.
- **Clarification**: For $0 < c < \pi$, a continuous profile $\psi$ satisfies $\operatorname{supp}\Phi \subseteq U_c$ if and only if $\psi(t) = 0$ on $[c, \pi]$ (since $(c, \pi]$ is dense in $[c, \pi]$), so the two constants coincide. At the degenerate antipodal endpoint $c = \pi$, however, $[c, \pi] = \{\pi\}$ has empty interior on $\mathbb{S}^d$ ($d \ge 1$): $U_\pi = \mathrm{SO}(d+1)$ imposes no support restriction at all (giving $\mathcal{T}_{\mathrm{SO}(d+1)/\mathrm{SO}(d)}(U_\pi) = 1$ via $\Phi \equiv 1$), whereas $\Psi_{\mathbb{S}^d}(\pi)$ still enforces the pointwise antipodal zero condition $\psi(\pi) = 0$ (giving $\mathcal{T}_{\mathbb{S}^d}(\pi) = 1/2$, uniquely attained up to odd spherical harmonics by $\psi(t) = \frac{1 + \cos t}{2}$). Consequently, Corollary 19 (existence of an extremal function for $\mathcal{T}_{\mathbb{S}^d}(c)$) holds for all $0 < c \le \pi$.
- **Lean formalization (`SphereTuran.lean`)**:
  - Exact identification for $0 < c < \pi$: `T_quot_sphereCapSet_eq_TuranSphere`.
  - Endpoint discrepancy at $c = \pi$ ($d \ge 1$): `nonvacuous_sphereCap_endpoint_pi`, `T_quot_sphereCapSet_pi` ($= 1$), `TuranSphere_pi_eq_half` ($= 1/2$), and `sphereCap_endpoint_pi_discrepancy` ($1 \neq 1/2$).
  - Corollary 19 for all $1 \le d$ and $0 < c \le \pi$: `exists_extremal_TuranSphere`.

---

### 5. Integral vs. Pointwise Positive Definiteness in Theorem 21 (`main.tex:770–778`)

- **Paper statement**: Theorem 21 (`main.tex:770–772`) states that for a compact Gelfand pair $(G, K)$ and any continuous positive definite $K$-bi-invariant function $f : G \to \mathbb{R}$, there exists a positive definite $K$-bi-invariant function $g \in L^2(G)$ such that $f = g * g$.
- **Clarification**: In Section 2 (`main.tex:152–159`), "positive definite" is defined pointwise via finite-matrix inequalities $\sum_{i,j} c_i \overline{c_j} g(x_j^{-1} x_i) \ge 0$. Any function $g$ satisfying pointwise positive definiteness is automatically bounded on $G$ ($|g(x)| \le g(e_G)$). However, the spectral square root constructed in the proof of Theorem 21 (`main.tex:774–778`, extracting square roots $\sqrt{\hat{f}(\pi)}$ of the rank-one spherical Fourier coefficients in the $L^2$ Peter–Weyl series) need not be bounded: when $\hat{f}(n) \asymp n^{-2}$ on $G = \mathbb{T}$, the convolution root has Fourier coefficients $\hat{g}(n) \asymp n^{-1}$ and diverges logarithmically at the identity, so no pointwise positive definite $g \in L^2(G)$ satisfies $f = g * g$. Instead, $g \in L^2(G)$ is **integrally positive definite** ($\int_G \int_G \overline{\varphi(y)}\varphi(x)g(y^{-1}x)\,d\mu(x)\,d\mu(y) \ge 0$ for all $\varphi \in C(G)$), matching Ziegel's notion of positive definiteness for $L^2$ kernels (`main.tex:732`, [Ziegel, Theorem 3.2]).
- **Lean formalization (`ConvolutionRootCounterexamples.lean`, `ConvolutionRoots.lean`)**:
  - Non-vacuity and counterexample to pointwise positive definiteness on $(\mathrm{Multiplicative}(\mathrm{AddCircle}\,1), \perp)$: `nonvacuous_theorem21_pointwise_counterexample` and `not_exists_isPositiveType_L2_conv_root` prove that `harmonicCirclePD` ($f(x) = \sum_{k \ge 1} k^{-2} \cos(2\pi k x)$) belongs to $P(G, \perp)$ yet admits no `Group.IsPositiveType` / `IsRealPositiveDefinite` root $g \in L^2(G)$ with $g * g = f$.
  - Sharp amended Theorem 21: `exists_L2_biInvariant_conv_root` and `exists_L2_biInvariant_conv_root_complex` establish existence of a Borel-measurable, everywhere $K$-bi-invariant, symmetric ($g(x^{-1}) = g(x)$), integrally positive definite (`IsIntegrallyPDGroup`) root $g \in L^2(G)$ satisfying $f(x) = (g * g)(x)$ for every $x \in G$.

---

### 6. $G$-Invariance of $\Phi$ and Integral Positive Definiteness of $\Psi$ in Corollary 22 (`main.tex:780–782`)

- **Paper statement**: Corollary 22 (`main.tex:780–782`) states that for a compact Gelfand pair $(G, K)$ and any continuous positive definite kernel $\Phi : G/K \times G/K \to \mathbb{R}$, there exists a $G$-invariant positive definite kernel $\Psi \in L^2(G/K \times G/K)$ such that $\Phi = \Psi * \Psi$.
- **Clarification**: Two adjustments are needed:
  1. **Missing hypothesis `IsGInvariantKernel Φ`**: By Lemma 4 (`G_invconv`), if $\Psi$ is $G$-invariant then $\Psi * \Psi$ is necessarily $G$-invariant; hence a non-$G$-invariant continuous positive definite kernel $\Phi$ (such as $\Phi(x, y) = \cos(2\pi x)\cos(2\pi y)$ on $\mathbb{T}/\perp$) cannot equal $\Psi * \Psi$ for any $G$-invariant kernel $\Psi$. Moreover, Theorem 3 (`correspondence`) only applies to $G$-invariant kernels $\Phi \in P^G(G/K)$.
  2. **Integral vs. pointwise positive definiteness of $\Psi$**: Just as in Theorem 21, pulling back along $G \simeq G/\perp$ shows that $\Psi \in L^2(G/K \times G/K)$ satisfies integral positive definiteness (`IsIntegrallyPDKernel`) rather than pointwise `IsPDKernel` in general.
- **Lean formalization (`HomogeneousConvolutionRoots.lean`)**:
  - Counterexample without $G$-invariance of $\Phi$: `not_exists_GInvariant_conv_root_without_GInvariance`.
  - Counterexample to pointwise `IsPDKernel` regularity of $\Psi$: `not_exists_isPDKernel_L2_GInvariant_conv_root`.
  - Sharp amended Corollary 22: `exists_L2_GInvariant_kernel_conv_root` proves that every $\Phi \in P^G(G/K)$ admits a symmetric, $G$-invariant, Borel-measurable, integrally positive definite (`IsIntegrallyPDKernel`) root $\Psi \in L^2(G/K \times G/K)$ satisfying $\Phi(p, q) = (\Psi * \Psi)(p, q)$ for all $p, q \in G/K$, from which Theorem 20 (`ziegel_sphere_conv_root`) follows on $\mathbb{S}^d$.

## Source & Attribution

- **Title**: *Delsarte-Type Extremal Problems and Convolution Roots on Homogeneous Spaces*
- **Author(s)**: Mita D. Ramabulana
- **Copyright**: Copyright © 2025 Mita D. Ramabulana (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.13908 (`arXiv:2511.13908v1`), published in *Journal of Fourier Analysis and Applications* (DOI: https://doi.org/10.1007/s00041-026-10251-5).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Overview

This directory contains a complete Lean 4 formalization (in `namespace Papers.arxiv_2511_13908`, exported via `Papers/arxiv_2511_13908.lean`) of Mita D. Ramabulana's paper *"Delsarte-type extremal problems and convolution roots on homogeneous spaces"*. All definitions, lemmas, propositions, theorems, and corollaries are proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The paper connects two classical themes in harmonic analysis on locally compact groups $G$ with a compact subgroup $K$:

1. **Delsarte and Turán extremal problems on homogeneous spaces $G/K$**: Given $K$-bi-invariant subsets $U, V \subseteq G$ with $U$ a finite-measure neighborhood of the identity, one seeks to maximize the quotient integral $\int_{G/K} \Phi(xK, yK)\,d\nu(yK)$ over continuous, normalized, $G$-invariant positive definite kernels $\Phi$ on $G/K$ whose positive and negative parts have supports in $U$ and $V$, respectively. Via an explicit bijective correspondence $J$ between $K$-bi-invariant positive definite functions on $G$ and $G$-invariant positive definite kernels on $G/K$, the homogeneous problem is shown to be equivalent to a $K$-bi-invariant extremal problem on $G$. Using double $K$-averaging, weak compactness in $L^2(G)$, Mazur's lemma, representation of bounded integrally positive definite functions by continuous positive definite functions, and reduction to $\sigma$-compact open subgroups, the paper establishes the existence of extremal functions and kernels in full generality, recovering existence of extremizers for the spherical Turán problem $\mathcal{T}_{\mathbb{S}^d}(c)$ on unit spheres $\mathbb{S}^d \cong \mathrm{SO}(d+1)/\mathrm{SO}(d)$.
2. **Convolution square roots on compact Gelfand pairs**: On any compact Gelfand pair $(G, K)$, the Peter–Weyl and Bochner–Godement decomposition diagonalizes $K$-bi-invariant continuous positive definite functions into rank-at-most-one positive operators on $K$-fixed subspaces of irreducible representations. Extracting operator square roots produces symmetric $K$-bi-invariant $L^2(G)$ convolution square roots and, via $J$, symmetric $G$-invariant $L^2(G/K \times G/K)$ kernel convolution square roots, specializing on $(\mathrm{SO}(d+1), \mathrm{SO}(d))$ to Ziegel's spherical convolution-root theorem on $\mathbb{S}^d$.

---

## Module Architecture

### Paper Modules (`Papers/arxiv_2511_13908/`)

- **`Defs.lean`**: Core operators (`groupConv`, `groupConvReal`, `groupSharp`, `kAverage`, `kernelConv`, `sphereConv`), function and kernel cones (`P_GK`, `P1_GK`, `P_GK_complex`, `PG_quot`, `PG_quotComplex`, `P1G_quot`), support notions (`kernelSupportAt`, `kernelSupport`), the correspondence maps `J` (`kernelOfBiInvariant`) and `J⁻¹` (`biInvariantOfKernel`), Gelfand pairs and spherical functions (`IsGelfandPair`, `IsSphericalFunction`, `sphericalTransform`), and the Delsarte/Turán constants (`C_quot`, `T_quot`, `C_GK`, `T_GK`, `TuranSphere`).
- **`SphericalCharacters.lean`**: Preliminary harmonic analysis (Section 2), including `L²` autocorrelation continuity and positive definiteness (`autocorrelation`, `autocorrelation_real`) and van Dijk's Theorem 6.1.7 (`dijk_6_1_7`) characterizing nontrivial algebra characters of $L^1(G)^\natural$ via bounded spherical functions.
- **`Correspondence.lean`**: Bijective correspondence $J$ (Theorem 3: `correspondence_complex`, `correspondence_real`), $G$-invariance of kernel convolution (Lemma 4: `G_invconv`), convolution preservation under $J$ on Gelfand pairs (Theorem 5: `preservesconvolution`), transfer of diagonal normalization, sign supports, and quotient integrals (Theorem 6: `support_diag_one_iff`, `support_sign_iff`, `support_integral_eq_real`, `support_integral_eq_complex`), and equality of group and quotient Delsarte/Turán constants (Theorem 7: `turanconstants`; Corollary 8: `turanconstants_turan`).
- **`ExtremalSigmaCompact.lean`**: Double $K$-averaging on $C_c(G, \mathbb{R})$ (Lemma 9: `Ksymmetrisation`), Mazur's lemma (Lemma 10: `mazur`), and existence of extremal functions on $\sigma$-compact locally compact Hausdorff groups when $U$ and $V$ are closed (Theorem 11: `Ksigmacompactcase`).
- **`ExtremalExistence.lean`**: Preservation of $K$-bi-invariance and admissibility under restriction to and trivial extension from open subgroups $H \ge K$ (Lemmas 12–14: `restrictextendKbi_restrict`, `restrictextendKbi_extend`, `extensionlemma`, `restrictionlemma`), $\sigma$-compact open subgroup containment of $\sigma$-finite sets (Lemma 15: `sigma_compact_lemma`), reduction of $\mathcal{C}_G^K(U, V)$ to open subgroups (Lemma 16: `Kreduction`), and general existence of extremal functions and kernels (Theorem 17: `generalKtheorem`; Theorem 18: `generalKtheorem_quot`).
- **`AmenableNegativeIntegral.lean`**: Construction of the non-unimodular amenable dyadic affine group `DyadicAffReal` ($\mathbb{Z} \ltimes \mathbb{R}$) and a compactly supported positive definite function with strictly negative left Haar integral (`exists_integrable_P1_GK_integral_neg_amenable`), clarifying the unimodularity hypothesis in Pier's Theorem 8.9(ii').
- **`ExtremalCounterexamples.lean`**: Explicit counterexample on $(\mathrm{Fin}\,5 \to \mathbb{Z}^\times) \times \mathbb{T}$ (`not_exists_extremal_without_isClosed_V`) demonstrating that `IsClosed V` cannot be omitted in Theorem 11.
- **`SphereTuran.lean`**: Equivariant homeomorphism and measure-preserving identification $\mathrm{SO}(d+1)/\mathrm{SO}(d) \cong \mathbb{S}^d$ (`quotEquivSphere`, `map_quotEquivSphere_quotMeasure`), identification $\mathcal{T}_{\mathrm{SO}(d+1)/\mathrm{SO}(d)}(U_c) = \mathcal{T}_{\mathbb{S}^d}(c)$ for $0 < c < \pi$ (`T_quot_sphereCapSet_eq_TuranSphere`), analysis of the antipodal endpoint $c = \pi$ (`sphereCap_endpoint_pi_discrepancy`), and existence of extremal profiles for $\mathcal{T}_{\mathbb{S}^d}(c)$ for all $1 \le d$ and $0 < c \le \pi$ (Corollary 19: `exists_extremal_TuranSphere`).
- **`GelfandConvolution.lean`**: Equivalence of `IsGelfandPair (haarProb G) K` with `TauCeti.IsCompactGelfandPair G K`, proof that $(\mathrm{SO}(d+1), \mathrm{SO}(d))$ is a compact Gelfand pair for all $d \ge 0$ (`isCompactGelfandPair_specialOrthogonal_sphereStabilizer`), integral positive definiteness (`IsIntegrallyPDGroup`, `IsIntegrallyPDKernel`), and continuity and Fourier multiplicativity of $L^2$ group convolution (`continuous_and_fourierOp_groupConv_of_memLp_two`).
- **`ConvolutionRootCounterexamples.lean`**: Counterexample on $(\mathrm{Multiplicative}(\mathrm{AddCircle}\,1), \perp)$ (`not_exists_isPositiveType_L2_conv_root`) showing that continuous positive definite functions need not admit pointwise positive definite (`Group.IsPositiveType`) $L^2$ convolution square roots.
- **`ConvolutionRoots.lean`**: Sharp $L^2$ integrally positive-definite convolution square root theorem on compact Gelfand pairs (Theorem 21: `exists_L2_biInvariant_conv_root`, `exists_L2_biInvariant_conv_root_complex`).
- **`HomogeneousConvolutionRoots.lean`**: Sharp $L^2$ integrally positive-definite convolution square roots for $G$-invariant positive definite kernels on compact homogeneous spaces (Corollary 22: `exists_L2_GInvariant_kernel_conv_root`, along with counterexamples `not_exists_GInvariant_conv_root_without_GInvariance` and `not_exists_isPDKernel_L2_GInvariant_conv_root`) and Ziegel's spherical convolution-root theorem on $\mathbb{S}^d$ for all $d \ge 0$ (Theorem 20: `ziegel_sphere_conv_root`).

### Supporting Reusable Library Additions (`PaperLib/`)

- **`PaperLib/GroupTheory/Amenable/OpenSubgroup.lean`**: Closed-subgroup inheritance of amenability on discrete groups and open-subgroup inheritance of topological amenability (`TauCeti.Amenable.of_isOpen`).
- **`PaperLib/MeasureTheory/Group/QuotientCompactHaar.lean`**: Invariant pushforward Haar measure on $G/K$ for a compact subgroup $K \le G$, Weil's integration formula for right-$K$-invariant functions, and automatic unimodularity of groups admitting a $K$-bi-invariant finite-measure neighborhood of $1$.
- **`PaperLib/Analysis/HarmonicAnalysis/IntegrallyPositiveDefinite.lean`**: $L^2$ autocorrelation continuity/positive definiteness (Folland Corollary 3.16) and a.e. representation of bounded integrally positive definite functions by continuous functions of positive type (Folland Proposition 3.35).

---

## Statement-by-Statement Correspondence

| Paper Item | Location in `main.tex` | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Proposition 1 (Folland Cor. 3.16) | L191–193 | `autocorrelation`, `autocorrelation_real` | `SphericalCharacters.lean` |
| Theorem 2 (van Dijk Thm. 6.1.7) | L220–226 | `dijk_6_1_7` | `SphericalCharacters.lean` |
| Theorem 3 | L298–307 | `correspondence_complex`, `correspondence_real` | `Correspondence.lean` |
| Lemma 4 | L315–317 | `G_invconv` | `Correspondence.lean` |
| Theorem 5 | L334–336 | `preservesconvolution` | `Correspondence.lean` |
| Theorem 6 | L389–399 | `support_diag_one_iff`, `support_sign_iff`, `support_integral_eq_real`, `support_integral_eq_complex` | `Correspondence.lean` |
| Theorem 7 | L476–481 | `turanconstants` | `Correspondence.lean` |
| Corollary 8 | L482–487 | `turanconstants_turan` | `Correspondence.lean` |
| Lemma 9 | L502–511 | `Ksymmetrisation` | `ExtremalSigmaCompact.lean` |
| Lemma 10 (Mazur's Lemma) | L542–547 | `mazur` | `ExtremalSigmaCompact.lean` |
| Theorem 11 | L550–552 | `Ksigmacompactcase` (counterexample without `IsClosed V`: `not_exists_extremal_without_isClosed_V`) | `ExtremalSigmaCompact.lean`, `ExtremalCounterexamples.lean` |
| Lemma 12 | L625–631 | `restrictextendKbi_restrict`, `restrictextendKbi_extend_complex`, `restrictextendKbi_extend` | `ExtremalExistence.lean` |
| Lemma 13 | L635–637 | `extensionlemma` | `ExtremalExistence.lean` |
| Lemma 14 | L642–644 | `restrictionlemma` | `ExtremalExistence.lean` |
| Lemma 15 | L651–653 | `sigma_compact_lemma` | `ExtremalExistence.lean` |
| Lemma 16 | L655–659 | `Kreduction` | `ExtremalExistence.lean` |
| Theorem 17 | L699–700 | `generalKtheorem` | `ExtremalExistence.lean` |
| Theorem 18 | L712–713 | `generalKtheorem_quot` | `ExtremalExistence.lean` |
| Corollary 19 | L715–716 | `exists_extremal_TuranSphere`, `T_quot_sphereCapSet_eq_TuranSphere` | `SphereTuran.lean` |
| Theorem 20 (Ziegel Thm. 3.2) | L732–733 | `ziegel_sphere_conv_root` | `HomogeneousConvolutionRoots.lean` |
| Theorem 21 | L770–772 | `exists_L2_biInvariant_conv_root`, `exists_L2_biInvariant_conv_root_complex` (pointwise-PD counterexample: `not_exists_isPositiveType_L2_conv_root`) | `ConvolutionRoots.lean`, `ConvolutionRootCounterexamples.lean` |
| Corollary 22 | L780–782 | `exists_L2_GInvariant_kernel_conv_root` (counterexamples: `not_exists_GInvariant_conv_root_without_GInvariance`, `not_exists_isPDKernel_L2_GInvariant_conv_root`) | `HomogeneousConvolutionRoots.lean` |

---

## Mathematical Notes

During formalization, six subtle mathematical points in `arXiv:2511.13908v1` (coset-representative equivariance of $\operatorname{supp}_g \Phi$, unimodularity in Pier's Theorem 8.9(ii'), closedness of $V$ in Theorem 11, the antipodal endpoint $c = \pi$ for spherical caps, integral vs. pointwise positive definiteness of $L^2$ convolution roots in Theorem 21, and $G$-invariance / integral positive definiteness in Corollary 22) were identified, paired with formal counterexamples to the literal unadjusted statements, and formalized in their sharp mathematical forms. Full details are documented in [Formalization Notes](#formalization-notes).
