# Improvement of Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and their theoretical analysis

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records formalization choices, verified mathematical statement findings in `VolterraFredholm.tex` (`arXiv:2503.11569v3`, Tomoaki Okayama, *"Improvement of Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and their theoretical analysis"*), and minor displayed-formula clarifications across `Papers/arxiv_2503_11569/`.

### 1. Riemann-Surface Formulation of the Double-Exponential (DE) Sinc Domain (`StripClosure.lean`, `StripRiemannSurface.lean`, `DEStripBounds.lean`, `DEStripVolterra.lean`, `DERegularity.lean`, `DECollocation.lean`)

In contrast to the single-exponential (SE) map $\psi^{\mathrm{SE}}$, which maps $\mathscr{D}_d = \{ \zeta \in \mathbb{C} : |\operatorname{Im} \zeta| < d \}$ injectively onto an open subset of $\mathbb{C}$ for $0 < d < \pi$, the double-exponential (DE) map $\psi^{\mathrm{DE}}(\zeta) = \frac{a+b}{2} + \frac{b-a}{2}\tanh\left(\frac{\pi}{2}\sinh \zeta\right)$ is not injective on $\mathscr{D}_d$: for strips with $d$ near $\pi/2$ (and in fact for sufficiently large $|\operatorname{Re} \zeta|$ whenever $\sin(\operatorname{Im}\zeta) \neq 0$ allows the imaginary part of $\frac{\pi}{2}\sinh\zeta$ to shift by $\pi\mathrm{i}$), distinct strip points collide in $\mathbb{C}$.

Accordingly, the DE-Sinc approximation, quadrature, indefinite-integration, and collocation results (`SincPullbacks.lean`, `SincApproxErrors.lean`, `SincQuadIndefErrors.lean`, `DEStripVolterra.lean`, `DERegularity.lean`, `DECollocation.lean`) are formalized on the canonical strip pullback / Riemann surface `StripClosure d` (built over `Quadrature.openStrip d`, with projection `deProj a b d` to $\mathbb{C}$ and real embedding `deRealEmbed a b d : Icc a b → StripClosure d`), matching Definitions 1–2 / 2.1–2.2 in the sense of functions analytic on the covering strip $\mathscr{D}_d$ (`IsMemStripHC`, `IsMemDEMAlpha`, `IsUniformDEKernelHC`, `IsUniformLeftDEMAlpha`). The operator-norm bound `opNorm_fredholm_sub_de_comp_volterraDE_le` establishes the sharp $O(h \exp(-\pi d / h))$ estimate needed for Theorem 4.2 (`deSincCollocation_convergence`).

---

### 2. Section 5, Example 5.2 (`\label{ex:2}`, `VolterraFredholm.tex`, lines 1159–1190): Domain-Regularity Claims for `thm:SE-Sinc-collocation` and `thm:DE-Sinc-collocation`

#### Compiled Source Claim

For the Volterra–Fredholm equation on $[0, 1]$ (`VolterraFredholm.tex`, `arXiv:2503.11569v3`, lines 1160–1168)

$$u(t) - \int_0^t s^{t+1/2} u(s)\,\mathrm{d}s - \int_0^1 (1 - s)^t u(s)\,\mathrm{d}s = \sqrt{t} - \frac{t^{t+2}}{t+2} - \mathrm{B}\left(\frac{3}{2}, t + 1\right),$$

with exact solution $u(t) = \sqrt{t}$, lines 1171–1174 of `VolterraFredholm.tex` (`arXiv:2503.11569v3`) state:

> "In this case, the assumptions of Theorem~\ref{thm:SE-Sinc-collocation} are fulfilled with $\alpha = 1/2$ and $d = 3.14$, and those of Theorem~\ref{thm:DE-Sinc-collocation} are fulfilled with $\alpha = 1/2$ and $d = 1.11$."

*(Note: `arXiv:2503.11569v3` reduced the DE strip width in Example 5.2 from `v1`'s $d = 1.57$ to $d = 1.11$, which avoids $z = -1$ and the simple pole of $\mathrm{B}(3/2, z + 1)$ there.)*

#### Verified Discrepancies and Counterexamples (`Examples.lean`)

While the integral equation on $[0, 1]$ has unique continuous solution `ex2Sol` ($u(t) = \sqrt{t}$, proved in `ex2_is_solution` and `ex2_solution_unique`), domain-regularity hypotheses for Theorems 4.1 (`thm:SE-Sinc-collocation`) and 4.2 (`thm:DE-Sinc-collocation`) still fail at the stated `v3` parameters under the paper's function-space definitions (`HC` and `M_alpha`):

1. **Fredholm kernel $k_2(t, s) = (1 - s)^t$ is discontinuous on $[0, 1] \times [0, 1]$ (`ex2_k2_not_continuousOn_Icc_prod`)**:
   As $s \to 1^-$ along $t = 0$, $k_2(0, s) = (1 - s)^0 = 1 \to 1$, whereas along $s = 1$ for $t \to 0^+$, $k_2(t, 1) = 0^t = 0 \to 0$. Hence $(t, s) \mapsto (1 - s)^t$ admits no continuous extension to $[0, 1] \times [0, 1]$ at $(0, 1)$, refuting uniform kernel continuity (`IsUniformKernelHC` / `IsUniformDEKernelHC`) on SE (`ex2_k2_se_not_isUniformKernelHC` for $d = 3.14$), flat DE (`ex2_k2_de_not_isUniformKernelHC` for every $0 < d < \pi / 2$), and any Riemann-surface lift agreeing with `ex2K₂` on $[0, 1] \times [0, 1]$ (`ex2_k2_strip_not_isUniformDEKernelHC`).

2. **SE domain at $d = 3.14 > \pi / 2$ extends into $\operatorname{Re} z < 0$ (`ex2_neg_one_add_I_mem_seDomain`, `ex2_k1_se_not_isUniformKernelHC`)**:
   Because $3.14 > \pi / 2$, the point $-1 + \mathrm{i}$ belongs to $\psi^{\mathrm{SE}}(\mathscr{D}_{3.14})$. Since $\operatorname{Re}((-1 + \mathrm{i}) + 1/2) = -1/2 < 0$, evaluating $k_1(-1 + \mathrm{i}, 1/n) = (1/n)^{-1/2 + \mathrm{i}}$ gives $\|k_1(-1 + \mathrm{i}, 1/n)\| = \sqrt{n} \to \infty$ as $n \to \infty$ along $1/n \in \overline{\psi^{\mathrm{SE}}(\mathscr{D}_{3.14})}$, refuting `IsUniformKernelHC (Sinc.seDomain 0 1 3.14) ex2K₁`.

3. **DE Volterra kernel $k_1(z, w) = w^{z+1/2}$ remains unbounded at `v3`'s $d = 1.11$ (`ex2_k1_de_not_isUniformKernelHC_111`, `ex2_k1_strip_not_isUniformDEKernelHC`)**:
   Even at $d = 1.11$, the strip point $\zeta = -\log(3/2) + (\pi/3)\mathrm{i} \in \mathscr{D}_{1.11}$ satisfies $\operatorname{Re}(\psi^{\mathrm{DE}}(\zeta) + 1/2) < 0$, so $\|(1/n)^{\psi^{\mathrm{DE}}(\zeta)+1/2}\| \to \infty$ as $n \to \infty$. This refutes `IsUniformKernelHC (Sinc.deDomain 0 1 1.11) ex2K₁` (`ex2_k1_de_not_isUniformKernelHC_111`), and by the identity theorem along $(0, 1)$, no Riemann-surface lift `k₁ : StripClosure 1.11 → StripClosure 1.11 → ℂ` agreeing with `ex2K₁` on $(0, 1)$ can satisfy `IsUniformDEKernelHC 1.11 k₁` (`ex2_k1_strip_not_isUniformDEKernelHC`).

#### Verified Positive Results and Partial Repair (`Examples.lean`)

- **Exactness and uniqueness on $[0, 1]$**: `ex2_is_solution` and `ex2_solution_unique` prove that `ex2Sol` ($u(t) = \sqrt{t}$) is the unique continuous solution of the integral equation on $[0, 1]$.
- **SE partial repair for $k_1$**: `ex2_k1_se_isUniformKernelHC` proves that restricting to any $0 < d < \pi / 2$ keeps $\psi^{\mathrm{SE}}(\mathscr{D}_d) \subseteq \{w \in \mathbb{C} : \operatorname{Re} w > 0\}$, so $k_1(z, w) = w^{z + 1/2}$ satisfies `IsUniformKernelHC (Sinc.seDomain 0 1 d) ex2K₁`.

---

### 3. Section 3.1, Theorem 3.1 (`\label{thm:Shamloo}`, `VolterraFredholm.tex`, lines 741–755): Uniform-in-$N$ $\mathbf{L}_\alpha$ Hypothesis (`ShamlooConvergence.lean`)

`ShamlooConvergence.shamloo_error_le` faithfully formalizes Theorem 3.1 (`thm:Shamloo`, quoting Shamloo et al. Theorem 4.1) under the paper's stated hypotheses, including the uniform-in-$N$ membership of the collocation terms in $\mathbf{L}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ (`IsMemLAlpha`). As documented in `shamloo_uniform_lAlpha_forces_kernel_zero` and `shamloo_uniform_lAlpha_forces_kernel_zero_Ioo`, requiring those collocation terms to belong to $\mathbf{L}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ for all $N$ forces $k_1 = k_2 = 0$ on $(a, b)$ (because the endpoint decay condition of $\mathbf{L}_\alpha$ at $a$ and $b$ cannot hold uniformly across $N$ when a kernel is nontrivial), while `shamloo_error_le_inhabited_zero_kernel` confirms that the hypotheses are inhabited when $k_1 = k_2 = 0$.

---

### 4. Section 6.2 (`\label{sec:regularity}`, lines 1322–1414): Separate Slice Continuity vs. Joint Continuity in `lem:compact`, `thm:u-HC`, Theorem 6.4, and `thm:u-C`

#### Compiled Source Claim

In `VolterraFredholm.tex` (`arXiv:2503.11569v3`, Section 6.2), Lemma 6.2 (`\label{lem:compact}`, lines 1330–1338), Theorem 6.3 (`\label{thm:u-HC}`, lines 1348–1359), and Theorem 6.5 (`\label{thm:u-C}`, lines 1399–1414) state only separate univariate slice continuity:

- **Lemma 6.2 / Theorem 6.3**: "$k_1(z, \cdot)$ and $k_2(z, \cdot)$ belong to $\mathbf{HC}(\mathscr{D})$ for all $z \in \overline{\mathscr{D}}$, and $k_1(\cdot, w)$ and $k_2(\cdot, w)$ belong to $\mathbf{HC}(\mathscr{D})$ for all $w \in \overline{\mathscr{D}}$" (inherited by Theorem 6.4, lines 1365–1372).
- **Theorem 6.5**: "$k_1(t, \cdot)$ and $k_2(t, \cdot)$ belong to $C([a, b])$ for all $t \in [a, b]$, and $k_1(\cdot, s)$ and $k_2(\cdot, s)$ belong to $C([a, b])$ for all $s \in [a, b]$."

Under separate univariate slice regularity alone (without joint continuity on $\overline{\mathscr{D}} \times \overline{\mathscr{D}}$ or $[a, b]^2$), Lemma 6.2, Theorem 6.3, and Theorem 6.5 are false.

#### Formal Counterexample (`SeparateContinuityCounterexample.lean`)

Taking $[a, b] = [0, 1]$, the admissible disk domain $\mathscr{D} = B(1/2, 1/2)$, Volterra kernel $k_1 = 0$, and the symmetric Fredholm kernel

$$k_2(z, w) = \begin{cases} 0 & (z, w) = (0, 0), \\ \dfrac{z w}{2 (z + w)^3} & \text{otherwise}, \end{cases}$$

defined as `sepCounterFredK`, `SeparateContinuityCounterexample.lean` verifies all standing hypotheses of Lemma 6.2, Theorem 6.3, and Theorem 6.5 and disproves all three conclusions:

1. **Separate univariate slice regularity holds (`sepCounterFredK_isMemHC_slices`, `sepCounterFredK_continuous_slices`)**:
   Since every $w \in \overline{B(1/2, 1/2)}$ satisfies $\operatorname{Re} w \ge 0$ (with $\operatorname{Re} w > 0$ for $w \neq 0$), for every fixed $z \in \overline{B(1/2, 1/2)}$ the slice $w \mapsto k_2(z, w)$ vanishes identically when $z = 0$ and is holomorphic across $\{\operatorname{Re} w > -\frac{1}{2}\operatorname{Re} z\} \supset \overline{B(1/2, 1/2)}$ when $z \neq 0$. By symmetry, every $z$-slice and $w$-slice lies in $\mathbf{HC}(B(1/2, 1/2))$ and restricts to $C([0, 1], \mathbb{C})$.

2. **Homogeneous kernel is trivial on both $C([0, 1], \mathbb{C})$ and $\mathbf{HC}(B(1/2, 1/2))$ (`sepCounterFredK_homogeneous_trivial_icc`, `sepCounterFredK_homogeneous_trivial_hc`)**:
   For $t \in (0, 1]$, $\int_0^1 |k_2(t, s)|\,\mathrm{d}s = \frac{1}{4(t + 1)^2} \le \frac{1}{4}$, so $\|(I - \mathcal{K})f\| = 0$ forces $\|f\|_{[0,1]} \le \frac{1}{4}\|f\|_{[0,1]}$, hence $f \equiv 0$ on $[0, 1]$, and by the identity theorem $u \equiv 0$ on $\overline{B(1/2, 1/2)}$.

3. **Failure of Lemma 6.2 (`sepCounterFredK_const_one_not_isMemHC`)**:
   Even on the constant function $\mathbf{1} \in \mathbf{HC}(B(1/2, 1/2))$, $(\mathcal{K}\mathbf{1})(0) = 0$ while $(\mathcal{K}\mathbf{1})(t) = \frac{1}{4(t + 1)^2} \to \frac{1}{4}$ as $t \to 0^+$. Thus $\mathcal{K}\mathbf{1}$ is discontinuous at $0$ and fails to lie in $\mathbf{HC}(B(1/2, 1/2))$, so $\mathcal{K}$ is not even a well-defined endomorphism (let alone compact) on $\mathbf{HC}(B(1/2, 1/2))$.

4. **Failure of solvability in Theorem 6.3 and Theorem 6.5 (`sepCounterFredK_no_solution_hc`, `sepCounterFredK_no_solution_icc`)**:
   With right-hand side $g \equiv \mathbf{1} \in \mathbf{HC}(B(1/2, 1/2)) \subset C([0, 1], \mathbb{C})$, any continuous solution $u \in C([0, 1], \mathbb{C})$ to $(I - \mathcal{K})u = \mathbf{1}$ would satisfy $u(0) = 1$, forcing $(\mathcal{K}u)(t) \to \frac{1}{4}$ while $u(t) - 1 \to 0$ as $t \to 0^+$. Hence $(I - \mathcal{K})u = \mathbf{1}$ admits no solution in $C([0, 1], \mathbb{C})$ or $\mathbf{HC}(B(1/2, 1/2))$.

#### Amended Formulation (`Defs.lean`, `ComplexVolterra.lean`, `Regularity.lean`, `DEStripVolterra.lean`, `DERegularity.lean`)

To ensure well-definedness, compactness via Arzelà–Ascoli, and Fredholm-alternative invertibility, Theorems 4.1–4.2 already impose joint/uniform kernel hypotheses. `Regularity.lean` (and `DERegularity.lean` on `StripClosure d`) formalizes the amended Lemma 6.2 (`isCompactOperator_volterraHCCLM_add_fredholmHCCLM`), Theorem 6.3 (`oneSubVFIEHCCLE`, `existsUnique_vfie_hcSpace`), Theorem 6.4 (`memMAlpha_of_vfie_eq`, `existsUnique_vfie_memMAlpha`), and Theorem 6.5 (`oneSubVFIECLE`, `existsUnique_vfie_icc`) under joint continuity `IsUniformKernelHC D kᵢ` / `IsUniformDEKernelHC d kᵢ` (respectively `ContinuousOn (Function.uncurry kᵢ)` on $[a, b] \times [a, b]$).

---

### 5. Minor Displayed-Formula and Domain-Notation Clarifications (Sections 3.1, 3.2, 4.2, and 6.2)

The following minor typographical discrepancies in `VolterraFredholm.tex` (`arXiv:2503.11569v3`) are resolved directly in the formalization to match surrounding definitions, matrix dimensions, and theorems:

1. **Section 3.1, matrix $\tilde{E}_n^{\mathrm{SE}}$ (`VolterraFredholm.tex`, line 643)**:
   The top-right entry of $\tilde{E}_n^{\mathrm{SE}}$ prints $\omega_b(\psi^{\mathrm{SE}}(Nh))$, whereas row $i = -N$ evaluates the trial function $\tilde{u}_N^{\mathrm{SE}}$ of Eq. (1.4) at $\psi^{\mathrm{SE}}(-Nh)$, which requires $\omega_b(\psi^{\mathrm{SE}}(-Nh))$ (formalized in `ShamlooMethod.lean` as `shamlooSEEMatrix` and proved equivalent to collocation in `shamlooSE_system_iff_collocation`).

2. **Sections 3.1 and 3.2, unsubscripted kernel $k$ in $\tilde{V}_n^{\mathrm{SE}}$, $\tilde{K}_n^{\mathrm{SE}}$, $\tilde{V}_n^{\mathrm{DE}}$, $\tilde{K}_n^{\mathrm{DE}}$ (`VolterraFredholm.tex`, lines 657–706, 869–911)**:
   Interior columns of the Volterra and Fredholm matrices print unsubscripted $k$, which unambiguously denote $k_1$ (Volterra) and $k_2$ (Fredholm), matching the operators directly above (`ShamlooMethod.lean`, `JohnOgbonnaMethod.lean`).

3. **Section 3.1, Definition 3.1 (`VolterraFredholm.tex`, line 733)**:
   The domain of inequality (3.2) prints $\mathscr{D}$ instead of $\psi^{\mathrm{SE}}(\mathscr{D}_d)$ from line 726 (`IsMemLAlpha` in `ShamlooSpace.lean`).

4. **Sections 3.2 and 4.2, Fredholm operators $\tilde{\mathcal{K}}_N^{\mathrm{DE}}$ and $\mathcal{K}_N^{\mathrm{DE}}$ (`VolterraFredholm.tex`, lines 813 and 1032)**:
   Both Fredholm operators print $k_1$ instead of $k_2$ (contradicting Eq. (1.1) and matrices $\tilde{K}_n^{\mathrm{DE}}$, $K_n^{\mathrm{DE}}$ at lines 888–911 and 1064; formalized with $k_2$ in `JohnOgbonnaMethod.lean` as `tildeFredDECLM` and `DiscreteOps.lean` as `fredholmDECLM`).

5. **Section 6.2, Theorem 6.4 (`VolterraFredholm.tex`, lines 1369–1370)**:
   The uniform $\mathbf{M}_\alpha$ hypothesis prints $\mathbf{M}_\alpha(\psi^{\mathrm{SE}}(\mathscr{D}_d))$ on $\overline{\psi^{\mathrm{SE}}(\mathscr{D}_d)}$ instead of the standing domain $\mathscr{D}$ from line 1371 (needed for both SE and DE applications in Sections 6.1 and 6.5; formalized for arbitrary `IsAdmissibleStripImageDomain` $\mathscr{D}$ in `Regularity.lean`, and on `StripClosure d` in `DERegularity.lean`).

## Source & Attribution

- **Title**: *Improvement of Sinc-collocation methods for Volterra-Fredholm integral equations of the second kind and their theoretical analysis*
- **Author(s)**: Tomoaki Okayama
- **Copyright**: Copyright © 2025 Tomoaki Okayama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.11569 (`arXiv:2503.11569v3`); DOI: https://doi.org/10.1016/j.cam.2025.117055; arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, function spaces, integral operators, lemmas, propositions, theorems, corollaries, and numerical-example analyses from Sections 1–6 of `VolterraFredholm.tex` (`arXiv:2503.11569v3`, including Examples 5.1, 5.2, and 5.3) are formalized in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

Empirical C/MATLAB floating-point experiments and convergence/condition-number plots (`Fig. 1–3`: `example1_err.eps`, `example1_cond.eps`, `example2_err.eps`, `example2_cond.eps`, `example3_err.eps`, `example3_cond.eps` in Section 5) lie outside the scope of mathematical theorem proving; all analytical claims in Section 5 (`ex:1`, `ex:2`, and `ex:3`) are formalized in `Examples.lean`, `Example3.lean`, and `Example3DE.lean`. Substantive mathematical findings in `arXiv:2503.11569v3` are documented in `## Formalization Notes` above: (1) the Riemann-surface model `StripClosure d` for $\psi^{\mathrm{DE}}(\mathscr{D}_d)$; (2) the domain-regularity refutations for Example 5.2 under $d = 3.14$ (SE) and $d = 1.11$ (DE) (`Examples.lean`, including the positive SE partial repair for $0 < d < \pi / 2$); (3) the uniform-in-$N$ $\mathbf{L}_\alpha$ vacuity in Shamloo et al. Theorem 3.1 (`ShamlooConvergence.lean`); and (4) the separate-slice vs. joint continuity discrepancy in Section 6.2 (`SeparateContinuityCounterexample.lean` and `Regularity.lean`).

## Module Map

### Paper Modules (`Papers/arxiv_2503_11569/`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2503_11569.lean` | Umbrella export | Re-exports all 23 modules of `Papers.arxiv_2503_11569` |
| `Defs.lean` | Sec. 1 (`eq:VFIE`), Sec. 2.1, Sec. 4, Sec. 6.2 | `IsMemHC`, `HCSpace`, `IsMemMAlpha`, `IsUniformKernelHC`, `IsUniformLeftMAlpha`, `volterraOpIcc`, `fredholmOpIcc`, `IsVFIESolutionIcc`, `IsAdmissibleStripImageDomain`, `segIntegral`, `complexVolterraIntegral` |
| `StripClosure.lean` | Sec. 2.1–2.3, Sec. 4.2, Sec. 6.5–6.7 | `StripClosure`, `stripPt`, `stripOpenPt`, `stripEval`, `IsMemStripHC`, `StripHCSpace`, `mkStripHCSpace` |
| `StripRiemannSurface.lean` | Sec. 2.1–2.3, Sec. 4.2, Sec. 6.5–6.7 | `deProj`, `deRealEmbed`, `deRealProj`, `restrictDEIccCLM`, `IsMemDEMAlpha`, `IsUniformDEKernelHC`, `restrictDEKernel`, `IsUniformLeftDEMAlpha` |
| `DEStripBounds.lean` | Sec. 2.1–2.3, Sec. 6.5–6.7 | `norm_deTransform_sub_left_ge`, `norm_right_sub_deTransform_ge`, `integrable_norm_deComplexDeriv_horiz`, `exists_integral_norm_deComplexDeriv_{Iic,Ici,horiz}_le` |
| `SincProjectors.lean` | Sec. 2.1 (`eq:ProjSE`, `eq:ProjDE`, `eq:h-SE`, `eq:h-DE`), Sec. 4, Lemmas 6.1, 6.11 | `isAdmissibleStripImageDomain_seDomain`, `isAdmissibleStripImageDomain_deDomain`, `seStepSize`, `deStepSize`, `projSECLM`, `projDECLM`, `vSEApprox`, `vDEApprox`, `exists_opNorm_projSECLM_le_log`, `exists_opNorm_projDECLM_le_log` |
| `SincPullbacks.lean` | Sec. 2.2–2.3, Sec. 6.5–6.6 | SE/DE definite and indefinite pullback identities (`intervalIntegral_eq_pullback_de_strip`, `intervalIntegral_Ioo_eq_pullback_de_strip`) and strip-envelope tail bounds |
| `SincApproxErrors.lean` | Sec. 2.1 (`thm:SE-Sinc-general`, `thm:DE-Sinc-general`, Remark 2.1) | `norm_sub_projSECLM_le`, `norm_sub_projDECLM_le`, `remark2_1_boundary_mismatch` |
| `SincQuadIndefErrors.lean` | Sec. 2.2–2.3 (`cor:SE-Sinc-quadrature`, `cor:DE-Sinc-quadrature`, `thm:SE-Sinc-indefinite`, `thm:DE-Sinc-indefinite`) | `seQuadrature_error_le`, `deQuadrature_error_le`, `seIndef_error_uniform_le`, `deIndef_error_uniform_le`, `deIndef_error_le` |
| `DiscreteOps.lean` | Sec. 3.1, Sec. 4.1–4.2, Sec. 6.3–6.7 | `discreteVolterraCLM`, `discreteFredholmCLM`, `volterraSECLM`, `fredholmSECLM`, `volterraSEMatrix`, `fredholmSEMatrix`, `volterraDECLM`, `fredholmDECLM`, `volterraDEMatrix`, `fredholmDEMatrix` |
| `ShamlooMethod.lean` | Sec. 1 (`eq:uSEn`), Sec. 3.1 (`eq:linear-eq-Shamloo`) | `omegaLeftIcc`, `omegaRightIcc`, `shamlooBasis`, `shamlooSEApprox`, `shamlooSEEMatrix`, `shamlooSEVMatrix`, `shamlooSEKMatrix`, `shamlooSERHS`, `shamlooSE_system_iff_collocation` |
| `ShamlooSpace.lean` | Sec. 3.1 (`eq:LC`) | `IsMemLAlpha`, `IsMemLAlpha.eq_zero_endpoints`, `sum_sq_sinc_basis_le`, `shamloo_norm_approx_le_sqrt7`, `shamloo_kernel_mul_u_rpow` |
| `ShamlooConvergence.lean` | Sec. 3.1 (`thm:Shamloo`) | `shamloo_error_le`, `shamloo_uniform_lAlpha_forces_kernel_zero`, `shamloo_uniform_lAlpha_forces_kernel_zero_Ioo`, `shamloo_error_le_inhabited_zero_kernel` |
| `JohnOgbonnaMethod.lean` | Sec. 3.2 (`eq:uDEn`, `eq:inconsistent-points`, `eq:linear-eq-JohnOgbo`) | `tildeDEReal`, `tildeDEInv`, `tildeDEDeriv`, `johnOgbonnaStepSize`, `tildeVolDECLM`, `tildeFredDECLM`, `johnOgbonnaBasis`, `johnOgbonnaDEApprox`, `johnOgbonnaNode`, `johnOgbonnaDEEMatrix`, `johnOgbonnaDEVMatrix`, `johnOgbonnaDEKMatrix`, `johnOgbonnaDE_system_iff_collocation` |
| `ComplexVolterra.lean` | Sec. 6.2 | Complex holomorphic Volterra primitives and `volterraHCCLM`, `fredholmHCCLM`, `restrictIccCLM` compatibility |
| `Regularity.lean` | Sec. 6.2 (`lem:compact`, `thm:u-HC`, Thm. 6.4, `thm:u-C`) | `isCompactOperator_volterraHCCLM_add_fredholmHCCLM`, `oneSubVFIEHCCLE`, `memMAlpha_of_vfie_eq`, `oneSubVFIECLE`, `existsUnique_vfie_icc` |
| `DEStripVolterra.lean` | Sec. 6.5–6.7 | `stripVolterraIntegral`, `volterraStripCLM`, `fredholmStripCLM`, `restrictDEIccCLM_volterraStripCLM`, `restrictDEIccCLM_fredholmStripCLM` |
| `DERegularity.lean` | Sec. 6.2, Sec. 6.5–6.7 | `isCompactOperator_volterraStripCLM_add_fredholmStripCLM`, `oneSubVFIEStripCLE`, `existsUnique_vfie_stripHCSpace`, `existsUnique_vfie_stripDEMAlpha` |
| `SeparateContinuityCounterexample.lean` | Sec. 6.2 counterexamples (`lem:compact`, `thm:u-HC`, `thm:u-C`) | `sepCounterFredK`, `sepCounterFredK_isMemHC_slices`, `sepCounterFredK_continuous_slices`, `sepCounterFredK_const_one_not_isMemHC`, `sepCounterFredK_homogeneous_trivial_icc`, `sepCounterFredK_homogeneous_trivial_hc`, `sepCounterFredK_no_solution_icc`, `sepCounterFredK_no_solution_hc` |
| `SECollocation.lean` | Sec. 4.1 (`thm:SE-Sinc-collocation`), Sec. 6.1, 6.3–6.4 (`thm:Atkinson`, `lem:operator-norm-converge`, `thm:error-SE-Nystroem`, Props. 6.9–6.10) | `atkinsonPerturbationIcc`, `opNorm_seNystrom_comp_le`, `tendsto_opNorm_seNystrom_comp`, `seNystrom_error_le`, `seCollocation_system_equiv`, `seNystrom_collocation_equiv`, `seSincCollocation_convergence` |
| `DECollocation.lean` | Sec. 4.2 (`thm:DE-Sinc-collocation`), Sec. 6.5–6.7 (`lem:operator-norm-converge-DE`, `thm:error-DE-Nystroem`, Props. 6.14–6.15) | `opNorm_fredholm_sub_de_comp_volterraDE_le`, `deNystrom_operator_norm_tendsto`, `deNystrom_error_le`, `deCollocation_system_equiv`, `deNystrom_collocation_equiv`, `deSincCollocation_convergence` |
| `Examples.lean` | Sec. 5 (`ex:1`, `ex:2`) | `ex1_is_solution`, `ex1_injective`, `ex1_se_convergence`, `ex1_de_convergence`, `ex1_notMem_lAlpha`, `ex2_is_solution`, `ex2_solution_unique`, and verified domain counterexamples / SE partial repair |
| `Example3.lean` | Sec. 5 (`ex:3`, SE) | `ex3K₁`, `ex3K₂`, `ex3RHS`, `ex3Sol`, `ex3_is_solution`, `ex3_injective`, `ex3_solution_unique`, `ex3_notMem_lAlpha`, `ex3_se_convergence` |
| `Example3DE.lean` | Sec. 5 (`ex:3`, DE) | `ex3K₁Strip`, `ex3K₂Strip`, `ex3RHSStrip`, `ex3_k1_strip_isUniformDEKernelHC`, `ex3_k2_strip_isUniformDEKernelHC`, `ex3_rhs_strip_isMemDEMAlpha`, `ex3_de_convergence` |

### Supporting Library Modules (`PaperLib/`)

| Module | Mathematical Content |
|:--- |:--- |
| `PaperLib/Analysis/IntegralEquation/NystromPerturbation.lean` | Brakhage–Atkinson collective-compactness perturbation (`ContinuousLinearMap.atkinsonPerturbationCLE`, `ContinuousLinearMap.existsUnique_sub_eq_of_atkinsonPerturbation`), abstract Nyström–collocation–matrix equivalences (`ContinuousLinearMap.existsUnique_sub_eq_iff_collocation`, `IntegralEquation.existsUnique_collocation_iff_isUnit`, `IntegralEquation.existsUnique_nystrom_iff_isUnit`), and `IntegralEquation.cardinalExpand` |
| `PaperLib/NumericalAnalysis/Approximation/Sinc/Basis.lean` | Sinc cardinal basis `Sinc.basis`, sine-integral indefinite basis `Sinc.indefBasis`, Stenger $1.1 h$ bound, and exponential strip estimates |
| `PaperLib/NumericalAnalysis/Approximation/Sinc/Transform.lean` | Complex/real single-exponential (`SE`) conformal map `seTransform`, domain `seDomain`, derivative, inverse, and closure segments |
| `PaperLib/NumericalAnalysis/Approximation/Sinc/DoubleExpTransform.lean` | Complex/real double-exponential (`DE`) conformal map `deTransform`, domain `deDomain`, derivative, inverse, and step-sum bounds |
| `PaperLib/NumericalAnalysis/Approximation/Sinc/StripApprox.lean` | Analytic strip Sinc approximation, quadrature, and indefinite-integration error bounds |
| `PaperLib/NumericalAnalysis/Approximation/Sinc/Projector.lean` | Generalized boundary-corrected conformal Sinc basis `Sinc.genSincBasis`, projector `Sinc.genSincProjectorCLM`, and `O(\log(N + 1))` Lebesgue constant bound |
