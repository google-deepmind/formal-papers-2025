# Lean 4 Formalization of `arXiv:2509.25579`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, and Alessandro Astolfi, *Integrator Forwading Design for Unicycles with Constant and Actuated Velocity in Polar Coordinates* (`arXiv:2509.25579`), in Lean 4.

## Source & Attribution

- **Title**: *Integrator Forwading Design for Unicycles with Constant and Actuated Velocity in Polar Coordinates*
- **Author(s)**: Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, Alessandro Astolfi
- **Copyright**: Copyright © 2025 Miroslav Krstić, Velimir Todorovski, Kwang Hak Kim, Alessandro Astolfi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.25579 (`arXiv:2509.25579v1`); arXiv eess.SY (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source text formalized**: All definitions, lemmas, propositions, theorems, and corollaries in the compiled body of `root.tex` (`arXiv:2509.25579`, lines 1–942). Commented-out draft sections after line 857 are excluded as uncompiled material. Figure 1 (`Figures/unicycle_ver2.pdf`) is formalized in `Papers/arxiv_2509_25579/Kinematics.lean`; `Figs/*.eps.png` are numerical simulation plots and are not formalized.

## Formalization Notes

All theorems in Sections 2–3 and Lemma 1, Lemma 2, and Theorem 3 in Section 4 formalize faithfully as stated. In Theorem 4, the source text asserts constants $\beta_1 \ge \beta_2 > 0$ independent of the initial distance $\rho_0 > 0$; this uniform $\rho_0$-independence does not hold for large $\rho_0 > 0$, and the theorem holds once $\beta_1$ and $\beta_2$ are permitted to depend on $\rho_0$.

### 1. Theorem 4: Dependence of $\beta_1, \beta_2$ on $\rho_0$

- **Source location**: `root.tex` (`arXiv:2509.25579`), Theorem 4 (lines 750–801) and proof outline (lines 803–827).
- **Published statement**: For constant forward velocity $v > 0$ and gains $c_1, c_2 \ge \underline{c} := \min\{c_1, c_2\} > 0$, there exist constants $\beta_1 \ge \beta_2 > 0$ and $N_2(\rho_0) \ge N_1(\rho_0) > 0$, depending on $c_1, c_2$, such that for all $\rho_0 > 0$, $\delta_0 \in \mathbb{R}$, and $\gamma_0 \in (-\pi/2, \pi/2)$:
  1. $\rho(t) \le \rho_0 (1 - t/t_1)$ (Eq. (43)),
  2. $B^2(t) \le N_1(\rho_0) e^{-\beta_1 / (1 - t/t_1)} B_0^2$ (Eq. (44)), and
  3. $|\omega(t)| \le v N_2(\rho_0) e^{-\beta_2 / (1 - t/t_1)} B_0$ (Eq. (45)),
  for all $t \in [0, \min\{t_1, T\})$, where $t_1 = (\rho_0 / v)\sqrt{1 + N_1(\rho_0) e^{-\beta_1} B_0^2}$ (Eq. (46)).
- **Origin of the $\rho_0$-dependence**: In the proof outline (`root.tex:817-820`), Lemma 1 yields the Lyapunov estimate
  $$V(\rho) \le V(\rho_0) \, \exp\!\left(\underline{c}\left(\frac{1}{\rho_0} - \frac{1}{\rho}\right)\right), \qquad \rho \in (0, \rho_0],$$
  and line 820 asserts a constant $\beta_1 > 0$ such that
  $$\exp\!\left(\underline{c}\left(\frac{1}{\rho_0} - \frac{1}{\rho}\right)\right) \le \exp\!\left(-\beta_1 \frac{\rho_0}{\rho}\right)$$
  for all $\rho \in (0, \rho_0]$. Comparing exponents as $\rho \to 0^+$ requires
  $$-\frac{\underline{c}}{\rho} \le -\beta_1 \frac{\rho_0}{\rho} \iff \beta_1 \le \frac{\underline{c}}{\rho_0},$$
  so no positive constant $\beta_1 > 0$ independent of $\rho_0$ can satisfy this inequality uniformly over all $\rho_0 > 0$.
- **Counterexample (Lean disproof)**: For $v = c_1 = c_2 = 1$ (so $\underline{c} = 1$), suppose any $\beta_1 \ge \beta_2 > 0$ and functions $N_1, N_2 : \mathbb{R} \to \mathbb{R}$ with $N_2(\rho_0) \ge N_1(\rho_0) > 0$ satisfy the bounds of Theorem 4. Choosing $\rho_0 = 6 / \beta_1 > 0$, $\delta_0 = 0$, and $\gamma_0 = \arctan b_0 \in (-\pi/2, \pi/2)$ with sufficiently small $b_0 > 0$, the closed-loop dynamics on $\mathcal{S}_{1/2}$ admit exact conserved quantities along the maximal forward solution $p(t) = (\rho(t), \delta(t), \gamma(t))$ on $[0, T)$:
  $$\zeta(t) e^{1/\rho(t)} = K_0 := b_0 e^{1/\rho_0}, \qquad \Gamma(t) e^{1/\rho(t)} + \frac{K_0}{\rho(t)} = K_0 \left(1 + \frac{1}{\rho_0}\right).$$
  At the intermediate time $t^* \in [0, T)$ where $\rho(t^*) = \varepsilon \rho_0$ (with $\varepsilon := N_1(\rho_0) e^{-\beta_1} b_0^2 < 1/4$ chosen small enough that $2 N_1(\rho_0) < e^{\beta_1 / (3\varepsilon)}$), subtracting the two invariants yields the exact identity
  $$\delta(t^*) = b_0 (1 - \varepsilon) \exp\!\left(\frac{1}{\rho_0} - \frac{1}{\varepsilon \rho_0}\right),$$
  whose square strictly exceeds $N_1(\rho_0) e^{-\beta_1 / (1 - t^*/t_1)} b_0^2$ (since $t^* \ge \rho_0 (1 - \varepsilon)$ and $t_1 = \rho_0 \sqrt{1 + \varepsilon} \le \rho_0 (1 + \varepsilon/2)$ imply $1 - t^*/t_1 \le \frac{3}{2}\varepsilon$). This is formalized under standard Lean axioms in `Papers/arxiv_2509_25579/DeadbeatForwarding.lean`:
  - `Papers.arxiv_2509_25579.dubins_ft_stabilize2_uniform_beta_false` (universal over forward solutions on $[0, T)$ with $\rho(t) \to 0$ as $t \to T^-$),
  - `Papers.arxiv_2509_25579.dubins_ft_stabilize2_uniform_beta_false_ico` (without the limit hypothesis), and
  - `Papers.arxiv_2509_25579.dubins_ft_stabilize2_uniform_beta_false_maximal` (existential over maximal forward solutions on `ODE.forwardExistenceSet`).
- **Repaired statement and proof**: Permitting $\beta_1, \beta_2$ to depend on $\rho_0 > 0$ (along with $c_1, c_2$) restores all three bounds cleanly: setting
  $$\beta_1(\rho_0) = \frac{\underline{c}}{\rho_0}, \qquad \beta_2(\rho_0) = \frac{\underline{c}}{4 \rho_0}$$
  gives $0 < \beta_2(\rho_0) \le \beta_1(\rho_0)$ and establishes finite-time radial, angular, and steering convergence on $[0, \min\{t_1, T\})$ with $0 < T \le t_1$ and $\lim_{t \to T^-} \rho(t) = 0$. This repaired statement and its standing-hypothesis witness are formalized in:
  - `Papers.arxiv_2509_25579.dubins_ft_stabilize2_repaired`,
  - `Papers.arxiv_2509_25579.thm_dubins_ft_stabilize2_repaired`, and
  - `Papers.arxiv_2509_25579.dubins_ft_stabilize_nonvacuous_witness`.

### 2. Minor typographical notes in compiled proof outlines

The following minor typographical slips in the proof outlines of `root.tex` do not affect the formalized theorem statements:

1. **Theorem 3 proof outline (`root.tex:741`)**: writes $B^2(\delta, \gamma) \le 2 c_1 (\rho / \rho_0)^{\underline{c}} B_0^2$ omitting the factor $c_2$, whereas Eq. (34) (`root.tex:680`) states the exact bound $2 c_1 c_2 (1 - t/t_1)^{\underline{c}} B_0^2$ proved in `Papers.arxiv_2509_25579.dubins_ft_stabilize1`.
2. **Theorem 4 proof outline (`root.tex:820, 822, 826`)**: line 822 writes $B_0$ in place of $B_0^2$ in Eq. (50) (whereas Eq. (44) at line 783 uses $B_0^2$), and lines 820 and 826 write $N_1(\rho), N_2(\rho)$ in place of $N_1(\rho_0), N_2(\rho_0)$.

## Reusable Infrastructure

- `PaperLib/Analysis/ODE/ClassKLComparison.lean`: Lambert-$W$ rational-saturating comparison functions (`ODE.lambertPhi`, `ODE.lambertPsi`), Dini differential comparison for rational and saturated-min Lyapunov dissipation, explicit class-$\mathcal{KL}$ trajectory bounds (`ODE.classKL_bound_of_min_dissipation_hasFDerivAt`), and active exact-equality/sharpness witnesses.
- `PaperLib/Analysis/ODE/{CompactExit,ControlBarrier}.lean` and `PaperLib/Analysis/SpecialFunctions/Sinc.lean`: maximal forward ODE existence vs. compact exit, class-$\mathcal{K}$/$\mathcal{KL}$ machinery, and `Real.sinc` calculus. The sine integral in Eq. (13) (`Papers.arxiv_2509_25579.sineIntegral`) is defined directly in `Papers/arxiv_2509_25579/GlobalForwarding.lean` on Mathlib's `Real.sinc` and `intervalIntegral` rather than importing `PaperLib.Analysis.SpecialFunctions.SineIntegral`, whose transitive dependency `PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic` does not currently compile upstream.

## Module and Theorem Inventory

| Paper Reference (`root.tex`, `arXiv:2509.25579`) | Lean Module | Key Declarations | Status |
| :--- | :--- | :--- | :--- |
| Sec. 2.1 (Eqs. (1)–(7), Fig. 1) | `Kinematics.lean` | `unicycleCartesianField`, `unicyclePolarField`, `forwardVelLaw`, `steeringCancelLaw`, `reducedModularField`, `atan2`, `cartesianToPolar`, `polarToCartesian`, `polarToCartesian_cartesianToPolar`, `hasDerivAt_polarToCartesian` | Proved |
| Sec. 2.2 (Eqs. (8)–(11)) | `Kinematics.lean` | `stateSpaceS`, `sigmaSpace`, `stateSpaceS1`, `sigmaSpace1`, `stateSpaceSHalf`, `metricS`, `metricS1`, `distS`, `distS1`, `continuousOn_iff_metric_distS`, `continuousOn_iff_metric_distS1` | Proved |
| Definition 1, Definition 2 | `Stability.lean` | `IsGASOn`, `isGASOn_iff_closedLoop`, `cartesian_attractivity_of_isGASOn`, `IsStrictCLF`, `IsStrictCLF.of_components`, `exists_isGASOn_radial_ray_witness`, `exists_isStrictCLF_sigmaSpace1` | Proved |
| Theorem 1 (Eqs. (14)–(15)) | `GlobalForwarding.lean` | `sineIntegral`, `gloFoForwarding`, `gloFoLaw`, `gloFoV`, `existsUnique_globalForwardODESol_closedLoop_gloFo`, `gloFoV_isStrictCLF`, `gloFo_isGASOn`, `gloFo_isGASOn_closedLoop`, `thm_clf_gloFo` | Proved |
| Corollary 1 (Eq. (22)) | `GlobalForwarding.lean` | `cor_attractivity_gloFo`, `gloFo_benchmark_witness` | Proved |
| Theorem 2 (Eqs. (23)–(25)) | `BoundedForwarding.lean` | `boFoForwarding_eq_integral`, `integral_raw_weierstrass`, `boFoLaw`, `boFoV`, `existsUnique_globalForwardODESol_boFo`, `boFo_los_angle_bound`, `boFoV_isStrictCLF`, `boFo_isGASOn`, `thm_clf_boFo`, `boFo_cartesian_attractivity` | Proved |
| Lemma 1, Lemma 2 (Eq. (30)) | `DeadbeatComparison.lean` | `lem1_pow`, `lem1_exp`, `lem1`, `lem2` | Proved (generalized) |
| Theorem 3 (Eqs. (31)–(36)) | `DeadbeatComparison.lean` | `dubinsB`, `dubinsFwd1Law`, `dubinsFwd1V`, `dubins_ft_stabilize1`, `exists_maximalForwardODESol_dubinsFwd1`, `thm_dubins_ft_stabilize1` | Proved |
| Theorem 4 (Eqs. (41)–(46)) | `DeadbeatForwarding.lean` | `dubinsFwd2Law`, `dubinsFwd2V`, `exists_maximalForwardODESol_dubinsFwd2`, `dubins_ft_stabilize2_uniform_beta_false`, `dubins_ft_stabilize2_uniform_beta_false_maximal`, `dubins_ft_stabilize2_repaired`, `thm_dubins_ft_stabilize2_repaired`, `dubins_ft_stabilize_nonvacuous_witness` | Disproved (uniform $\beta_i$); Repaired & proved ($\beta_i(\rho_0)$) |

## Verification

All modules compile without `sorry` and pass scoped `lake build`, `runLinter` (including `auditAxioms`), and `module-system` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
