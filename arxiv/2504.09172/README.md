# Generalized Circle Patterns on Surfaces with Cusps (`arXiv:2504.09172`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free, standard Lean axioms Lean 4 (`v4.36.0`) formalization of:

> Zhiwen Xiong and Xu Xu, *Generalized circle patterns on surfaces with cusps*, `arXiv:2504.09172` (`20250412.tex`).

## Formalization Notes

Source audited: `20250412.tex` (*Generalized circle patterns on surfaces with cusps*, Zhiwen Xiong and Xu Xu).

---

### Note 1: Hyper-Ideal (`ε = -1`) Domain Overstatement in Theorem 1.2

1. **Exact source location**: `20250412.tex`, Section 1.1, lines 120–125 and Theorem 1.2 (lines 146–150):
   > "Under the setup of generalized circle pattern above, for any $(\epsilon,\epsilon,\delta)\in \{-1,0,1\}^3$ and $\theta: E\to \mathring{I}_\delta$, the map $Q:J_{\epsilon\delta}^{|F|} \rightarrow \mathbb{R}^{|F|}$ sending $r$ to $K$ is a smooth embedding."

2. **Mathematical explanation & counterexample**:
   For circle and horocycle face types $\epsilon \in \{0, 1\}$, every radius assignment $r \in J_{\epsilon\delta}^{|F|}$ yields geometrically valid generalized hyperbolic triangles across all edges ($\cosh l_e > 1$ when $\epsilon = 1$, and horocycle intersection arcs when $\epsilon = 0$), so the domain of $Q$ is indeed the full Cartesian product $J_{\epsilon\delta}^{|F|}$.

   However, for **hyper-ideal face vertices ($\epsilon = -1$)**, two ultra-parallel boundary geodesics $B_{f_1^*}, B_{f_2^*}$ separated from the vertex $v_1$ (of type $\delta$) by generalized lengths $r_1, r_2 \in J_{-\delta}$ bound a generalized hyperbolic triangle with generalized angle $\beta_i = \mathrm{arccoth}(\coth \beta_i) > 0$ **only when** $\cosh l_e > 1$ (equivalently $\coth \beta_i > 1$; cf. Guo–Luo, *Geom. Topol.* **13** (2009), Theorem 1.6, where $Q$ is defined on the nonempty open admissible subset $\Omega \subset J_{\epsilon\delta}^{|F|}$ of valid generalized triangles).

   Concretely, take $\epsilon = -1$, $\delta = 0$, $\theta(e) = 1 \in \mathring{I}_0 = \mathbb{R}_{>0}$, and $r_1 = r_2 = 0 \in J_0 = \mathbb{R}$. Under the $(\epsilon, \epsilon, \delta) = (-1, -1, 0)$ cosine law,
   $$\cosh l_e = \frac{1}{2} \theta(e)^2 e^{r_1 + r_2} - \cosh(r_1 - r_2) = \frac{1}{2} \cdot 1^2 \cdot e^0 - \cosh 0 = -\frac{1}{2} \le 1,$$
   and $\coth \beta_1 = \frac{-4\theta(e)^2 - (u_1^2 - u_2^2)}{4\theta(e) u_1} = \frac{\theta(e)^2 e^{r_1} + e^{-r_1} - e^{r_1 - 2r_2}}{2\theta(e)} = \frac{1}{2} \notin (1, +\infty)$, so no hyper-ideal generalized hyperbolic triangle exists at $r = (0, \dots, 0) \in J_0^{|F|}$.

3. **Compiling Lean counterexamples**:
   - Single-triangle counterexample in `Papers/arxiv_2504_09172/GeneralizedTriangle.lean`:
     - `GeneralizedCirclePattern.zero_zero_mem_prod_radiusInterval_neg_one_zero` proves `(0, 0) ∈ radiusInterval ((-1) * 0) ×ˢ radiusInterval ((-1) * 0)`.
     - `GeneralizedCirclePattern.zero_zero_notMem_genTriAdmissibleR_neg_one_zero_one` proves `(0, 0) ∉ genTriAdmissibleR (-1) 0 1` while `(1 : ℝ) ∈ angleInterval 0`.
   - Surface-level counterexample on `twoFaceSurface` in `Papers/arxiv_2504_09172/GeneralizedPattern.lean`:
     - `GeneralizedCirclePattern.const_zero_mem_univ_pi_radiusInterval_twoFaceSurface` proves `(fun _ : Fin 2 ↦ (0 : ℝ)) ∈ Set.univ.pi (fun _ ↦ radiusInterval ((-1) * 0))`.
     - `GeneralizedCirclePattern.const_zero_notMem_genPatternAdmissibleR_twoFaceSurface` proves `(fun _ : Fin 2 ↦ (0 : ℝ)) ∉ genPatternAdmissibleR twoFaceSurface (-1) 0 (fun _ ↦ 1)`.

4. **Sharp amended theorem & unconditional valid cases**:
   - **All 9 types `(ε, ε, δ) ∈ {-1, 0, 1}³` on the true nonempty open admissible domain** (`Papers/arxiv_2504_09172/GeneralizedPattern.lean`):
     - `GeneralizedCirclePattern.isOpen_genPatternAdmissibleR` and `GeneralizedCirclePattern.nonempty_genPatternAdmissibleR` prove `genPatternAdmissibleR S ε δ θ` is open and nonempty for every finite-edge cellular surface `S`.
     - `GeneralizedCirclePattern.genCurvature_smooth_open_embedding` (`contDiffOn_genCurvature`, `injOn_genCurvature`, `isOpen_image_genCurvature`, `contDiffOn_invFunOn_genCurvature`) proves `genCurvature S ε δ θ` is a $C^\infty$ open embedding with $C^\infty$ inverse on `genPatternAdmissibleR S ε δ θ` across all nine types.
   - **All 6 circle/horocycle types `ε ∈ {0, 1}` literally on $J_{\epsilon\delta}^{|F|}$**:
     - `GeneralizedCirclePattern.genPatternAdmissibleR_eq_univ_pi` proves `genPatternAdmissibleR S ε δ θ = Set.univ.pi (fun _ ↦ radiusInterval (ε * δ))` whenever `ε = 0 ∨ ε = 1`.
     - `GeneralizedCirclePattern.genCurvature_smooth_open_embedding_univ_pi` proves Theorem 1.2 literally on `Set.univ.pi (fun _ ↦ radiusInterval (ε * δ))` for all six `ε ∈ {0, 1}` types.

---

### Note 2: Ambient Positivity Pre-Restriction $\hat{K} \in \mathbb{R}_{>0}^{|F|}$ in Existence Theorems

1. **Exact source locations**:
   - Theorem 1.1 (line 132): assumes $K : F \to (0, +\infty)$ ambiently before stating existence iff $\sum_{f \in F'} K_f < \sum_{e \in E'} 2(\pi - \theta(e))$.
   - Theorem 1.3(1) (line 161) and Theorem 2.4 (line 406): assume $\hat{K} \in \mathbb{R}_{>0}^{|F|}$ ambiently before stating existence iff $\sum_{f_i \in F'} \hat{K}_i < 2 |E'| \pi$ (propagated via "Under the same assumptions as in Theorem 1.3 (1)" to Theorem 1.5 line 212, Theorem 3.1 line 497, and Theorem 3.2 line 600).
   - Theorem 1.3(2) (line 173) and Theorem 4.3 (line 836) (propagated via "Under the same assumptions as in Theorem 1.3 (2)" to Theorem 1.6 line 222, Theorem 5.1 line 867, and Theorem 5.2 line 914): write "for any function $\hat{K} \in \mathbb{R}_{>0}^{|F|}$, there exists a unique $(0, 0, \delta)$ type generalized circle pattern ... if and only if $\hat{K} \in \mathbb{R}_{>0}^{|F|}$" (whose RHS condition is tautological under the ambient pre-restriction, whereas Section 5 line 853 rightly takes arbitrary $\hat{K} : F \to \mathbb{R}$).

2. **Formalization**:
   For every family we prove **both**:
   - The **full unrestricted equivalences** for arbitrary $\hat{K} : F \to \mathbb{R}$ (`existsUnique_hypCurvature_eq_iff`, `hypRicciFlowR_prescribed_exp_decay_iff`, `hypCalabiFlowR_prescribed_exp_decay_iff`, `hypRicciFlowR_global_exp_decay_iff`, `hypCalabiFlowR_global_exp_decay_iff`; `existsUnique_cuspCurvature_eq_iff`, `cuspRicciFlowR_prescribed_exp_decay_iff`, `cuspCalabiFlowR_prescribed_exp_decay_iff`, `cuspRicciFlowR_global_exp_decay_iff`, `cuspCalabiFlowR_global_exp_decay_iff`; `existsUnique_horoCurvature_iff`, `horoRicciFlowR_prescribed_conv_iff`, `horoCalabiFlowR_prescribed_conv_iff`, `horoFlowsR_prescribed_conv_iff`, `horoRicciFlowR_global_conv_iff`, `horoCalabiFlowR_global_conv_iff`, `horoFlowsR_global_conv_iff`), where strict positivity `∀ f, 0 < KHat f` is explicitly proved necessary and sufficient alongside subset-sum inequalities; **and**
   - The **literal `_of_pos` equivalences** under `(hK : ∀ f : F, 0 < KHat f)` (`existsUnique_hypCurvature_eq_iff_of_pos`, `hypFlowsR_prescribed_exp_decay_iff_of_pos`, `hypFlowsR_global_exp_decay_iff_of_pos`, `existsUnique_cuspCurvature_eq_iff_of_pos`, `cuspFlowsR_prescribed_exp_decay_iff_of_pos`, `cuspFlowsR_global_exp_decay_iff_of_pos`), together with concrete non-existence and non-convergence witnesses for $\hat{K}_f \le 0$ and subset-sum violations (`not_exists_hypCurvature_twoFaceSurface_zero`, `not_exists_hypCurvature_twoFaceSurface_two_pi`, `not_exists_cuspCurvature_twoFaceSurface_four_pi`, `twoFaceSurface_horo_nonpos_witnesses`).

---

### Note 3: Minor Formula & Cross-Reference Notes in Intermediate Text

- **Line 348 (Proof of Lemma 2.2(3))**: The intermediate display for $\cot(\beta_1 + \beta_2)$ writes $\frac{-\theta^4 + (u_1 + u_2)^2 (u_1 - u_2)^2 + 16\theta^2 u_1 u_2}{4\theta (u_1 + u_2)(\theta^2 + (u_1 - u_2)^2)}$, omitting the factor $16$ on $-\theta^4$ in the numerator and the factor $4$ on $\theta^2$ in the denominator. The exact algebraic identity is $\cot(\beta_1 + \beta_2) = \frac{(u_1 + u_2)^2 (u_1 - u_2)^2 + 16\theta^2 u_1 u_2 - 16\theta^4}{4\theta (u_1 + u_2) (4\theta^2 + (u_1 - u_2)^2)}$ (`cot_cuspTriBetaU_add` in `CuspCircleTriangle.lean`), which still tends to $-\infty$ as $(u_1, u_2) \to (-\infty, -\infty)$, so Lemma 2.2(3) ($\beta_1 + \beta_2 \to \pi$) holds unchanged (`tendsto_cuspTriBetaU_add_pi_of_atBot`).
- **Line 440 (Proof of Theorem 2.4, double counting)**: Writes $\sum_{f_i \in F_1} K_i(u^m) = 2\sum_{e = f_i \cap f_j \in E_1} [\beta_{(e, f_i)}(u^m) + \beta_{(e, f_j)}(u^m)] + 2\sum_{e = f_i \cap f_j \in E_2} \beta_{(e, f_i)}(u^m)$ assuming distinct incident faces across each edge; if an edge is a facial self-loop with both sides in $F_1$, its single face still receives $2(\beta_1 + \beta_2)$, and if a self-loop has one side in $F_1$ the other side is necessarily in $F_1$ as well. `Defs.lean` (`sum_combCurvatureFromAngles_eq`) handles arbitrary cellular decompositions including self-loops via the disjoint partition `interiorEdges F₁ ∪ leftBdryEdges F₁ ∪ rightBdryEdges F₁ = incidentEdges F₁`.
- **Internal cross-reference typos**: Line 402 writes "Theorem 1.3 (2)" when restating Theorem 1.3 (1) as Theorem 2.4; line 551 cites Lemma 4.1 instead of Lemma 2.1; line 832 writes "Theorem 1.3 (1)" when restating Theorem 1.3 (2) as Theorem 4.3.

## Source & Attribution

- **Title**: *Generalized circle patterns on surfaces with cusps*
- **Author(s)**: Zhiwen Xiong, Xu Xu
- **Source**: [https://arxiv.org/abs/2504.09172](https://arxiv.org/abs/2504.09172) (latest arXiv record: [`arXiv:2504.09172v1`](https://arxiv.org/abs/2504.09172v1), 2025-04-12)
- **Copyright**: Copyright © 2025 Zhiwen Xiong, Xu Xu (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2504_09172.lean` and `Papers/arxiv_2504_09172/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

In *Rigidity of polyhedral surfaces, II* (*Geom. Topol.* **13** (2009), 1265–1312), Guo and Luo generalized Bobenko–Springborn's `(1, 1, 1)` hyperbolic circle patterns to all nine generalized hyperbolic triangle types $(\epsilon, \epsilon, \delta) \in \{-1, 0, 1\}^3$ and proved global rigidity (smoothness and injectivity of the generalized combinatorial curvature map $r \mapsto K(r)$). Xiong and Xu (`arXiv:2504.09172`) characterize the exact curvature images (answering Guo–Luo's existence problem) and establish necessary and sufficient conditions for global forward existence and exponential convergence of the combinatorial Ricci flow and combinatorial Calabi flow for types `(1, 1, 0)` and `(0, 0, δ)` ($\delta \in \{-1, 0, 1\}$) on cellularly decomposed surfaces with cusps.

This formalization covers **every definition, lemma, theorem, numbered equation, and mathematical remark in Sections 1–5** of `20250412.tex`, including the cited Section 1 background theorems of Bobenko–Springborn (Theorem 1.1 for `(1, 1, 1)`) and Guo–Luo (Theorem 1.2 across all nine types `{-1, 0, 1}³`, with a machine-checked counterexample and repair for the hyper-ideal `ε = -1` domain).

## Module Architecture

Umbrella: `Papers/arxiv_2504_09172.lean` (`namespace GeneralizedCirclePattern`).

| Module | Lines | Mathematical Scope |
|:--- | ---: |:--- |
| `Papers/arxiv_2504_09172/Defs.lean` | 1,497 | Generalized intervals `angleInterval` ($\mathring{I}_\lambda$) and `radiusInterval` ($J_\mu$), `arccot`, conformal coordinate diffeomorphisms `uOfRadius`/`radiusOfU`, `CellularSurface` (`twoFaceSurface`, `threeFaceSurface`, edge partitions, double counting), smooth open-embedding & inverse-function bridges from negative-definite Jacobians, coercive strictly convex potentials, and ODE trapping & Hurwitz exponential convergence. |
| `Papers/arxiv_2504_09172/HorocycleTriangle.lean` | 794 | Sections 4.1–4.2 single-triangle `(0, 0, δ)` geometry, generalized horocycle laws `(13)–(21)`, `horoTriScale`, `horoTriJacobianU`, `horoTriPotentialU`, and boundary limits (Lemma 4.1, Lemma 4.2). |
| `Papers/arxiv_2504_09172/HorocyclePattern.lean` | 1,494 | Sections 4.3 & 5 + Theorems 1.3(2) & 1.6: diagonal curvature decoupling, global homeomorphism `horoNegCurvatureHomeomorph`, existence/uniqueness iff $\hat{K} \in \mathbb{R}_{>0}^{|F|}$ (Theorem 4.3), and `(0, 0, δ)` combinatorial Ricci & Calabi flow global existence and exponential convergence (Theorem 5.1, Theorem 5.2, Theorem 1.6). |
| `Papers/arxiv_2504_09172/CuspCircleTriangle.lean` | 1,490 | Sections 2.1–2.2 single-triangle `(1, 1, 0)` geometry `(3)–(10)`, `2 × 2` negative-definite Jacobian (Lemma 2.1), boundary limits (Lemma 2.2), Glickenstein–Thomas variational formulas (Lemma 2.3), strict angle-sum upper bound ($\beta_1 + \beta_2 < \pi$), single-edge potential `cuspTriPotentialU`, and Remark 2.5 (`not_exists_affine_hyperIdealTri_boundary` for `(1, 1, -1)`). |
| `Papers/arxiv_2504_09172/CuspCirclePattern.lean` | 1,456 | Sections 2.3 & 3 + Theorems 1.3(1) & 1.5: continuity-method curvature image and existence/uniqueness iff `IsCuspCurvatureAdmissible` (Theorem 2.4), compact trapping via Ricci coercivity and Calabi boundary repulsion, and global exponential convergence (Theorem 3.1, Theorem 3.2, Theorem 1.5). |
| `Papers/arxiv_2504_09172/BobenkoSpringborn.lean` | 1,476 | Single-triangle `(1, 1, 1)` hyperbolic circle pattern geometry, `hypUVecOfRadius`/`hypRadiusVecOfU` on `(0, +∞)`, hyperbolic sine/cosine/cotangent laws, boundary limits, Glickenstein–Thomas identity, and single-edge potential `hypTriPotentialU`. |
| `Papers/arxiv_2504_09172/HyperbolicCirclePattern.lean` | 1,468 | Theorem 1.1: surface-level `(1, 1, 1)` smooth open embedding, `IsHypCurvatureAdmissible`, continuity-method image and existence/uniqueness (`existsUnique_hypCurvature_eq_iff`, `existsUnique_hypCurvature_eq_iff_of_pos`), `(1, 1, 1)` Ricci & Calabi flows, and concrete witnesses. |
| `Papers/arxiv_2504_09172/GeneralizedTriangle.lean` | 1,444 | Unified single-triangle geometry across all nine types `(ε, ε, δ) ∈ {-1, 0, 1}³`: `arccoth`, `genUOfRadius`/`genRadiusOfU`, `genTriAdmissibleU`/`genTriAdmissibleR`, unified cosine & sine laws, compatibility `@[simp]` bridges, and single-triangle hyper-ideal (`ε = -1`) counterexample witness. |
| `Papers/arxiv_2504_09172/GeneralizedPattern.lean` | 1,489 | Unified surface theory across all nine types `(ε, ε, δ) ∈ {-1, 0, 1}³`: `genTriJacobianU_negDef`, `strictConvexOn_genTriPotentialU`, surface domains `genPatternAdmissibleU`/`genPatternAdmissibleR`, Theorem 1.2 (`genCurvature_smooth_open_embedding` & `genCurvature_smooth_open_embedding_univ_pi`), `twoFaceSurface` hyper-ideal counterexample, and Definition 1.4 (equations (1), (2)) unified Ricci & Calabi flows. |

## Source-to-Lean Correspondence

| Source Item (`20250412.tex`) | Key Lean Declarations |
|:--- |:--- |
| §1.1 Setup ($\mathring{I}_\lambda$, $J_\mu$, $K_f$) | `angleInterval`, `radiusInterval`, `CellularSurface`, `combCurvatureFromAngles`, `genCurvature` |
| Theorem 1.1 | `IsHypCurvatureAdmissible`, `image_hypCurvature_eq`, `existsUnique_hypCurvature_eq_iff`, `existsUnique_hypCurvature_eq_iff_of_pos` |
| Theorem 1.2 | `genCurvature_smooth_open_embedding`, `genCurvature_smooth_open_embedding_univ_pi`, `const_zero_notMem_genPatternAdmissibleR_twoFaceSurface` |
| Theorem 1.3(1) & Theorem 2.4 | `IsCuspCurvatureAdmissible`, `image_cuspCurvatureU_eq`, `range_cuspCurvature_eq`, `existsUnique_cuspCurvature_eq_iff`, `existsUnique_cuspCurvature_eq_iff_of_pos` |
| Theorem 1.3(2) & Theorem 4.3 | `horoNegCurvatureHomeomorph`, `range_horoCurvature`, `existsUnique_horoCurvature_iff` |
| Definition 1.4 (equations (1), (2)) | `genRicciFlowR`, `genCalabiFlowR`, `cuspRicciFlowR`, `cuspCalabiFlowR`, `horoRicciFlowR`, `horoCalabiFlowR`, `hypRicciFlowR`, `hypCalabiFlowR` |
| Theorem 1.5, Theorem 3.1, Theorem 3.2 | `cuspRicciFlowR_prescribed_exp_decay_iff`, `cuspCalabiFlowR_prescribed_exp_decay_iff`, `cuspFlowsR_prescribed_exp_decay_iff_of_pos`, `cuspRicciFlowR_global_exp_decay_iff`, `cuspCalabiFlowR_global_exp_decay_iff`, `cuspFlowsR_global_exp_decay_iff_of_pos` |
| Theorem 1.6, Theorem 5.1, Theorem 5.2 | `horoRicciFlowR_prescribed_conv_iff`, `horoCalabiFlowR_prescribed_conv_iff`, `horoFlowsR_prescribed_conv_iff`, `horoRicciFlowR_global_conv_iff`, `horoCalabiFlowR_global_conv_iff`, `horoFlowsR_global_conv_iff` |
| §2.1–2.2 Lemma 2.1, Lemma 2.2, Lemma 2.3 | `cuspTriJacobianU_isSymm`, `cuspTriJacobianU_negDef`, `cuspLaplacianU_negDef`, `strictConvexOn_cuspPotentialU`, `tendsto_cuspTriBetaLeftU_zero_of_left`, `tendsto_cuspTriBetaLeftU_pi_of_atBot`, `tendsto_cuspTriBetaU_add_pi_of_atBot`, `deriv_cuspTriBetaLeftU_left_eq_neg_cosh_mul`, `deriv_cuspTriBetaRightU_right_eq_neg_cosh_mul`, `cuspTriBetaLeftU_add_rightU_lt_pi` |
| Remark 2.5 (`(1, 1, -1)` nonlinear boundary) | `hyperIdealTriBetaLeft`, `hyperIdealTriBetaRight`, `not_exists_affine_hyperIdealTri_boundary` |
| §4.1–4.2 Lemma 4.1, Lemma 4.2 | `isSymm_horoLaplacianU`, `dotProduct_mulVec_horoLaplacianU_neg`, `strictConvexOn_horoPotentialU`, `tendsto_horoTriBetaLeftU_nhdsWithin_zero`, `tendsto_horoTriBetaLeftU_atBot` |

## Verification

Run from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2504_09172'
```
