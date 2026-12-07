# Formalization of *A General Version of Carathéodory's Existence and Uniqueness Theorem* (`arXiv:2505.24516v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line and label references below refer to `Fract_Carath10.tex` (`arXiv:2505.24516v1`, submitted 2025-05-30). Every counterexample and amended statement cited below is proved under standard Lean axioms in `namespace Papers.arxiv_2505_24516`.

### 1. Lipschitz Weight Integrability in Theorem `\ref{202504011725}` (`Fract_Carath10.tex`, lines 463–465)

- **Source statement (`arXiv:2505.24516v1`, `Fract_Carath10.tex:463–465`)**:
  Suppose $n \in \mathbb{N}$, $\{\alpha_j\}_{j=1}^n \subset (0, 1]$, and $p > \max\{1 / \alpha_j : j \in \{1, \dots, n\}\}$. Let $f : \mathbb{R}^n \times [0, T] \to \mathbb{R}^n$ be an $L^p$-Carathéodory function (defined in Definition `\ref{lpcarathdef}`, lines 287–288, as a Carathéodory function satisfying $(C_p^*)$ with $\gamma \in L^p(0, T)$ and $(C_2)$ with $\ell \in L^1(0, T)$). Then, for each $\xi \in \mathbb{R}^n$, there exists a unique solution $\varphi : [0, T] \to \mathbb{R}^n$ to `\eqref{caratheq}`–`\eqref{carathin}`.
- **Proof step and discrepancy (`Fract_Carath10.tex:553–557`)**:
  At line 557, the proof applies Lemma `\ref{lemaint}` to the weight $g(t) = M \ell(t)$ with fractional order $\rho = \alpha_0 := \min_j \alpha_j$. Lemma `\ref{lemaint}` (lines 369–375) requires $g \in L^q(0, T; \mathbb{R})$ for some $q \in (1 / \rho, \infty]$. When at least one differentiation order satisfies $\alpha_{j_0} < 1$, we have $1 / \alpha_0 > 1$, so $(C_2)$ ($\ell \in L^1(0, T)$) does not place $M \ell$ in $L^q(0, T)$ for any $q > 1 / \alpha_0$.
- **Counterexample under $(C_2)$ (`Counterexamples.lean`)**:
  Uniqueness itself fails whenever some coordinate satisfies $\alpha_{j_0} \in (0, 1)$. For any $n \in \mathbb{N}$, $T > 0$, $\{\alpha_j\}_{j=1}^n \subset (0, 1]$, $p > \max_j (1 / \alpha_j)$, index $j_0$ with $\alpha_{j_0} < 1$, and initial value $\xi \in \mathbb{R}^n$, define $f : \mathbb{R}^n \times [0, T] \to \mathbb{R}^n$ to have $j_0$-th coordinate
  $$f_{j_0}(x, t) = \begin{cases} \Gamma(\alpha_{j_0} + 1) \min\!\Bigl(1, \max\!\Bigl(0, \dfrac{x_{j_0} - \xi_{j_0}}{t^{\alpha_{j_0}}}\Bigr)\Bigr), & t > 0, \\ 0, & t \le 0, \end{cases}$$
  and $0$ in all other coordinates. Then:
  1. $f$ is Carathéodory on $[0, T]$, bounded by the constant $\Gamma(\alpha_{j_0} + 1) \in L^\infty(0, T) \subset L^p(0, T)$ (satisfying $(C_p^*)$), and Lipschitz in $x$ with weight $\ell(t) = \Gamma(\alpha_{j_0} + 1) t^{-\alpha_{j_0}} \in L^1(0, T)$ since $\alpha_{j_0} < 1$ (satisfying $(C_2)$), hence $f$ satisfies `IsLpCaratheodory (ENNReal.ofReal p) T f`.
  2. Both $\varphi_1(t) = \xi$ and $\varphi_2(t) = \xi + t^{\alpha_{j_0}} e_{j_0}$ (for $t \in [0, T]$) satisfy `IsFractionalCauchySolution T α (ENNReal.ofReal p) f ξ`, with $\varphi_1(T) \neq \varphi_2(T)$.
  This universal construction and its concrete specialization at $n = 1$, $T = 1$, $\alpha_1 = 1 / 2$, $p = 3$, $\xi = 0$ are proved in `exists_isLpCaratheodory_multiple_fractionalCauchySolutions` and `not_forall_existsUnique_fractionalCauchySolution_literal` (`Counterexamples.lean`).
- **Amended statements (`MainTheorem.lean`)**:
  - When $f$ satisfies `SatisfiesLipschitzLp q T f` for some $q \in (1 / \alpha_0, \infty]$ (`∀ j, ENNReal.ofReal (1 / α j) < q`, in particular $q = p$), Lemma `\ref{lemaint}` applies directly to $M \ell$ and yields global existence and $[0, T]$-uniqueness (`existsUnique_fractionalCauchySolution` and `existsUnique_fractionalCauchySolution_of_lipschitzLp`).
  - In the classical regime $\alpha_j = 1$ for every $j$, literal `IsLpCaratheodory (ENNReal.ofReal p) T f` ($\ell \in L^1(0, T)$) suffices without strengthening $(C_2)$ (`existsUnique_fractionalCauchySolution_of_forall_eq_one`).
  - Both regimes are combined in `existsUnique_fractionalCauchySolution_repaired`.

### 2. Integration Shift in the Section 1 Classical Non-Uniqueness Example (`Fract_Carath10.tex`, lines 125–134)

- **Source passage (`arXiv:2505.24516v1`, `Fract_Carath10.tex:125–134`)**:
  For the piecewise Carathéodory vector field $f(x, t) = 2\sqrt{x}$ on $[0, 1/2]$ and $\sqrt{x}$ on $(1/2, 1]$ with initial condition $\xi = 0$, line 131 displays
  $$\phi_1(t) = \begin{cases} t^2, & t \in [0, 1/2], \\ t^2 / 4, & t \in (1/2, 1], \end{cases}$$
  alongside $\phi_2(t) = 0$ as two distinct absolutely continuous solutions on $[0, 1]$.
- **Discrepancy and repaired trajectory (`Counterexamples.lean`)**:
  At $t = 1/2$, the left branch evaluates to $(1/2)^2 = 1/4$ while the right branch approaches $(1/2)^2 / 4 = 1/16$, so the printed formula has a jump discontinuity at $t = 1/2$ and is neither continuous nor absolutely continuous on $[0, 1]$ (`not_continuousOn_sec1LiteralCandidate`, `not_absolutelyContinuousOnInterval_sec1LiteralCandidate`). Retaining the integration constant from $\phi_1(1/2) = 1/4$ gives the continuous antiderivative
  $$\phi_1(t) = \begin{cases} t^2, & t \in [0, 1/2], \\ (t + 1/2)^2 / 4, & t \in (1/2, 1], \end{cases}$$
  which is absolutely continuous on $[0, 1]$ and solves $\phi_1'(t) = f(\phi_1(t), t)$ almost everywhere with $\phi_1(0) = 0$ and $\phi_1(1) = 9/16 \neq 0 = \phi_2(1)$ (`sec1VectorField_isCaratheodory_and_multiple_solutions`).

### 3. Minor Typographic Notes (`arXiv:2505.24516v1`)

The following minor notation slips in `Fract_Carath10.tex` are resolved transparently by standard mathematical context and do not alter theorem statements:

- **Section 1 Carathéodory definition (line 119)**: writes $x \in \Omega$ in item (ii) for $f : \mathbb{R}^n \times [0, T] \to \mathbb{R}^n$, where the state domain is $\mathbb{R}^n$.
- **Section 2 Proposition `\ref{202504011515}` (line 264)**: introduces $f \in C([0, T], \mathbb{R}^n)$ with $J_t^{1-\alpha} f \in W^{1, 1}(0, T; \mathbb{R}^n)$ and writes $h$ for the same function in $J_t^\alpha[{}^C D_t^\alpha h(t)] = h(t) - h(0)$.
- **Section 3 Lemma `\ref{lemaint}` proof (lines 382, 424, 435)**: writes $\gamma$ for the fractional order $\rho$ at lines 382 and 424, and $\|f\|_{L^q(0, T)}$ for $\|g\|_{L^q(0, T)}$ at line 435.

## Source & Attribution

- **Title**: *A General Version of Carathéodory's Existence and Uniqueness Theorem*
- **Author(s)**: Paulo M. de Carvalho-Neto, Cícero L. Frota, Pedro G. P. Torelli
- **Copyright**: Copyright © 2025 Paulo M. de Carvalho-Neto, Cícero L. Frota, Pedro G. P. Torelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.24516 (`arXiv:2505.24516v1`, submitted 2025-05-30); arXiv `math.CA` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, propositions, lemmas, theorems, numbered remarks, and examples of `Fract_Carath10.tex` (`arXiv:2505.24516v1`) in Lean 4 inside `namespace Papers.arxiv_2505_24516`, exported via `Papers/arxiv_2505_24516.lean` (the unlabelled open-conjecture remark in Section 3 regarding existence under $(C_p^*)$ alone is not formalized as a `Prop` predicate).

- **Statement notes (`## Formalization Notes`)**:
  1. In Theorem `\ref{202504011725}` (`Fract_Carath10.tex`, lines 463–465), Definition `\ref{lpcarathdef}` pairs the $L^p$ growth condition $(C_p^*)$ with the $L^1$ Lipschitz condition $(C_2)$ ($\ell \in L^1(0, T)$). Whenever $\min_j \alpha_j < 1$, applying Lemma `\ref{lemaint}` at line 557 to $M\ell(t)$ with fractional order $\alpha_0 = \min_j \alpha_j$ requires $\ell \in L^q(0, T)$ for some $q > 1 / \alpha_0$ (for example $\ell \in L^p(0, T)$), and uniqueness fails under $\ell \in L^1(0, T)$ alone (`exists_isLpCaratheodory_multiple_fractionalCauchySolutions` and `not_forall_existsUnique_fractionalCauchySolution_literal` in `Counterexamples.lean`). In the classical regime $\alpha_j = 1$ for all $j$, $\ell \in L^1(0, T)$ suffices (`existsUnique_fractionalCauchySolution_of_forall_eq_one`). Both regimes are established and unified in `MainTheorem.lean` (`existsUnique_fractionalCauchySolution`, `existsUnique_fractionalCauchySolution_of_lipschitzLp`, `existsUnique_fractionalCauchySolution_repaired`).
  2. In the Section 1 classical non-uniqueness example (`Fract_Carath10.tex`, lines 125–134), the printed piecewise trajectory $\phi_1(t) = t^2$ on $[0, 1/2]$ and $t^2 / 4$ on $(1/2, 1]$ jumps from $1/4$ to $1/16$ at $t = 1/2$ (`not_absolutelyContinuousOnInterval_sec1LiteralCandidate`), whereas pasting $t^2$ on $[0, 1/2]$ with $(t + 1/2)^2 / 4$ on $(1/2, 1]$ yields an absolutely continuous solution distinct from $\phi_2 = 0$ (`sec1VectorField_isCaratheodory_and_multiple_solutions`). See `## Formalization Notes` for full details.

## Canonical Carriers

- **State space**: `EuclideanSpace ℝ (Fin n)` with its canonical Euclidean $L^2$ norm (and general normed/Banach spaces `E` over `ℝ` for operator-level fractional calculus and Nemytskii results).
- **Function spaces**: `C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))` with the supremum norm, `MeasureTheory.MemLp` on `volume.restrict (Ioo 0 T)` (coinciding with `volume.restrict (Icc 0 T)` via `Measure.restrict_congr_set Ioo_ae_eq_Icc`), `AbsolutelyContinuousOnInterval`, and `TauCeti.HasWeakLineDerivOn volume ⟨Ioo 0 T, isOpen_Ioo⟩` for Sobolev weak derivatives on $(0, T)$.
- **Fractional operators & classical ODEs**: `MeasureTheory.riemannLiouvilleIntegral`, `MeasureTheory.RiemannLiouvilleIntegrable`, `MeasureTheory.unitalRiemannLiouvilleIntegral`, `MeasureTheory.riemannLiouvilleDeriv`, and `ODE.IsCaratheodoryLipschitzOn`.

## Module Architecture & Source Correspondence

| Module | Source items (`Fract_Carath10.tex`, `arXiv:2505.24516v1`) | Principal declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sec. 1 Def. (L113–123); Sec. 2 Defs. (L246–259); Sec. 3 Cond. $(C_p^*)$, Def. `\ref{lpcarathdef}` (L277–288), Rem. `\ref{202505061925}` (L290–291), Sol. Def. (L307–317) | `IsCaratheodory`, `SatisfiesGrowthLp`, `SatisfiesLipschitzLp`, `IsLpCaratheodory`, `isLpCaratheodory_one_iff`, `HasWeakCaputoDeriv`, `weakCaputoDeriv`, `IsClassicalCaratheodorySolution`, `IsFractionalCauchySolution`, `nemytskii`, `volterraOperator`, `iteratedWeightedRL` |
| `ClassicalCaratheodory.lean` | Sec. 1 Conds. $(C_1)$, $(C_2)$ & Thm. `\ref{classiccaratheodory}` (L137–158) | `satisfiesGrowthLp_iff_ae_forall`, `satisfiesLipschitzLp_iff_ae_forall`, `exists_isCaratheodoryLipschitzOn`, `existsUnique_classicalCaratheodorySolution`, `existsUnique_classicalCaratheodorySolution_of_isLpCaratheodory` |
| `FractionalCalculus.lean` | Sec. 2 Def. (L253–259), Prop. `\ref{202504011515}` (L263–265), Thm. `\ref{202504011518}` (L267–268) | `riemannLiouvilleIntegral_riemannLiouvilleIntegral_of_integrableOn`, `norm_riemannLiouvilleIntegral_le_of_memLp`, `continuousOn_riemannLiouvilleIntegral_of_memLp`, `exists_hasWeakCaputoDeriv_iff`, `riemannLiouvilleIntegral_weakCaputoDeriv_ae_eq_of_w11`, `riemannLiouvilleIntegral_hasWeakCaputoDeriv_eqOn`, `hasWeakCaputoDeriv_of_eqOn_add_riemannLiouvilleIntegral` |
| `VolterraFormulation.lean` | Sec. 3 Prop. `\ref{teonemytskii2}` (L295–303), Sol. Def. (L307–317), Prop. `\ref{integralequ}` (L321–361), Rem. `\ref{202504290836}` (L363–365) | `nemytskii_memLp_of_isLpCaratheodory`, `isFractionalCauchySolution_iff_weakCaputoDeriv`, `isFractionalCauchySolution_iff_continuousOn_and_volterra`, `isFractionalCauchySolution_iff_volterra_of_memLp`, `isFractionalCauchySolution_one_iff_isClassicalCaratheodorySolution` |
| `VolterraBootstrap.lean` | Sec. 3 Prop. `\ref{integralequ}` (L321–330) without prior $L^p$ or continuity hypotheses on $\varphi$ | `integrableOn_of_riemannLiouvilleIntegrable_right`, `memLp_riemannLiouvilleIntegral_step`, `memLp_and_continuousOn_of_volterra_of_growth`, `isFractionalCauchySolution_iff_volterra` |
| `IteratedIntegral.lean` | Sec. 3 Lem. `\ref{lemaint}` & Wendel inequality proof (L369–459) | `wendel_gamma_ineq`, `wendel_gamma_ratio_bounds`, `iteratedWeightedRL_le_beta_gamma`, `exists_iteratedWeightedRL_lt_one`, `exists_ae_iteratedWeightedRL_lt_one` |
| `MainTheorem.lean` | Sec. 3 Thm. `\ref{202504011725}` & Volterra contraction proof (L463–558) | `volterraContinuousMap`, `minOrder`, `volterraScaleConst`, `norm_iterate_volterraContinuousMap_sub_le`, `exists_iterate_contractingWith_volterraContinuousMap`, `existsUnique_fractionalCauchySolution`, `existsUnique_fractionalCauchySolution_of_lipschitzLp`, `existsUnique_fractionalCauchySolution_of_forall_eq_one`, `existsUnique_fractionalCauchySolution_repaired`, `joint_nonvacuity_two_dim_distinct_orders` |
| `CriticalExponent.lean` | Sec. 3 Thm. `\ref{202505021500}` & proof (L577–595) | `exists_memLp_unbounded_riemannLiouvilleIntegral_inv`, `exists_isLpCaratheodory_no_fractionalCauchySolution_of_eq_inv`, `exists_caratheodory_growth_no_fractionalCauchySolution_of_eq_inv` |
| `Counterexamples.lean` | Sec. 1 example (L125–134); Sec. 3 Thm. `\ref{202504011725}` under $(C_2)$ (L463–465) | `exists_isLpCaratheodory_multiple_fractionalCauchySolutions`, `not_forall_existsUnique_fractionalCauchySolution_literal`, `sec1LiteralCandidate`, `not_absolutelyContinuousOnInterval_sec1LiteralCandidate`, `sec1VectorField`, `sec1RepairedSol`, `sec1VectorField_isCaratheodory_and_multiple_solutions` |
