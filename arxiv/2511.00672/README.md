# Similarity Solutions of Shock Formation for First-Order Strictly Hyperbolic Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jun Eshima, Luc Deike, and Howard A. Stone, *"Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems"* (`arXiv:2511.00672`, dated 2026-04-11).

## Formalization Notes

The notes below record statement and derivation discrepancies identified while formalizing the compiled LaTeX source (`main.tex`, `arXiv:2511.00672`, dated 2026-04-11) of Jun Eshima, Luc Deike, and Howard A. Stone, *"Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems"*.

---

### 1. Missing $\tau^{\alpha - 1}$ Factor in the Asymptotic Gauge Redefinition (`subsec:higher_exp`, line 197)

- **Source location**: `main.tex`, Section 4.2 (`subsec:higher_exp`), line 197.
- **Note**: After introducing the expansion $\boldsymbol{f}'(\overline{x}, \tau) = g(\overline{x}, \tau)\boldsymbol{e} + \boldsymbol{q}\tau^{\alpha-1} + \boldsymbol{h}(\overline{x}, \tau)$ (`eq:expansion`, line 180), the paper asserts that $\boldsymbol{q}\cdot \boldsymbol{e}^L = 0$ may be imposed without loss of generality by redefining $(g, \boldsymbol{q})$ to
  $$\left(g + (\boldsymbol{q}\cdot\boldsymbol{e}^L)(\boldsymbol{e}\cdot\boldsymbol{e}^L)^{-1},\;\boldsymbol{q} - (\boldsymbol{q}\cdot\boldsymbol{e}^L)(\boldsymbol{e}\cdot\boldsymbol{e}^L)^{-1}\boldsymbol{e}\right).$$
  Because $\boldsymbol{q}$ is multiplied by $\tau^{\alpha - 1}$ in `eq:expansion`, omitting $\tau^{\alpha - 1}$ from the shift in $g$ changes $g\boldsymbol{e} + \boldsymbol{q}\tau^{\alpha - 1}$ by $(1 - \tau^{\alpha - 1})(\boldsymbol{q}\cdot\boldsymbol{e}^L)(\boldsymbol{e}\cdot\boldsymbol{e}^L)^{-1}\boldsymbol{e}$, which is nonzero whenever $\boldsymbol{q}\cdot\boldsymbol{e}^L \neq 0$ and $\tau^{\alpha - 1} \neq 1$.
- **Lean counterexample**: `Papers.arxiv_2511_00672.not_preserves_leading_printed_gauge` (general $N$-component vector statement) and `Papers.arxiv_2511_00672.not_preserves_leading_printed_gauge_witness` (concrete `N = 1` witness with `e = eL = q = 1`, `α = 3 / 2`, `τ = 4`) in [`ShockFrameExpansion.lean`](Papers/arxiv_2511_00672/ShockFrameExpansion.lean).
- **Formalized statement**: Including $\tau^{\alpha - 1}$ inside the redefinition of $g$, namely
  $$\left(g + \tau^{\alpha - 1}(\boldsymbol{q}\cdot\boldsymbol{e}^L)(\boldsymbol{e}^L\cdot\boldsymbol{e})^{-1},\;\boldsymbol{q} - (\boldsymbol{q}\cdot\boldsymbol{e}^L)(\boldsymbol{e}^L\cdot\boldsymbol{e})^{-1}\boldsymbol{e}\right),$$
  preserves $g\boldsymbol{e} + \boldsymbol{q}\tau^{\alpha - 1}$ identically while enforcing $\boldsymbol{q}' \cdot \boldsymbol{e}^L = 0$ (`Papers.arxiv_2511_00672.repaired_gauge_shift`). Subsequent derivations in `subsec:higher_exp` (`eq:before_scaling_burgers`) hold under the repaired gauge.

---

### 2. Missing $K^{-1/3}$ Scaling Factor in the Large-$|\xi|$ Profile Asymptotic (`subsec:matching`, line 225)

- **Source location**: `main.tex`, Section 4.3 (`subsec:matching`), line 225.
- **Note**: For the cubic similarity profile $F(\xi)$ determined by $-\xi = F + K F^3$ with $K > 0$ (`eq:alg_eq`, line 213), the text states $F(\xi) \sim -\xi^{1/3}$ for $|\xi|$ large, omitting the parameter factor $K^{-1/3}$ (as well as the signed cube root convention for negative $\xi$). Whenever $K \neq 1$, $F(\xi) / (-\xi^{1/3}) \to K^{-1/3} \neq 1$ as $\xi \to +\infty$.
- **Lean counterexample**: `Papers.arxiv_2511_00672.not_tendsto_cubicProfile_div_neg_rpow_one_of_ne` (for every $K > 0$ with $K \neq 1$) and `Papers.arxiv_2511_00672.tendsto_cubicProfile_eight_div_neg_rpow_atTop` / `Papers.arxiv_2511_00672.not_tendsto_cubicProfile_eight_div_neg_rpow_one` (at $K = 8$, where $F(\xi) / (-\xi^{1/3}) \to 1/2$) in [`BurgersProfile.lean`](Papers/arxiv_2511_00672/BurgersProfile.lean).
- **Formalized statement**: Using the odd real cube root `signedCbrt x = sgn(x) |x|^(1/3)`, `Papers.arxiv_2511_00672.tendsto_cubicProfile_div_signedCbrt` proves $F(\xi) / \mathrm{signedCbrt}(-\xi / K) \to 1$ as $|\xi| \to \infty$, and `Papers.arxiv_2511_00672.tendsto_scaledBurgersG_nhdsGT_zero` establishes $g(\Delta, \tau) \to \mathrm{signedCbrt}(-\Delta / (K c_2))$ as $\tau \to 0^+$, so boundedness (`eq:g_bounded`) holds for all $K > 0$ and $c_2 \neq 0$.

---

### 3. Sign of the $c_2$ Quadratic Term in the Matching Equations (`subsec:matching`, lines 236 and 241)

- **Source location**: `main.tex`, Section 4.3 (`subsec:matching`), line 236 and equation `eq:integrated_qi_eq` (line 241).
- **Note**: Equation `eq:before_scaling_burgers` gives $\partial_\tau g = -c_1 \tau^{1/2}\partial_{\overline{x}} g + c_2 g \partial_{\overline{x}} g$ (with $\alpha = 3/2$). When $\partial_\tau (e_i g)$ is substituted into `eq:substituted_expansion` (line 184), the $c_2$ term enters as $+c_2 e_i g \partial_{\overline{x}} g$ on line 236 and integrates with respect to $\overline{x}$ to $+c_2 e_i g^2 / 2$ in `eq:integrated_qi_eq` (line 241), whereas the printed equations write $-c_2 e_i g \partial_{\overline{x}} g$ and $-c_2 e_i g^2 / 2$.
- **Lean counterexample**: `Papers.arxiv_2511_00672.not_printed_L236_of_burgers` and `Papers.arxiv_2511_00672.not_printed_L241_of_burgers` in [`ShockFrameExpansion.lean`](Papers/arxiv_2511_00672/ShockFrameExpansion.lean), verified on the strictly hyperbolic `N = 1` inviscid Burgers system (`burgersMatrix`, `fStar = 0`, `e = 1`, `c₂ = 1`, `K = 1`, `g = scaledBurgersG 0 1 1`, `q = 0`, `h = 0`).
- **Formalized statement**: `Papers.arxiv_2511_00672.substituted_after_beforeScaling_repaired` and `Papers.arxiv_2511_00672.integrated_qi_eq_repaired` in [`ShockFrameExpansion.lean`](Papers/arxiv_2511_00672/ShockFrameExpansion.lean) establish the differential and integrated identities with $+c_2 e_i g \partial_{\overline{x}} g$ and $+c_2 e_i g^2 / 2$ for arbitrary $N$-component systems.

---

### 4. Single-Offset vs. Two-Offset Argument for $\boldsymbol{q} = \boldsymbol{0}$ (`subsec:matching`, line 244)

- **Source location**: `main.tex`, Section 4.3 (`subsec:matching`), line 244.
- **Note**: Integrating `eq:before_scaling_burgers`-substituted `eq:substituted_expansion` with respect to $\overline{x}$ introduces an arbitrary function of time $G_i(\tau)$ in `eq:integrated_qi_eq`. Line 244 argues that by boundedness of $g(\Delta, \tau)$ (`eq:g_bounded`) and $\boldsymbol{h}(\Delta, \tau)$ (`eq:h_bounded`), the left-hand side of `eq:integrated_qi_eq` is bounded as $\tau \to 0^+$ for any fixed $\overline{x} = \Delta$, and hence $q_i = 0$. At a single fixed offset $\overline{x} = \Delta_0$, however, `eq:g_bounded` and `eq:h_bounded` do not bound $G_i(\tau)$, which can absorb $-\frac{1}{2}q_i \Delta_0 \tau^{-1/2}$ even when $\boldsymbol{q} \neq \boldsymbol{0}$ and $\boldsymbol{q}\cdot \boldsymbol{e}^L = 0$.
- **Lean counterexample**: `Papers.arxiv_2511_00672.exists_nonzero_q_of_single_offset` in [`ShockFrameExpansion.lean`](Papers/arxiv_2511_00672/ShockFrameExpansion.lean) exhibits, for any fixed $\Delta_0 \in \mathbb{R}$, a strictly hyperbolic $2 \times 2$ system (`M(f) = diag(-f₀, 1)`) with `q = ![0, 1] ≠ 0`, `q ⬝ᵥ eL = 0`, global Burgers profile `g = scaledBurgersG 0 1 1`, remainder `h(x̄, τ) = ![0, -(1/2)(x̄ - Δ₀) τ^{-1/2}]` (which vanishes at `x̄ = Δ₀`), and `G(i, τ) = if i = 0 then 0 else -(1/2) Δ₀ τ^{-1/2}`, simultaneously satisfying `IsSubstitutedExpansion`, `IsBeforeScalingBurgers`, `IsRepairedL236`, and the repaired `eq:integrated_qi_eq` globally for all $(\overline{x}, \tau)$ with $\tau > 0$, together with bounded $g(\Delta_0, \tau)$, $\boldsymbol{h}(\Delta_0, \tau) = \boldsymbol{0}$, and single-offset convergence of `expansionAnsatz` as $\tau \to 0^+$.
- **Formalized statement**: Evaluating `eq:integrated_qi_eq` at two distinct fixed offsets $\Delta_1 \neq \Delta_2$ cancels $G_i(\tau)$ by subtraction and yields $\bigl|\frac{1}{2} q_i (\Delta_1 - \Delta_2)\bigr| \tau^{-1/2} \le B_1 + B_2$ as $\tau \to 0^+$, forcing $q_i = 0$ for all $i$ (`Papers.arxiv_2511_00672.q_eq_zero_of_two_offsets`).

## Source & Attribution

- **Title**: *Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems*
- **Author(s)**: Jun Eshima, Luc Deike, Howard A. Stone
- **Copyright**: Copyright © 2026 Jun Eshima, Luc Deike, Howard A. Stone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00672 (`arXiv:2511.00672v2`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Verified under standard Lean axioms**: All analytical definitions, spectral reductions, PDE/ODE equivalences, next-order asymptotic expansions, Taylor remainder bounds, two-offset matching (`q = 0`), exact first-order transverse corrections, uniform `O(1)` PDE residual bounds, exact scale invariance, first- and second-derivative blowup suprema, Appendices A–B, and the complete analytical treatment of the 1D nondimensional shallow water equations in Section 6 are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Outside formalization scope**: The Crank–Nicolson finite-difference numerical simulations and empirical plots (`fig:sample_evol`, `fig:verif`, `fig:collapse`) in Section 6, as well as the linear stability selection of `α = 3 / 2` over higher odd integer powers `m ≥ 5` cited from Eggers and Fontelos in Section 2, are external numerical/literature context rather than theorems formalized here.
- **Discrepancies documented in `## Formalization Notes`**: Four local statement/derivation discrepancies in Sections 4.2–4.3 (`main.tex` lines 197, 225, 236/241, and 244) are recorded in `## Formalization Notes`, each accompanied by a compiling Lean counterexample on genuine strictly hyperbolic systems and a proved amended theorem.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (`sec:intro`), 4.1 (`subsec:leading_exp`), 4.2 (`subsec:higher_exp`), Apps. A–B | Hyperbolic & strictly hyperbolic matrices, `∂ₜ f = M(f) · ∂ₓ f`, Burgers reduction, biorthogonal right/left eigenbases, spectral preimage, shock-centered advection, Appendix A smoothness extension | [`SpectralStructure.lean`](Papers/arxiv_2511_00672/SpectralStructure.lean) |
| Section 2 (`subsec:background`), 4.3 (`subsec:matching`, line 225) | Inviscid Burgers & scalar advection equations, shock-frame invariance, similarity ansatz & ODE (`α = 1` outer blowup, general `α > 1` branch, smooth odd-power family `oddPowerProfile`, sharpness for `K < 0` & even `m`), cubic profile `cubicProfile` & `burgersSimilarity`, large-`\|ξ\|` asymptotic & line 225 counterexample | [`BurgersProfile.lean`](Papers/arxiv_2511_00672/BurgersProfile.lean) |
| Sections 4.2–4.3 (`subsec:higher_exp`, `subsec:matching`) | Next-order shock-frame PDE, `C²` quadratic Taylor remainder bound, substituted expansion & left-eigenvector projection, gauge-shift repair (line 197), Burgers rescaling, matching limits, differential/integrated sign repair (lines 236/241), two-offset `q = 0` proof (line 244) | [`ShockFrameExpansion.lean`](Papers/arxiv_2511_00672/ShockFrameExpansion.lean) |
| Sections 3, 4.3 (`subsec:main`, `subsec:matching`) | Universal similarity solution `similaritySolution`, exact `O(τ)` transverse correction, left-eigenvector residual annihilation, uniform `O(1)` nonlinear PDE residual bound, spatial derivative blowup at the shock center, exact scaling invariance | [`SimilarityCorrection.lean`](Papers/arxiv_2511_00672/SimilarityCorrection.lean) |
| Section 5 (`sec:corollaries`) | Sharp global extrema of `\|F'\|` (`1` at `ξ = 0`) and `\|F''\|` (`(25√15/108)K^{1/2}` at `±16/(15√(15K))`), strict monotonicity in `K`, spatial rescalings, pre-shock `(t_* - t)^{-1}` and `(t_* - t)^{-5/2}` blowup rates, `e_i = 0` vanishing | [`DerivativeSuprema.lean`](Papers/arxiv_2511_00672/DerivativeSuprema.lean) |
| Sections 5–6 (`sec:corollaries`, `sec:verif`) | Bridge of Section 5 suprema and `K`-fitting uniqueness to `similaritySolution`, shallow water system `sweMatrix`, mirror symmetry & periodic initial data, eigenstructure, `c = 3 / 2`, explicit SWE similarity solution & blowup rates, parametric & benchmark joint non-vacuity witnesses | [`ShallowWaterExample.lean`](Papers/arxiv_2511_00672/ShallowWaterExample.lean) |
| Umbrella export | Re-exports all six modules inside `namespace Papers.arxiv_2511_00672` | [`Papers/arxiv_2511_00672.lean`](Papers/arxiv_2511_00672/) |
