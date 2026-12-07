# Existence and Uniqueness of Local Solutions for a Class of Partial Differential-Algebraic Equations

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Existence and Uniqueness of Local Solutions for a Class of Partial Differential-Algebraic Equations** (`arXiv:2502.06454v1`) by Seyyid Ali Benabdallah and Messaoud Souilah.

## Formalization Notes

### 1. Blow-Up Alternative Inequality in Theorem 2.1 (`main.tex:119`)

- **Source location**: `main.tex` (`arXiv:2502.06454v1`), Section 2, Theorem 2.1, line 119.
- **Note**: The conclusion of Theorem 2.1 states: *"Moreover, if $t_{\max} \le +\infty$ then $\lim_{t \to t_{\max}} \|U(t)\|_{\mathcal{X}} = +\infty$."* When $t_{\max} = +\infty$, the non-strict condition $t_{\max} \le +\infty$ holds, yet a global mild solution need not blow up in norm as $t \to +\infty$. In the proof of Theorem 3.1 (line 201), the authors write the intended strict inequality $t_{\max} < +\infty$ (*"Moreover, if $t_{max} < +\infty$ then $\lim_{t \to t_{max}} \|V(t)\|_0 = +\infty$"*), confirming that line 119 is a typographical misprint of Pazy (*Semigroups of Linear Operators and Applications to Partial Differential Equations*, Ch. 6, Theorem 6.1.4).
- **Counterexample**: `Papers.arxiv_2502_06454.theorem2_1_non_strict_blowup_counterexample` in [ErrataCounterexamples.lean](Papers/arxiv_2502_06454/ErrataCounterexamples.lean) exhibits the real Banach space $X = \mathbb{R}$, the identity $C_0$-semigroup $T(t) = I$ (with infinitesimal generator $\mathcal{A} = 0$), the zero nonlinearity $\mathcal{F}(t, u) = 0$, and initial datum $U_0 = 1$, for which $t_{\max} = +\infty \le +\infty$ and $\|U(t)\| = 1$ for all $t \ge 0$.
- **Formalized statement**: Formalized with the strict hypothesis `tmax = (Tmax : WithTop ℝ≥0)` (`t_max < +∞`) in `Papers.arxiv_2502_06454.existsUnique_maximal_semilinearMildSol` ([SemilinearMild.lean](Papers/arxiv_2502_06454/SemilinearMild.lean)).

### 2. Boundary and Codomain Notation Alignment in Section 4

- **Source locations**: `main.tex` (`arXiv:2502.06454v1`), Section 4, line 230 and line 383.
- **Notes**:
  1. Line 230 prints $u_x|_{\partial\Omega} = v_x|_{\partial\Omega} = 0$, whereas line 267 explicitly defines $\mathcal{D}(\mathcal{A}) = (H^2(\Omega) \cap H_0^1(\Omega)) \times (H^2(\Omega) \cap H_0^1(\Omega))$ and line 407 integrates by parts $\int_\Omega u_{xx} u = -\int_\Omega (u_x)^2$, corresponding to homogeneous Dirichlet boundary conditions $u|_{\partial\Omega} = v|_{\partial\Omega} = 0$. The formalization follows the explicit domain $\mathcal{D}(\mathcal{A}) = (H^2(\Omega) \cap H_0^1(\Omega))^2$ given in line 267.
  2. Line 383 prints $\mathcal{G} : \mathcal{E} \longrightarrow \mathcal{S}$ in the statement of Proposition 4.2 (typeset as lowercase "proposition 4.2" in the preprint), whereas line 248 and line 389 specify $\mathcal{G} : \mathcal{E} \to H^{-2}(\Omega)$ and bound $\|\mathcal{G}(V)\|_{H^{-2}(\Omega)}$. The formalization uses the codomain $H^{-2}(\Omega)$ (`HMinus2Space Omega`).

### 3. Algebraic Constraint Sign in Problem $(\mathcal{P}')$ vs. Equation (7) (`main.tex:219,243,262,264`)

- **Source locations**: `main.tex` (`arXiv:2502.06454v1`), Section 4, Problem $(\mathcal{P}')$ (line 219) and Equation (7) (lines 243, 262, 264).
- **Note**: Problem $(\mathcal{P}')$ at line 219 states the algebraic constraint as $0 = w_{xxxx} + w + u + v$, whereas the paper's abstract reformulation in Equation (7) (line 243) writes $0 = \mathcal{L}(w(t)) - \mathcal{G}(V(t))$ with $\mathcal{L}(w) = w_{xxxx} + w$ (line 262) and $\mathcal{G}(V) = u + v$ (line 264), corresponding to $0 = w_{xxxx} + w - u - v$.
- **Formalized statements**: `Papers.arxiv_2502_06454.appG` implements $\mathcal{G}(V) = u + v$ from Equation (7) and Proposition 4.2, and `Papers.arxiv_2502_06454.existsUnique_maximal_applicationPDAE` formalizes Equation (7) (`appL w = appG V`). For completeness, `Papers.arxiv_2502_06454.IsProblemPPrimeMildSolIco` and `Papers.arxiv_2502_06454.existsUnique_maximal_problemPPrime` in [ApplicationPDAE.lean](Papers/arxiv_2502_06454/ApplicationPDAE.lean) formalize Theorem 4.7 with the literal sign of Problem $(\mathcal{P}')$ (`appL w = -appG V`, i.e., $0 = w_{xxxx} + w + u + v$), obtained identically from Theorem 3.1 using $-\mathcal{G}$ (which satisfies the same bound $\|-\mathcal{G}(V)\|_{H^{-2}(\Omega)} \le \sqrt{2}\|V\|_{\mathcal{E}}$).

## Source & Attribution

- **Title**: *Existence and Uniqueness of Local Solutions for a Class of Partial Differential-Algebraic Equations*
- **Author(s)**: Seyyid Ali Benabdallah and Messaoud Souilah
- **Copyright**: Copyright © 2025 Seyyid Ali Benabdallah and Messaoud Souilah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06454 (`arXiv:2502.06454v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, and theorem in `arXiv:2502.06454v1` (`main.tex`) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

1. **Semilinear Abstract Cauchy Problem (Section 2)**: Mild solutions (Definition 2.2), Gronwall uniqueness on bounded intervals, uniform local existence via Banach's contraction mapping theorem, and maximal local existence with the finite-time blow-up alternative (Theorem 2.1).
2. **Abstract Partial Differential-Algebraic Equations (Sections 1 & 3)**: Reduction of `V_t = A V + F(t, V, w)`, `0 = L w - G(t, V)`, `V(0) = V₀` on `X = E × S` (Equations (2) and (4)) to `V_t = A V + K(t, V)` with `K(t, V) = F(t, V, L⁻¹ G(t, V))` (Equations (5) and (6)), time-continuity and local Lipschitz estimates for `K`, and maximal local existence and uniqueness (Theorem 3.1).
3. **Fourth-Order Coupled 1D Nonlinear PDAE Application (Section 4)**: Full Sobolev-space functional-analytic setup on any bounded open set `Ω ⊆ ℝ`, invertibility of `L(w) = w_{xxxx} + w : H₀²(Ω) → H⁻²(Ω)` via Lax–Milgram (Proposition 4.1), continuity of `G(u, v) = u + v : E → H⁻²(Ω)` (Proposition 4.2), dissipativity and maximality of the 1D Dirichlet Laplacian pair `A(u, v) = (u_{xx}, v_{xx})` on `(H²(Ω) ∩ H₀¹(Ω))²` (Propositions 4.3–4.4), generation of a `C₀`-semigroup of contractions via Lumer–Phillips (Theorem 4.5), local Lipschitz continuity of `F(u, v, w) = (wv + uw, wv + u)` via 1D Poincaré and Sobolev embedding `H₀²(Ω) ↪ L^∞(Ω)` (Lemma 4.6), and maximal local existence and uniqueness for Equation (7) and problem $(\mathcal{P}')$ (Theorem 4.7), instantiated on the concrete domain `Ω = (0, 1)`.

See `## Formalization Notes` for minor typographical and notation notes in `arXiv:2502.06454v1` (the `t_{max} ≤ +∞` misprint in the blow-up alternative of Theorem 2.1 at line 119, the boundary/codomain notation alignment in Section 4, and the algebraic-constraint sign alignment between Problem $(\mathcal{P}')$ and Equation (7)).

## Section-to-Module Map

| Source Location (`main.tex`) | Result / Construction | Lean 4 Module & Declarations (`Papers.arxiv_2502_06454`) |
|:--- |:--- |:--- |
| Section 1, Equation (2) (L77–100) | Banach product `X = E × S` with norm `‖V‖_E + ‖w‖_S` and abstract PDAE | `AbstractPDAE.lean`: `PDAEProductSpace`, `IsPDAEMildSolOn`, `IsPDAEMildSolIco` |
| Section 2, Definition 2.2 (L122–127) | Mild solution of semilinear abstract Cauchy problem | `SemilinearMild.lean`: `IsSemilinearMildSolOn`, `IsSemilinearMildSolIco` |
| Section 2, Theorem 2.1 (L107–121) | Maximal mild solution & blow-up alternative | `SemilinearMild.lean`: `semilinearMild_unique_on`, `exists_semilinearMildSolOn_shift`, `existsUnique_maximal_semilinearMildSol` |
| Section 3, Theorem 3.1 (L129–207) | Reduced operator `K(t, V)` & local existence/uniqueness for abstract PDAEs | `AbstractPDAE.lean`: `reducedPDAEOperator`, `isTimeContinuous_reducedPDAEOperator`, `isLocallyLipUniformOnBounded_reducedPDAEOperator`, `existsUnique_maximal_pdaeMildSol`, `existsUnique_maximal_pdaeMildSol_of_generator` |
| Section 4, Problem $(\mathcal{P}')$ & Equation (7) (L212–268) | 1D Sobolev spaces `L²(Ω)`, `H₀¹(Ω)`, `H²(Ω)`, `H₀²(Ω)`, `H⁻²(Ω)` & state spaces | `Sobolev1D.lean` & `ApplicationPDAE.lean`: `L2Space`, `H10Space`, `H2Space`, `H20Space`, `HMinus2Space`, `ApplicationE`, `ApplicationX`, `appXInner`, `appXNorm`, `exists_appXNorm_equiv` |
| Section 4, Proposition 4.1 (L269–380) | Invertibility of `L(w) = w_{xxxx} + w : H₀²(Ω) → H⁻²(Ω)` | `ApplicationPDAE.lean`: `appLBilin`, `appL`, `isCoercive_appLBilin`, `appLEquiv`, `bijective_appL` |
| Section 4, Proposition 4.2 (L382–392) | Continuity of `G(u, v) = u + v : E → H⁻²(Ω)` | `ApplicationPDAE.lean`: `appG`, `norm_appG_le` |
| Section 4, Propositions 4.3–4.4 (L396–441) | Dissipativity and maximality of `A(u, v) = (u_{xx}, v_{xx})` | `Sobolev1D.lean` & `ApplicationPDAE.lean`: `inner_h2SecondDeriv_value_eq`, `existsUnique_elliptic1D_h2_inter_h10`, `laplacian1D`, `appA`, `isDissipative_appA`, `isMDissipative_appA` |
| Section 4, Theorem 4.5 (L443–451) | Contraction semigroup generation by `A` (Lumer–Phillips) | `Sobolev1D.lean` & `ApplicationPDAE.lean`: `dense_h2_inter_h10_values`, `dense_domain_appA`, `exists_contractionSemigroup_appA` |
| Section 4, Lemma 4.6 (L452–530) | Local Lipschitz continuity of `F(u, v, w) = (wv + uw, wv + u)` | `Sobolev1D.lean` & `ApplicationPDAE.lean`: `embedH20ToLInfty`, `mulH20L2`, `appF`, `isLocallyLip_appF` |
| Section 4, Theorem 4.7 (L531–536) | Local existence & uniqueness for Equation (7) and $(\mathcal{P}')$, plus `(0, 1)` witnesses | `ApplicationPDAE.lean`: `existsUnique_maximal_applicationPDAE`, `existsUnique_maximal_problemPPrime`, `applicationPDAE_nonvacuous_unitInterval`, `problemPPrime_nonvacuous_unitInterval` |
