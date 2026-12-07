# A New Discretization of the Euler Equation via Finite Operator Theory (`arXiv:2507.05040v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Miguel A. Rodríguez and Piergiulio Tempesta, *"A new discretization of the Euler equation via the finite operator theory"* (`arXiv:2507.05040v1`, Open Comm. Nonl. Math. Phys. 12298 (2024)).

## Formalization Notes

The notes below record discrepancies identified in Miguel A. Rodríguez and Piergiulio Tempesta, *"A new discretization of the Euler equation via the finite operator theory"* (`arXiv:2507.05040v1`, `OCNMP_RT_finale_submitted_21_jan_2024.tex`), together with the corresponding counterexamples and adjusted formulations formalized in `Papers.arxiv_2507_05040`.

1. **Backward difference operator definition (`OCNMP_RT_finale_submitted_21_jan_2024.tex:249`, `arXiv:2507.05040v1`)**
   - **Printed text**: Defines the backward discrete derivative as $\Delta^- = \mathbf{1} - T$, while Section 2.1 later states (line 277) that $\beta = T$ is its Pincherle-derivative inverse satisfying the Heisenberg-Weyl relation $[Q, x\beta] = \mathbf{1}$ (eq. (3), line 275) and generating its basic polynomial sequence via $(x\beta)^n \cdot 1$ (eq. (4), line 279).
   - **Counterexample**: Formalized in `Papers.arxiv_2507_05040.erratum_literal_bwdOp_fails_heisenbergWeyl` and `Papers.arxiv_2507_05040.erratum_literal_bwdOp_pincherle`. Taking literal $Q_{\mathrm{lit}} = \mathbf{1} - T_1$ and $\beta_{\mathrm{lit}} = T_1$ yields $[Q_{\mathrm{lit}}, X \beta_{\mathrm{lit}}](1) = -1 \ne 1$, and $Q_{\mathrm{lit}}((X \beta_{\mathrm{lit}})^2 \cdot 1) = -2X - 2 \ne 2X$ fails condition 3 of Definition 2. In fact $(Q_{\mathrm{lit}})' = -T_1$, whose inverse is $-T_{-1}$.
   - **Formalization**: Use the true backward difference $\nabla_h^- = h^{-1}(\mathbf{1} - T_{-h})$ (`Polynomial.Rota.bwdDiffOp h`, reducing to $\mathbf{1} - T_1^{-1}$ at $h = 1$), for which $(\nabla_h^-)' = T_{-h}$, $\beta = T_h$, $[\nabla_h^-, X T_h] = \mathbf{1}$, and $(X T_h)^n \cdot 1$ is the basic sequence `Polynomial.Rota.risingStepPoly h n` (`Papers.arxiv_2507_05040.erratum_eq37_sharp_repair`).

2. **Swapped signs in eq. (1) (`OCNMP_RT_finale_submitted_21_jan_2024.tex:264`, `arXiv:2507.05040v1`)**
   - **Printed text**: For *"the forward and backward discrete derivatives $\Delta^{\pm}$, respectively"*, eq. (1) writes $p_n^{\mp}(x) := x(x \pm 1)(x \pm 2)\cdots(x \pm (n-1))$, which literally pairs $\Delta^+$ with the rising sequence $x(x+1)\cdots(x+n-1)$ and $\Delta^-$ with the falling sequence $x(x-1)\cdots(x-n+1)$.
   - **Counterexample**: Formalized in `Papers.arxiv_2507_05040.erratum_eq37_swapped_signs`. At $n = 2$ and $h = 1$, $\Delta_1^+(X(X+1)) = 2X + 2 \ne 2X$ and $\nabla_1^-(X(X-1)) = 2X - 2 \ne 2X$, so neither literally paired sequence satisfies Definition 2.
   - **Formalization**: Pair $\Delta_h^+$ with the step-$h$ falling factorial polynomials $(x)_n^{(h)} = \prod_{j=0}^{n-1}(x - jh)$ (`Polynomial.Rota.fallingStepPoly h n`) and $\nabla_h^-$ with the step-$h$ rising factorial polynomials $x^{\overline{n},(h)} = \prod_{j=0}^{n-1}(x + jh)$ (`Polynomial.Rota.risingStepPoly h n`), reducing at $h = 1$ to $x(x-1)\cdots(x-n+1)$ and $x(x+1)\cdots(x+n-1)$ respectively (`Papers.arxiv_2507_05040.erratum_eq37_sharp_repair`).

3. **Minor notation and domain remarks (`OCNMP_RT_finale_submitted_21_jan_2024.tex:249,264,277,284`, `arXiv:2507.05040v1`)**
   - Line 277 writes $\beta = (U')^{-1}$ where $Q$ was intended ($\beta = (Q')^{-1}$), and lines 249, 264, 277 implicitly specialize the step size $h > 0$ from line 239 to $h = 1$. Both `Polynomial.Rota` and `Papers.arxiv_2507_05040` retain general $h \ne 0$ with $h^{-1}$-normalized difference operators matching the continuous derivative $D$ as $h \to 0$.
   - Line 284 (and eq. (11) at line 325) writes infinite basic-polynomial series $\sum_{n=0}^{\infty} a_n p_n(x)$, which need not converge pointwise at general $x \in \mathbb{R}$ (`Papers.arxiv_2507_05040.erratum_formal_series_divergence`: for $a_k = 1$ and $p_k = (x)_k$, $|( -1 )_k| = k! \to \infty$). Algebraically this is captured faithfully by formal power series `PowerSeries ℝ` and degree-$N$ truncations `Polynomial.Rota.truncUmbral`, while on the uniform lattice $x_n = n h$ the evaluation truncates finitely at $k \le n$ (`Papers.arxiv_2507_05040.eval_latticePoint_truncUmbral`).
   - In the Appendix, eq. (41) (line 516) and eqs. (44)–(46) (lines 528–536) involve negative exponents $(a-1)^{n-1}$, $a^{k-2}$, $(a-1)^{n-2}$; these are formalized with the corresponding index hypotheses `1 ≤ n` and `2 ≤ n` in `Papers/arxiv_2507_05040/BinomialIdentities.lean` (while the boundary cases $n = 0, 1$ are covered by eqs. (39), (40), (43), (48)–(50)).

## Source & Attribution

- **Title**: *A new discretization of the Euler equation via the finite operator theory*
- **Author(s)**: Miguel A. Rodríguez, Piergiulio Tempesta
- **Copyright**: Copyright © 2024–2025 the author(s): Miguel A. Rodríguez, Piergiulio Tempesta
- **Source**: https://arxiv.org/abs/2507.05040 (`arXiv:2507.05040v1`); Open Comm. Nonl. Math. Phys. 12298 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, constructions, proofs, and counterexamples/repairs in both `Papers.arxiv_2507_05040` and the supporting `PaperLib.Algebra.Polynomial` modules are proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms (`megatheorem`s) or unproven hypotheses.

Minor source discrepancies and typos in Section 2.1 (`OCNMP_RT_finale_submitted_21_jan_2024.tex:249,264,277,284`) are documented in `## Formalization Notes`, together with explicit counterexample and sharp-repair theorems in `Papers/arxiv_2507_05040/FiniteOperatorSection.lean`.

## Module Map

### Paper Modules (`Papers.arxiv_2507_05040`)

- `Papers/arxiv_2507_05040.lean`: Root export module importing all paper modules below.
- `Papers/arxiv_2507_05040/BinomialIdentities.lean`: Appendix alternating binomial moment identities (eqs. (37)–(50), indicial moment eq. (51)) and mutual binomial inversion (`binomial_inversion_iff`).
- `Papers/arxiv_2507_05040/FiniteOperatorSection.lean`: Section 2 instantiation on `ℝ[X]` (Definitions 1–2, Corollary 1, Pincherle derivative, Heisenberg–Weyl relation, Rota `*`-product and Leibniz rule, Remark 1 umbral correspondence, plus Section 2.1 formalization notes counterexamples and adjusted formulations).
- `Papers/arxiv_2507_05040/LatticeCalculus.lean`: Section 3 uniform lattice `x_n = n h`, `(x)_k` lattice evaluations (eq. (10)), Newton–Gregory expansion (eq. (12)) and inverse coefficients (eq. (13)), discrete derivatives (eqs. (15)–(16)), lattice Rota `*`-product and Leibniz rule (eq. (6)).
- `Papers/arxiv_2507_05040/DiscreteEuler.lean`: Sections 4.1–4.2 step-by-step derivation from the Rota-algebra Euler equation (eq. (18)) through eq. (24) to the three-point discrete Euler equation (eq. (30)), and rigorous `C²` continuous limit (`h → 0`, `n h → x`) recovering `x^2 u'' + a x u' + b u = 0` (eq. (17)).
- `Papers/arxiv_2507_05040/EulerSolutions.lean`: Section 4.3 exact solutions of the continuous Euler ODE (distinct real roots, repeated real root with `log x`, and complex conjugate trig-log roots, with linear independence on `(0, ∞)`), discrete exact factorial solutions (eq. (33)), and complete Newton–Gregory classification of solutions to the discrete Euler equation.

### Reusable `PaperLib` Modules (`Polynomial.Rota`)

- `PaperLib/Algebra/Polynomial/FiniteOperatorCalculus.lean`: Shift operators `shiftOp`, shift-invariant subalgebra `shiftInvariantSubalgebra`, delta operators `IsDeltaOperator`, Pincherle derivative `pincherleDeriv`, step-`h` falling and rising factorial polynomials, Rota expansion theorem, commutativity of `𝒜_h`, and delta-operator kernel characterization.
- `PaperLib/Algebra/Polynomial/UmbralAlgebra.lean`: Neumann-series inversion `invShiftInvariant` in `𝒜_h`, Pincherle conjugate `betaOp = (Q')⁻¹`, Heisenberg–Weyl commutation relation `[Q, X β] = 1`, existence and uniqueness of basic polynomial sequences `basicPoly`, umbral equivalence `umbralEquiv`, Rota `*`-product `rotaMul` with restored Leibniz rule, and `PowerSeries` truncation map `truncUmbral`.
