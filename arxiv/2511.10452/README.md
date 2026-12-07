# Learning Parameter-Dependent Shear Viscosity from Data (`arXiv:2511.10452`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, neural-network shear viscosity parameterization, PDE-constrained adjoint-state formulation, and land/sea ice continuum models from Gonzalo G. de Diego and Georg Stadler, *"Learning parameter-dependent shear viscosity from data, with application to sea and land ice"*, `arXiv:2511.10452`.

## Formalization Notes

The following mathematical discrepancies were identified in the compiled LaTeX source (`main.tex`, `arXiv:2511.10452`) while formalizing Subsections 2.1 and 2.2. Each discrepancy is accompanied by a Lean-verified counterexample satisfying the paper's standing assumptions together with the amended formulation formalized in the corresponding module.

### 1. Missing Factor of `2` in the Invariant Dissipation Rate

- **Source location**: `main.tex` (`arXiv:2511.10452`), Subsection 2.1 (`\label{eq:dissipative_psi}`, lines 227 and 297–299).
- **Note**: Under the norm convention $|\mathbf{A}|^2 := \frac{1}{2}\mathrm{tr}(\mathbf{A}^2)$ (line 227) and the representation $\mathcal{C}(\mathbf{A}) = \psi_1(\iota_{\mathbf{A}})\mathbf{I} + \psi_2(\iota_{\mathbf{A}})\,\mathrm{dev}\,\mathbf{A}$, we have $\mathbf{S}\mathbf{u} : \mathbf{S}\mathbf{u} = \mathrm{tr}((\mathbf{S}\mathbf{u})^2) = 2|\mathbf{S}\mathbf{u}|^2$, so the exact dissipation rate is
  $$\mathcal{C}(\mathbf{D}\mathbf{u}) : \mathbf{D}\mathbf{u} = \psi_1(\iota_{\mathbf{D}\mathbf{u}})(\nabla\cdot\mathbf{u}) + 2\,\psi_2(\iota_{\mathbf{D}\mathbf{u}})|\mathbf{S}\mathbf{u}|^2.$$
  Equation `\label{eq:dissipative_psi}` omits the factor of $2$ on the second term.
- **Lean counterexample & repair** ([`Isotropy.lean`](Papers/arxiv_2511_10452/Isotropy.lean)):
  - Counterexample: `Papers.arxiv_2511_10452.dissipation_eq298_factor_two_counterexample` exhibits smooth ($C^\infty$) linear velocity fields $\mathbf{u}(x,y) = (x + y, y)$ and constitutive coefficients satisfying $\mathcal{C}(0) = 0$ where $\mathcal{C}(\mathbf{D}\mathbf{u}) : \mathbf{D}\mathbf{u} > 0$ while the un-doubled expression is strictly negative, and vice versa.
  - Amended identity: `Papers.arxiv_2511_10452.dissipation_isotropicModel2_strainRate2_eq`.

### 2. Missing Factor of `2` in the Deviatoric Potential Derivatives (2D and 1D)

- **Source location**: `main.tex` (`arXiv:2511.10452`), Subsection 2.1 (`\label{eq:potential_of_dissipation}`, lines 255–262 and 280–284) and Subsection 2.2 (lines 360–365).
- **Note**: Under $|\mathbf{A}|^2 = \frac{1}{2}\mathrm{tr}(\mathbf{A}^2)$, the directional derivative of $|\mathbf{S}\mathbf{u}|$ at $\mathbf{S}\mathbf{u} \neq 0$ in direction $\mathbf{v}$ is $\frac{\mathbf{S}\mathbf{u} : \mathbf{S}\mathbf{v}}{2|\mathbf{S}\mathbf{u}|}$. Consequently:
  1. Using $\frac{\partial j}{\partial |\mathbf{S}\mathbf{u}|} = \psi_2(\iota_{\mathbf{D}\mathbf{u}})|\mathbf{S}\mathbf{u}|$ in the variation of $\mathcal{J}(\mathbf{u}) = \int_\Omega (j(\iota_{\mathbf{D}\mathbf{u}}) - p(\nabla\cdot\mathbf{u}))\,dx - \Phi(\mathbf{u})$ yields $\frac{1}{2}\psi_2(\iota_{\mathbf{D}\mathbf{u}})(\mathbf{S}\mathbf{u} : \mathbf{S}\mathbf{v})$ rather than the weak-Stokes term $\psi_2(\iota_{\mathbf{D}\mathbf{u}})(\mathbf{S}\mathbf{u} : \mathbf{S}\mathbf{v})$ written in lines 281–284. Matching the weak Stokes equation requires $\frac{\partial j}{\partial |\mathbf{S}\mathbf{u}|} = 2\,\psi_2(\iota_{\mathbf{D}\mathbf{u}})|\mathbf{S}\mathbf{u}|$.
  2. Similarly, in the 1D reduced setting ($|\mathbf{S}\mathbf{u}| = \frac{1}{2}|u_y|$), differentiating $j(|\mathbf{S}\mathbf{u}|) = \int_0^{|\mathbf{S}\mathbf{u}|} \psi(s)s\,ds$ (line 363) yields $-\frac{1}{4}\partial_y(\psi(\frac{1}{2}|u_y|)u_y)$ rather than $-\frac{1}{2}\partial_y(\psi(\frac{1}{2}|u_y|)u_y)$. Matching `\label{eq:one_dim_momentum_balance}` requires $j(|\mathbf{S}\mathbf{u}|) = 2\int_0^{|\mathbf{S}\mathbf{u}|} \psi(s)s\,ds$.
- **Lean counterexamples & repairs** ([`Variational.lean`](Papers/arxiv_2511_10452/Variational.lean), [`VariationalWitnesses.lean`](Papers/arxiv_2511_10452/VariationalWitnesses.lean), [`SimplifiedFlows.lean`](Papers/arxiv_2511_10452/SimplifiedFlows.lean)):
  - Counterexamples: `Papers.arxiv_2511_10452.stokes_variation_eq259_factor_two_counterexample` (on unit square `(0,1)²` with Poiseuille Stokes flow) and `Papers.arxiv_2511_10452.reducedDissipation_eq363_factor_two_counterexample` (on `(0,1)`).
  - Amended theorems: `Papers.arxiv_2511_10452.hasDerivAt_comp_principalInvariants2_two`, `Papers.arxiv_2511_10452.hasDerivAt_stokesEnergy_two`, `Papers.arxiv_2511_10452.isMinOn_stokesFieldEnergy_iff_weakStokes`, and `Papers.arxiv_2511_10452.hasDerivAt_comp_half_abs_reducedDissipationPotential`.

### 3. Non-Necessity of Decoupled Sign Conditions Under Joint Invariant Dependence

- **Source location**: `main.tex` (`arXiv:2511.10452`), Subsection 2.1 (`\label{eq:dissipative_psi_2}`, lines 301–313).
- **Note**: Lines 301–305 state that independence of $\mathrm{tr}\,\mathbf{D}\mathbf{u}$ and $\mathbf{S}\mathbf{u}$ makes universal dissipativity $\mathcal{C}(\mathbf{D}\mathbf{u}) : \mathbf{D}\mathbf{u} \ge 0$ equivalent to $\psi_1(\iota_{\mathbf{D}\mathbf{u}})(\nabla\cdot\mathbf{u}) \ge 0$ and $\psi_2(\iota_{\mathbf{D}\mathbf{u}}) \ge 0$ for all velocity fields $\mathbf{u}$. While sufficiency always holds and necessity holds on the decoupled axes ($\mathbf{S}\mathbf{u} = 0$ and $\nabla\cdot\mathbf{u} = 0$), when $\psi_1$ and $\psi_2$ both depend on the pair $\iota_{\mathbf{D}\mathbf{u}} = (\mathrm{tr}\,\mathbf{D}\mathbf{u}, |\mathbf{S}\mathbf{u}|)$, a positive shear contribution $2\psi_2 |\mathbf{S}\mathbf{u}|^2$ can compensate a negative volumetric term $\psi_1(\nabla\cdot\mathbf{u})$ at points where both $\nabla\cdot\mathbf{u} \neq 0$ and $|\mathbf{S}\mathbf{u}| > 0$—even when $\mathcal{C}$ derives from a globally strictly convex $C^\infty$ potential $j$ with $\mathcal{C}(0) = 0$. Without a convex potential, $\psi_2$ can likewise become negative at coupled points.
- **Lean counterexamples & repairs** ([`Isotropy.lean`](Papers/arxiv_2511_10452/Isotropy.lean), [`SimplifiedFlows.lean`](Papers/arxiv_2511_10452/SimplifiedFlows.lean)):
  - Counterexamples: `Papers.arxiv_2511_10452.dissipation_coupled_eq304_counterexample` (using the $C^\infty$ globally strictly convex rational potential $j(t, s) = 10 t^2 + 10 s^2 - \frac{t}{1+t^2}\frac{s^2}{1+s^2}$ where $\psi_1(1/100, 1) \cdot (1/100) < 0$ despite universal dissipativity) and `Papers.arxiv_2511_10452.dissipation_coupled_psi2_neg_counterexample`.
  - Amended statements: `Papers.arxiv_2511_10452.dissipation_nonneg_of_psi_nonneg`, `Papers.arxiv_2511_10452.psi1_zero_shear_nonneg_of_forall_dissipative`, `Papers.arxiv_2511_10452.psi2_incompressible_nonneg_of_forall_dissipative` (yielding $\psi(s) = \psi_2(0, s) \ge 0$ unconditionally in Subsection 2.2), `Papers.arxiv_2511_10452.dissipation_decoupled_iff` (full equivalence when $\psi_1 = \psi_1(\mathrm{tr}\,\mathbf{D}\mathbf{u})$ and $\psi_2 = \psi_2(|\mathbf{S}\mathbf{u}|)$), and `Papers.arxiv_2511_10452.psi2_nonneg_of_convex_potential`.

### 4. Sign of the Forcing Potential `Φ` in Convexity of `J`

- **Source location**: `main.tex` (`arXiv:2511.10452`), Subsection 2.1 (lines 274 and 287).
- **Note**: Line 274 defines $\mathcal{J}(\mathbf{u}) = \int_\Omega (j(\iota_{\mathbf{D}\mathbf{u}}) - p(\nabla\cdot\mathbf{u}))\,dx - \Phi(\mathbf{u})$, where $\Phi(\mathbf{u})$ is subtracted. Line 287 then states that $\mathcal{J}$ is strictly convex if $\Phi$ is convex. Subtracting a strictly convex $\Phi$ contributes a concave term $-\Phi(\mathbf{u})$ and can render $\mathcal{J}$ non-convex; convexity of $\mathcal{J}$ requires $-\Phi$ to be convex, i.e., $\Phi$ **concave** (note that quadratic ocean drag in Section 4 has the concave potential $\phi(u) = -\frac{1}{3}\rho_o C_o |u_o - u|^3$).
- **Lean counterexample & repair** ([`VariationalWitnesses.lean`](Papers/arxiv_2511_10452/VariationalWitnesses.lean), [`Variational.lean`](Papers/arxiv_2511_10452/Variational.lean)):
  - Counterexample: `Papers.arxiv_2511_10452.stokes_energy_convex_phi_not_convex_counterexample` (on `(0,1)²` with strictly convex $j(t, s) = \frac{1}{2} t^2 + s^2$ and strictly convex $\Phi(\mathbf{u}) = 100 \int_\Omega \|\mathbf{u}\|^2\,dx$, showing $\mathcal{J}$ is non-convex).
  - Amended theorem: `Papers.arxiv_2511_10452.strictConvexOn_stokesFieldEnergy` (requiring `ConcaveOn ℝ Set.univ Φ`, `StrictConvexOn` for $j$, $j(t, 0) \le j(t, s)$, and a.e.-injectivity of the strain-rate map on $V$).

### 5. Monotonicity in `|S u|` Required to Transfer Strict Convexity of `j` to `D u`

- **Source location**: `main.tex` (`arXiv:2511.10452`), Subsection 2.1 (lines 253 and 287).
- **Note**: Line 287 concludes strict convexity of $\mathcal{J}$ from strict convexity of $j(\mathrm{tr}\,\mathbf{D}\mathbf{u}, |\mathbf{S}\mathbf{u}|)$ in the invariant variables $(t, s) \in \mathbb{R} \times \mathbb{R}_{\ge 0}$. Because $\mathbf{A} \mapsto |\mathrm{dev}\,\mathbf{A}|$ is convex (a seminorm rather than linear), a strictly convex $j(t, s)$ transfers to $\mathbf{A} \mapsto j(\mathrm{tr}\,\mathbf{A}, |\mathrm{dev}\,\mathbf{A}|)$ only when $s \mapsto j(t, s)$ is also nondecreasing on $[0, \infty)$ (which holds automatically whenever $j(t, \cdot)$ is convex and $\partial_s j(t, 0) = 0$ per `\label{eq:potential_of_dissipation}`). In addition, passing from $\mathbf{D}\mathbf{u}$ to $\mathbf{u} \in V$ requires $\mathbf{u} \mapsto \mathbf{D}\mathbf{u}$ to be a.e.-injective on $V$ (e.g., via Dirichlet boundary conditions).
- **Lean counterexample & repair** ([`VariationalWitnesses.lean`](Papers/arxiv_2511_10452/VariationalWitnesses.lean), [`Variational.lean`](Papers/arxiv_2511_10452/Variational.lean)):
  - Counterexample: `Papers.arxiv_2511_10452.comp_principalInvariants2_not_convex_without_mono_counterexample` shows that $j(t, s) = t^2 + (s - 1)^2$ is globally strictly convex on $\mathbb{R}^2$, yet $\mathbf{A} \mapsto j(\mathrm{tr}\,\mathbf{A}, |\mathrm{dev}\,\mathbf{A}|)$ fails convexity on symmetric $2 \times 2$ matrices.
  - Amended theorems: `Papers.arxiv_2511_10452.strictConvexOn_comp_principalInvariants2` and `Papers.arxiv_2511_10452.strictConvexOn_comp_principalInvariants2_of_hasDerivWithinAt`.

## Source & Attribution

- **Title**: *Learning parameter-dependent shear viscosity from data, with application to sea and land ice*
- **Author(s)**: Gonzalo G. de Diego, Georg Stadler
- **Copyright**: Copyright © 2026 Gonzalo G. de Diego, Georg Stadler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10452 (`arXiv:2511.10452v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions and theorems compile in Lean 4 (`v4.36.0`) with zero `sorry`s and depend solely on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**: All analytical definitions, identities, representation theorems, variational formulations, PDE reductions, neural-network architectural properties, loss and error functionals, discrete `P₁` adjoint-gradient formulas, and land-ice (Glen's law, inclined-slab BVP, Arolla basal friction) and sea-ice (mass balance, quadratic drag, hat ocean profile, Hibler viscous-plastic 2D/1D rheology) theorems across Sections 2, 3, and 4, `figures/slab.tex`, and the free-drift sensitivity analysis in Subsection 5.2.
- **Outside deductive scope**: Empirical numerical optimization experiments run with PyTorch LBFGS/ADAM and Firedrake (Tables 1–3, Figures 2–7), synthetic Gaussian noise sampling, 2D finite-element numerical solves over the Arolla glacier geometry, and Lagrangian discrete-element simulations with *SubZero* are software experiments rather than analytical propositions; the underlying loss functionals, 50-cell uniform `P₁` space, adjoint differentiation rule, error metrics $\epsilon_s$ and $\epsilon_v$, and constitutive equations are formalized.

## Section-to-Module Mapping

| Paper Section | Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 2 & §2.1 (lines 154–252, 289–306) | [`Isotropy.lean`](Papers/arxiv_2511_10452/Isotropy.lean) | 2D strain-rate $\mathbf{D}\mathbf{u}$, deviatoric $\mathbf{S}\mathbf{u}$, scaled norm $\lvert\mathbf{A}\rvert = \sqrt{\frac{1}{2}\mathrm{tr}(\mathbf{A}^2)}$, principal invariants $\iota_{\mathbf{A}}$, full proof of the 2D isotropic representation theorem (Gurtin 1982, §37), Newtonian characterization, and thermodynamic dissipativity analysis (`isIsotropic2_iff_exists_psi`, `isLinear_isIsotropic2_iff`, `dissipation_decoupled_iff`) |
| §2.1 (lines 253–288, 307–314) | [`Variational.lean`](Papers/arxiv_2511_10452/Variational.lean) | Chain rule for $j(\iota_{\mathbf{D}\mathbf{u}})$ including $\mathbf{S}\mathbf{u} = 0$, strict convexity transfer to $\mathbb{S}_2$ and Stokesian energy functionals, Tonelli direct-method existence/uniqueness on reflexive Banach spaces, and equivalence with the weak Stokes equation (`hasDerivAt_comp_principalInvariants2_two`, `strictConvexOn_comp_principalInvariants2`, `existsUnique_isMinOn_stokesFieldEnergy`, `isMinOn_stokesFieldEnergy_iff_weakStokes`) |
| §2.1 Benchmarks & Discrepancies | [`VariationalWitnesses.lean`](Papers/arxiv_2511_10452/VariationalWitnesses.lean) | Unit-square Poiseuille and bubble velocity fields, joint non-vacuity witness (`exists_stokesFieldEnergy_nontrivial_witness`), and compiling counterexamples for the Subsection 2.1 discrepancies |
| §2.2 (lines 316–374) | [`SimplifiedFlows.lean`](Papers/arxiv_2511_10452/SimplifiedFlows.lean) | Exact 1D horizontal shear-flow reduction of $\mathbf{D}\mathbf{u}$, $\lvert\mathbf{S}\mathbf{u}\rvert = \frac{1}{2}\lvert u_y\rvert$, and momentum equations (`momentumBalance_shearVelocity2_iff`), 2D incompressible pressure elimination (`momentumBalance_incompressible_eq`), and reduced dissipation potential strict-convexity equivalence (`strictConvexOn_reducedDissipationPotential_iff_strictMonoOn`) |
| §2.3–2.5 & §3.1 (lines 375–465, 534–540) | [`NeuralInference.lean`](Papers/arxiv_2511_10452/NeuralInference.lean) | $\tanh$ + shifted-ELU (`eluPlusOne`) viscosity networks `ShearViscosityNetwork` with $C^1$/$C^\infty$ regularity and large-strain-rate saturation, $\ell_1$-regularized stress/velocity misfit and monotonicity penalty losses, continuum errors $\epsilon_s, \epsilon_v$, and Fréchet adjoint-state gradient theorem over the 50-cell uniform `P₁` space (`hasFDerivAt_p1DiscreteVelocityLoss`) |
| §3, `figures/slab.tex`, §4, §5.2 (lines 467–776) | [`Applications.lean`](Papers/arxiv_2511_10452/Applications.lean) | Arrhenius fluidity `arrheniusFluidity`, regularized Glen's law `glensLawViscosity`, existence & uniqueness of $C^2$ inclined-slab BVP solutions (`existsUnique_isInclinedSlabSolution_glensLaw`), Arolla basal friction `basalFrictionTangential`, sea-ice mass balance, concave quadratic drag potential `seaIceDragPotential1D`, hat profile `hatOceanVelocity`, Hibler 2D/1D viscous-plastic rheology (`hiblerPsi1`, `hiblerPsi2`, `hiblerShearViscosity1D`) with elliptical yield bound, and joint parameter benchmarks (`glensBenchmark_properties`, `seaIceBenchmark_properties`) |
| Umbrella Re-export | [`arxiv-2511.10452.lean`](Papers/arxiv_2511_10452/) | Top-level module re-exporting all six formalization submodules |
