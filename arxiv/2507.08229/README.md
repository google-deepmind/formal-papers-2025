# Nonresonance for Problems Involving $(p,q)$-Laplacian Equations with Nonlinear Perturbations (`arXiv:2507.08229v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Machine-checked Lean 4 formalization of the paper by Emer Lopera, Nsoki Mavinga, and Diana
Sanchez under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled preprint
`Manuscript.tex` (`arXiv:2507.08229v1`, submitted 2025-07-11) during
formalization in Lean 4, together with the corresponding statements and verified counterexamples in
`Papers/arxiv_2507_08229/ErrataCounterexamples.lean`.

### 1. Constraint Cone $\mathcal{C}$ in the Definition of $\Lambda_q$, $\tilde{\Lambda}_q$, and $\lambda_q$ (`arXiv:2507.08229v1`)

#### Source location (`arXiv:2507.08229v1`)

* `Manuscript.tex`, lines 148–171 (equations (5), (6), (7)):
  the paper defines the zero-mean-type sign-change cones
  $$\mathcal{C} := \left\{ w \in W \;\middle|\; \int_\Omega m(x)|w|^{q-2}w + \int_{\partial\Omega} \rho(x)|w|^{q-2}w = 0 \right\},$$
  $$\mathcal{C}_\theta := \left\{ w \in W^{1,\theta}(\Omega) \;\middle|\; \int_\Omega m(x)|w|^{\theta-2}w + \int_{\partial\Omega} \rho(x)|w|^{\theta-2}w = 0 \right\},$$
  and defines $\Lambda_q$, $\tilde{\Lambda}_q$, and $\lambda_q$ as Rayleigh infima restricted to
  $\mathcal{C} \setminus \{0\}$ and $\mathcal{C}_q \setminus \{0\}$ respectively.
* Affected downstream statements in `arXiv:2507.08229v1`:
  1. **Lemma 9 (iii)** (`Manuscript.tex`, lines 449, 467–481): claims that
     problem `(2)` admits no eigenvalue in $(-\infty, \Lambda_q]$.
  2. **Theorem 1** (`Manuscript.tex`, lines 183–185, 760–763): claims that the
     spectrum of problem `(2)` is $(\Lambda_q, \infty)$.
  3. **Corollary 1 (i) and (ii)** (`Manuscript.tex`, lines 187–193): claims
     that the Steklov-like ($m \equiv 0, \rho \equiv 1$) and Neumann-like ($m \equiv 1, \rho \equiv
     0$) spectra of `(2)` are $(\Gamma_q, \infty)$ and $(\Pi_q, \infty)$ with
     $\Gamma_q := \Lambda_q(0,1)$ and $\Pi_q := \Lambda_q(1,0)$.
  4. **Theorem 2** (`Manuscript.tex`, lines 200–208, 879–947): claims existence
     of a weak solution to `(1)` whenever $\max\{\lambda, \mu\} < \Lambda_q$.
  5. **Theorem 3** (`Manuscript.tex`, lines 212–223, 952–1089): claims existence
     of a weak solution to `(1)` whenever $\lambda < \Pi_q$, $\mu < \Gamma_q$, and
     $\Pi_q \mu + \Gamma_q \lambda < \Pi_q \Gamma_q$.

#### Mathematical discrepancy (`arXiv:2507.08229v1`)

Under standing condition `(C1)`, $\int_\Omega c_1 > 0$ and $\int_\Omega c_2 > 0$, so the weighted
energies $\|w\|_{c_1,p}^p$ and $\|w\|_{c_2,q}^q$ are equivalent to the full $W^{1,p}(\Omega)$ and
$W^{1,q}(\Omega)$ Sobolev norms without imposing a zero-mean constraint (unlike the unweighted case
$c_1 \equiv c_2 \equiv 0$ of `[MM]`, where constant functions lie in the kernel of the differential
operator and testing an eigenfunction against $w \equiv 1$ forces $u_\lambda \in \mathcal{C}$).

When $c_1, c_2 \not\equiv 0$, testing the eigenvalue equation (3) against a
constant no longer forces an eigenfunction $u_\lambda \in W \setminus \{0\}$ to belong to
$\mathcal{C}$:
* In the proof of Lemma 9 (iii) (`Manuscript.tex`, lines 476–480), testing
  (3) with $w = u_\lambda$ yields
  $$\|u_\lambda\|_{c_1,p}^p + \|u_\lambda\|_{c_2,q}^q = \lambda K_q(u_\lambda) \implies \lambda > \frac{\|u_\lambda\|_{c_2,q}^q}{K_q(u_\lambda)},$$
  which bounds $\lambda$ strictly above the **unconstrained** principal Rayleigh infimum over
  $W \setminus \{0\}$ (equivalently $W \setminus \eta$), whereas $u_\lambda$ need not lie in
  $\mathcal{C}$.
* Likewise, in the coercivity estimates of Theorem 2 (`Manuscript.tex`, line 911)
  and Theorem 3 (`Manuscript.tex`, lines 997–998), the inequality
  $K_q(u) \le \Lambda_q^{-1} \|u\|_{c_2,q}^q$ is applied to arbitrary $u \in W$, which requires
  $\Lambda_q$ to be the unconstrained infimum over $W \setminus \{0\}$.

Note also that `[BLMG, Theorem 1]` (cited at `Manuscript.tex`, line 195 for Corollary 1 (i))
defines $\Gamma_q$ as the unconstrained infimum over
$W \setminus \{w \in W : \int_{\partial\Omega} |w|^q = 0\}$.

#### Verified counterexamples on `unitBallR2` (`arXiv:2507.08229v1`)

All counterexamples below are formalized and machine-checked on the 2-dimensional open unit ball
$\Omega = B(0,1) \subset \mathbb{R}^2$ (`unitBallR2`, $N = 2$) in
`Papers/arxiv_2507_08229/ErrataCounterexamples.lean`, satisfying all standing paper hypotheses
`(C1)`–`(C5)` and $p \neq q \in (1, \infty)$:

1. **Neumann eigenvalue counterexample** (`neumann_Lambda_q_lt_Lambda_q_constr_unitBallR2` and
   `neumann_isEigenvalue_at_Lambda_q_constr_unitBallR2`):
   Let $N = 2$, $\Omega = B(0,1)$, $p = 2$, $q = 3$, $c_1 \equiv 1$, $c_2 \equiv 1$, $m \equiv 1$,
   and $\rho \equiv 0$. Testing with $u \equiv 1$ gives the unconstrained infimum
   $\Lambda_3(1,0) = 1$, whereas compactness of $W^{1,3}(\Omega) \hookrightarrow L^3(\Omega)$ and
   connectedness of $\Omega$ imply strictly $1 < \lambda_3^{\mathrm{constr}}(1,0) \le
   \Lambda_3^{\mathrm{constr}}(1,0)$ (any function with $\nabla v = 0$ and $\int_\Omega |v|^3 = 1$
   is a nonzero constant $a \neq 0$, which cannot satisfy $\int_\Omega |v|v = |a|a|\Omega| = 0$).
   Since $\Lambda_3^{\mathrm{constr}}(1,0) > 1 = \Lambda_3(1,0)$, $\lambda =
   \Lambda_3^{\mathrm{constr}}(1,0)$ **is** an eigenvalue of problem `(2)`, giving a counterexample to the
   constrained-$\mathcal{C}$ statements of Lemma 9 (iii), Theorem 1, and Corollary 1 (ii).
2. **Steklov eigenvalue counterexample**
   (`steklov_exists_isEigenvalue_at_Lambda_q_constr_unitBallR2`):
   Let $N = 2$, $\Omega = B(0,1)$, $p = 3$, $q = 2$, $c_1 \equiv 1$, $m \equiv 0$, and
   $\rho \equiv 1$. On $\mathcal{C}$, $\int_{\partial\Omega} w\,d\sigma = 0$, so Poincaré–Friedrichs
   with boundary-mean functional yields a positive lower bound $\gamma_{\mathrm{low}} \le
   \Lambda_2^{\mathrm{constr}}(0,1)$ independent of $\varepsilon > 0$ for $c_2 \equiv \varepsilon$,
   whereas testing $u \equiv 1$ gives $\Lambda_2(0,1) \le \varepsilon |\Omega| / |\partial\Omega|$.
   Choosing $\varepsilon > 0$ sufficiently small yields $\Lambda_2(0,1) <
   \Lambda_2^{\mathrm{constr}}(0,1)$, so $\lambda = \Lambda_2^{\mathrm{constr}}(0,1)$ is an
   eigenvalue of `(2)`, giving a counterexample to the constrained-$\mathcal{C}$ statement of
   Corollary 1 (i).
3. **Nonresonance counterexamples** (`not_exists_weakSolution_below_Lambda_q_constr_unitBallR2` and
   `not_exists_weakSolution_below_constr_line_unitBallR2`):
   Let $N = 2$, $\Omega = B(0,1)$, $p = 2$, $q = 3$ ($r = \max\{2,3\} = 3 > N$, so $r^* = r_* =
   \infty$), $c_1 \equiv 1$, $c_2 \equiv 1$, $m \equiv 1$, $\rho \equiv 0$,
   $f(x,u) := u + |u|u + 1$, and $g(x,u) := 0$. Then $F(x,u) = \frac{1}{2}u^2 + \frac{1}{3}|u|^3 +
   u$ satisfies $\limsup_{|u|\to\infty} 3F(x,u)/|u|^3 = 1$ uniformly on $\overline{\Omega}$, so
   with $\lambda = 1$ and $\mu = 0$ both $\max\{\lambda, \mu\} = 1 < \Lambda_3^{\mathrm{constr}}(1,0)$
   and $\Pi_3^{\mathrm{constr}} \mu + \Gamma_3^{\mathrm{constr}} \lambda <
   \Pi_3^{\mathrm{constr}} \Gamma_3^{\mathrm{constr}}$ hold. However, testing Definition 1
   against $\varphi \equiv 1$ gives
   $$\int_\Omega u + \int_\Omega |u|u = \int_\Omega (u + |u|u + 1) = \int_\Omega u + \int_\Omega |u|u + |\Omega|,$$
   forcing $0 = |\Omega| > 0$; hence `(1)` has **no** weak solution in $W^{1,3}(\Omega)$, refuting
   the constrained-$\mathcal{C}$ statements of Theorems 2 and 3.

#### Formalization resolution

In `Papers.arxiv_2507_08229`, both the unconstrained Rayleigh infima (`Lambda_q`,
`tildeLambda_q`, `lambda_q`, over $W \setminus \{0\}$ and $W^{1,q}(\Omega) \setminus \{0\}$) and
the paper's constrained-cone infima (`Lambda_q_constr`, `tildeLambda_q_constr`, `lambda_q_constr`,
over $\mathcal{C} \setminus \{0\}$ and $\mathcal{C}_q \setminus \{0\}$) are defined in
`VariationalProps.lean`. Results valid for both (Proposition 6, Proposition 7, and
Lemma 9 (i)–(ii)) are proved in both forms, while Lemma 9
(iii), Lemmas 11, 12, 13, Theorem 1, Corollary 1, and Theorems 2 and
3 are proved over the unconstrained principal Rayleigh infimum `Lambda_q`, where
every step of the authors' variational proofs holds unconditionally.

### 2. Connectedness of $\Omega$ and Dimension $N \ge 2$ (`arXiv:2507.08229v1`)

#### Source location (`arXiv:2507.08229v1`)

* `Manuscript.tex`, line 81 ($\Omega$ is a bounded domain in $\mathbb{R}^N$, $N \ge 2$, with
  smooth boundary $\partial\Omega$, generalized in Lean to `IsBoundedLipschitzDomain`) and line
  122 ($r^* = rN/(N-r)$ for $r < N$, line 128 $r_* = r(N-1)/(N-r)$ for $r < N$).

#### Mathematical context and formalization convention

In PDE literature, a "domain" $\Omega \subset \mathbb{R}^N$ denotes a nonempty connected open set,
and boundary trace formulas with exponent $r(N-1)/(N-r)$ presuppose $N \ge 2$:
* Connectedness (`IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))`) is required for the
  weighted norm equivalence `[BLMG, Lemma 1]` (`exists_pos_mul_norm_rpow_le_weightedEnergy`): on a
  disconnected open set $\Omega = \Omega_1 \sqcup \Omega_2$ with $\operatorname{supp}(c_i) \subset
  \Omega_1$, a function equal to $0$ on $\Omega_1$ and $1$ on $\Omega_2$ has vanishing
  $\|\cdot\|_{c_i,\theta}$-energy while being nonzero in $W^{1,\theta}(\Omega)$.
* Dimension $N \ge 2$ (`hN : 2 ≤ N`) is required both for the $(N-1)$-dimensional boundary Sobolev
  trace exponent $r_*$ and for constructing smooth interior/boundary-disjoint bump functions in
  $\mathcal{C} \setminus \eta$.

Both standard PDE conventions are stated explicitly as `hN : 2 ≤ N`,
`hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N)))`, and
`hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N)))`.

### 3. Boundary Weight $\rho \in L^\infty(\partial\Omega)$ in Condition `(C2)` (`arXiv:2507.08229v1`)

#### Source location (`arXiv:2507.08229v1`)

* `Manuscript.tex`, line 110: condition `(C2)` states $m, \rho \in L^\infty(\Omega)$, $m \ge 0$
  a.e. in $\Omega$, $\rho \ge 0$ a.e. on $\partial\Omega$, and $\int_\Omega m + \int_{\partial\Omega}
  \rho > 0$.
* `Manuscript.tex`, lines 270, 413, and 497: line 270 defines $\|\cdot\|_{\partial\Omega,\infty}$
  on $L^\infty(\partial\Omega)$, line 413 explicitly invokes "$m \in L^\infty(\Omega)$ and
  $\rho \in L^\infty(\partial\Omega)$" in the proof of Proposition 7, and line 497 estimates
  $\int_{\partial\Omega} \rho(x)|w|^q \le \|\rho\|_\infty \|w\|_{\partial\Omega,q}^q$.

#### Formalization resolution

In `Papers/arxiv_2507_08229/Preliminaries.lean`, `CondC2` specifies
`MemLp m ⊤ (volume.restrict Ω)` and `MemLp ρ ⊤ (euclideanSurfaceMeasure Ω)` ($\rho \in
L^\infty(\partial\Omega)$), resolving the minor domain-notation slip on `Manuscript.tex:110`
in agreement with `Manuscript.tex:270, 413, 497`.

## Source & Attribution

- **Title**: *Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear perturbations*
- **Author(s)**: Emer Lopera, Nsoki Mavinga, Diana Sanchez
- **Copyright**: Copyright © 2025 Emer Lopera, Nsoki Mavinga, Diana Sanchez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.08229 (`arXiv:2507.08229v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

* **Exact version formalized**: `arXiv:2507.08229v1` (`Manuscript.tex`,
  submitted 2025-07-11).
* **Canonical carriers**: Bounded Lipschitz domains
  `TauCeti.PDE.IsBoundedLipschitzDomain`, Sobolev spaces `TauCeti.W1p`, surface Hausdorff measure
  `TauCeti.PDE.euclideanSurfaceMeasure`, boundary traces `TauCeti.PDE.euclideanFrontierTraceLp`,
  and Nemytskii / $p$-Laplace variational infrastructure from
  `PaperLib.Analysis.Sobolev.SubcriticalTrace.Euclidean`,
  `PaperLib.Analysis.Variational.NemytskiiDifferentiability`,
  `PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution`,
  `PaperLib.Analysis.Sobolev.WkpReflexive`,
  `PaperLib.Analysis.Variational.DirectMethod`, and
  `PaperLib.Analysis.Variational.Ekeland`.
* **Formalization notes & counterexamples**: Several downstream spectral and nonresonance results in
  `arXiv:2507.08229v1` fail when $\Lambda_q$ is restricted to the sign-change cone
  $\mathcal{C} \setminus \{0\}$, and hold unconditionally over the unconstrained principal
  Rayleigh infimum $\Lambda_q$. Concrete verified counterexamples on `unitBallR2` are proved in
  `Papers/arxiv_2507_08229/ErrataCounterexamples.lean` and documented in
  `## Formalization Notes`.

## Module Structure

* `Papers/arxiv_2507_08229/Preliminaries.lean`: Hypotheses `(C1)`–`(C5)`, subcritical interior
  and boundary Sobolev exponents, inclusions `toW1p` / `toW1q`, and compact trace embeddings.
* `Papers/arxiv_2507_08229/WeightedNorms.lean`: Weighted energies `weightedEnergy`, weighted norm
  equivalence (`[BLMG, Lemma 1]`), weak pairing `weakFormB`, `IsWeakSolution`, `IsEigenvalue`,
  and spectral weight `K_q`.
* `Papers/arxiv_2507_08229/VariationalProps.lean`: Fréchet differentiability and $C^1$ regularity
  of Dirichlet and weighted $L^p$ functionals (Propositions 4 and 5), cones
  `coneC` / `coneCTheta`, zero-weight sets `zeroWeightSet` / `zeroWeightSet_W`, and
  unconstrained/constrained Rayleigh infima (Proposition 6).
* `Papers/arxiv_2507_08229/SpectralPositivity.lean`: Nonemptiness of
  $\mathcal{C} \setminus \eta$ and $\mathcal{C}_q \setminus \eta_q$, unit-sphere equality and
  positivity of $\lambda_q$ and $\lambda_q^{\mathrm{constr}}$ (Proposition 7), and
  positivity of eigenvalues and $K_q(u_\lambda)$ (Proposition 8).
* `Papers/arxiv_2507_08229/RayleighFunctional.lean`: Lemma 9 (i)–(iii),
  the Rayleigh functional `rayleighFunctional`, and its critical-point equivalence with eigenvalues.
* `Papers/arxiv_2507_08229/SpectrumSubcritical.lean`: Coercivity (Lemma 10) and
  direct-method eigenvalue existence when $q < p$ (Lemma 11).
* `Papers/arxiv_2507_08229/NehariManifold.lean`: Nehari manifold `NehariSet`, nonemptiness, and
  norm boundedness of minimizing sequences when $p < q$ (Lemma 12 (i)–(ii)).
* `Papers/arxiv_2507_08229/SpectrumSupercritical.lean`: Attainment of the Nehari infimum
  (Lemma 12 (iii)–(iv)), Lagrange-multiplier eigenvalue existence when $p < q$
  (Lemma 13), and complete spectrum characterization (Theorem 1,
  Corollary 1).
* `Papers/arxiv_2507_08229/NonlinearFunctional.lean`: Differentiability and $C^1$ regularity of the
  nonlinear energy functional `nonlinearFunctional` under `(C1)`–`(C5)`.
* `Papers/arxiv_2507_08229/PalaisSmale.lean`: Bounded Palais–Smale compactness (Proposition 14)
  and Ekeland critical-point existence under energy coercivity.
* `Papers/arxiv_2507_08229/Nonresonance.lean`: Repaired nonresonance existence theorems
  (Theorem 2, Theorem 3) and joint non-vacuity witness on `unitBallR2`.
* `Papers/arxiv_2507_08229/ErrataCounterexamples.lean`: Counterexamples on `unitBallR2` refuting
  the constrained-$\mathcal{C}$ statements of Lemma 9 (iii), Theorem 1,
  Corollary 1 (i)–(ii), Theorem 2, and Theorem 3.

## Source Correspondence

| Source label (`Manuscript.tex` line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| `(C1)`–`(C5)` (105–129) | `SubcriticalInteriorExponent`, `SubcriticalBoundaryExponent`, `CondC1`–`CondC5` | Bounded Lipschitz domain $\Omega \subset \mathbb{R}^N$, $c_i, m \in L^\infty(\Omega)$, $\rho \in L^\infty(\partial\Omega)$, $f, g \in C(\overline{\Omega}\times\mathbb{R})$, subcritical growth exponents $r^* - 1, r_* - 1$ | Exact predicate equivalences and extension `ae_abs_g_le_surface_of_condC3_condC5` | `MeasureTheory.MemLp`, `euclideanSurfaceMeasure`, `ContinuousOn` | Typo $m,\rho \in L^\infty(\Omega)$ resolved to $\rho \in L^\infty(\partial\Omega)$ per line 413 | `FAITHFUL` |
| Definition 1 (132–138) | `weakFormB`, `IsWeakSolution`, `isWeakSolution_iff`, `isWeakSolution_iff_fderiv_eq_zero` | Bounded Lipschitz domain $\Omega \subset \mathbb{R}^N$, $1 \le p,q < \infty$, test function $\varphi \in W^{1,\max\{p,q\}}(\Omega)$ | Weak identity of Definition 1 for all $\varphi \in W$ and equivalence $J'(u)=0$ | `TauCeti.W1p`, `pLaplacePairing`, `traceLq` | Canonical Sobolev/trace carriers; no surrogate spaces | `FAITHFUL` |
| Definition 2 / eq. (3) (140–146) | `IsEigenvalue`, `isEigenvalue_iff`, `isEigenvalue_iff_exists_ne_zero_fderiv_eq_zero` | Bounded Lipschitz domain $\Omega \subset \mathbb{R}^N$, $1 \le p,q < \infty$ | Existence of $u_\lambda \in W \setminus \{0\}$ satisfying eq. (3) and $J'_\lambda(u_\lambda)=0$ | `TauCeti.W1p`, `pLaplacePairing`, `traceLq` | Exact eigenfunction non-triviality $u_\lambda \ne 0$ | `FAITHFUL` |
| Eq. (4), eqs. (5)–(8) (148–178) | `coneC`, `coneCTheta`, `sphereC1Theta`, `zeroWeightSet*`, `Lambda_q*`, `tildeLambda_q*`, `lambda_q*`, `K_q`, `K_q_W` | Bounded Lipschitz domain $\Omega \subset \mathbb{R}^N$, weights $c_1, c_2, m, \rho$, $1 \le p, q < \infty$ | Exact definitions of $\mathcal{C}, \mathcal{C}_\theta, \mathcal{C}_{1,\theta}, \eta, K_q$, unconstrained `Lambda_q`/`tildeLambda_q`/`lambda_q`, and constrained `*_constr` | `TauCeti.W1p`, `weightedEnergy`, `K_q`, `sInf` in `ℝ≥0∞` | Explicit constrained vs unconstrained separation; zero junk division via `ℝ≥0∞` | `FAITHFUL` |
| Proposition 4 (282–291) | `hasFDerivAt_pDirichletEnergy_w1p`, `contDiff_pDirichletEnergy_w1p`, `hasFDerivAt_weightedEnergy_w1p` | Bounded domain $\Omega$, $1 < p < \infty$ | $C^1$ regularity and Fréchet derivative of $I_1(u) = \frac{1}{p}\int_\Omega \lvert \nabla u \rvert^p$ | `TauCeti.PDE.pDirichletEnergy`, `TauCeti.PDE.pLaplacePairing` | Universe-polymorphic/canonical `W1p` energy without duplicate operators | `FAITHFUL` |
| Proposition 5 (352–361) | `hasFDerivAt_weightedLpPower_real`, `contDiff_weightedLpPower_real` | Measure space $(X,\mu)$, $1 < p < \infty$, $c \in L^\infty(\mu)$ | $C^1$ regularity and Fréchet derivative of $I_2(u) = \frac{1}{p}\int c \lvert u \rvert^p$ | `MeasureTheory.weightedLpPower`, `MeasureTheory.weightedLpPowerFDeriv` | Generalized beyond $\Omega$ to arbitrary measure spaces | `GENERALIZES` |
| Proposition 6 (369–390) | `Lambda_q_ennreal_eq_sInf_diff_zeroWeightSet`, `Lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet`, `tildeLambda_q_ennreal_eq_sInf_diff_zeroWeightSet`, `tildeLambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet`, `lambda_q_ennreal_eq_sInf_diff_zeroWeightSet`, `lambda_q_constr_ennreal_eq_sInf_diff_zeroWeightSet` | Bounded preconnected Lipschitz domain $\Omega$, $c_i \in L^\infty(\Omega)$, $c_i \ge 0$ a.e., $\int_\Omega c_i > 0$ | Equivalence of Rayleigh infima over $S \setminus \{0\}$ and $S \setminus \eta$ (both unconstrained and constrained to $\mathcal{C}$ / $\mathcal{C}_q$) | `coneC`, `coneCTheta`, `zeroWeightSet_W`, `zeroWeightSet`, `weightedEnergy`, `K_q` | Connectedness made explicit for norm positivity (`## Formalization Notes` §2) | `FAITHFUL` |
| Proposition 7 (395–424) | `lambda_q_ennreal_eq_sInf_sphere`, `lambda_q_eq_sInf_sphere`, `lambda_q_constr_ennreal_eq_sInf_sphereC1Theta`, `lambda_q_constr_eq_sInf_sphereC1Theta`, `lambda_q_pos`, `lambda_q_constr_pos` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)` | Normalized unit-sphere infimum equalities $\lambda_q = \inf_{\mathcal{C}_{1,q} \setminus \eta} \Vert w\Vert_{c_2,q}^q$ and positivity $0 < \lambda_q, 0 < \lambda_q^{\mathrm{constr}}$ | `lambda_q`, `lambda_q_constr`, `sphereC1Theta`, `zeroWeightSet`, `exists_pos_mul_norm_rpow_le_weightedEnergy` | Explicit $N \ge 2$ and connectedness (`## Formalization Notes` §2); nonemptiness of $\mathcal{C}_{1,q} \setminus \eta$ proved | `FAITHFUL` |
| Proposition 8 (426–435) | `eigenvalue_pos_and_K_q_W_pos`, `isEigenvalue_pos_and_K_q_W_pos` | Bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < p, q < \infty$ | Every eigenvalue $\lambda$ satisfies $\lambda > 0$ and every corresponding eigenfunction $u_\lambda$ satisfies $K_q(u_\lambda) > 0$ | `IsEigenvalue`, `K_q_W`, `eigen_rhs_self_eq_K_q_W` | Universal over every eigenfunction $u_\lambda \ne 0$ | `FAITHFUL` |
| Lemma 9 (i)–(ii) (444–448) | `lambda_q_le_Lambda_q`, `lambda_q_constr_le_Lambda_q_constr`, `tildeLambda_q_eq_Lambda_q`, `tildeLambda_q_constr_eq_Lambda_q_constr` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < p, q < \infty$ | $0 < \lambda_q \le \Lambda_q$ and $\tilde{\Lambda}_q = \Lambda_q$ (for both unconstrained and constrained infima) | `lambda_q`, `Lambda_q`, `tildeLambda_q`, `lambda_q_constr`, `Lambda_q_constr`, `tildeLambda_q_constr` | Scaling limit $t \to 0, \infty$ proved without $p=q$ restriction | `FAITHFUL` |
| Lemma 9 (iii) (449, 467–481) | `not_isEigenvalue_of_le_Lambda_q`, `neumann_isEigenvalue_at_Lambda_q_constr_unitBallR2` | Bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < p, q < \infty$, $\lambda \le \Lambda_q$ | No eigenvalue in $(-\infty, \Lambda_q]$ over unconstrained $\Lambda_q$; constrained-$\mathcal{C}$ statement refuted on `unitBallR2` | `Lambda_q`, `Lambda_q_constr`, `IsEigenvalue` | Repaired over unconstrained $\Lambda_q$ with counterexample in `ErrataCounterexamples.lean` | `REPAIRED` (with counterexample in `## Formalization Notes`) |
| Lemma 10 (499–502) | `isNormCoercive_rayleighFunctional_of_lt` | Bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < q < p < \infty$, $\lambda > 0$ | Norm coercivity of `rayleighFunctional` on $W$ | `rayleighFunctional`, `IsNormCoercive` | Exact exponent comparison $q < p$ via `w1pToW1pOfLe` | `FAITHFUL` |
| Lemma 11 (523–525) | `tendsto_K_q_W_of_tendsto_toWeakSpace`, `isWeakSeqLowerSemicontinuous_rayleighFunctional`, `isEigenvalue_of_lt_of_gt_Lambda_q` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < q < p < \infty$, $\lambda > \Lambda_q$ | Weak sequential l.s.c. and direct-method minimizer giving an eigenvalue for $\lambda > \Lambda_q$ | `rayleighFunctional`, `IsWeakSeqLowerSemicontinuous`, `IsEigenvalue`, `Lambda_q` | Stated over unconstrained $\Lambda_q$ where $\lambda > \Lambda_q \implies \inf J_\lambda < 0$ holds | `FAITHFUL` |
| Lemma 12 (586–600) | `nehariSet_nonempty_of_gt_Lambda_q`, `bddAbove_norm_of_minimizingSeq_nehariSet`, `nehariInf_pos`, `exists_isMinOn_nehariSet` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < p < q < \infty$, $\lambda > \Lambda_q$ | Nonemptiness of $\mathcal{N}_\lambda$, norm boundedness of minimizing sequences, $m_\lambda > 0$, and attainment on $\mathcal{N}_\lambda$ | `NehariSet`, `nehariConstraint`, `nehariInf`, `rayleighFunctional` | Exact Nehari-manifold rescaling and weak/strong compactness proof | `FAITHFUL` |
| Lemma 13 (720–722) | `isEigenvalue_of_gt_of_gt_Lambda_q` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < p < q < \infty$, $\lambda > \Lambda_q$ | Lagrange multiplier $\mu = 0$ via $\langle g'_\lambda(u_*), u_* \rangle < 0$, yielding an eigenfunction | `NehariSet`, `nehariConstraintFDeriv`, `IsEigenvalue` | Uses Mathlib `IsLocalExtrOn.exists_multipliers_of_hasStrictFDerivAt_1d` | `FAITHFUL` |
| Theorem 1 (183–185) | `isEigenvalue_iff_gt_Lambda_q`, `neumann_isEigenvalue_at_Lambda_q_constr_unitBallR2` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`, `(C2)`, $1 < p, q < \infty$, $p \ne q$ | Spectrum equals $(\Lambda_q, \infty)$ over unconstrained $\Lambda_q$; constrained-$\mathcal{C}$ statement refuted on `unitBallR2` | `IsEigenvalue`, `Lambda_q`, `Lambda_q_constr` | Combines Lemma 9 (iii), Lemma 11, and Lemma 13 | `REPAIRED` (with counterexample in `## Formalization Notes`) |
| Corollary 1 (187–193) | `isEigenvalue_steklov_iff_gt_Gamma_q`, `isEigenvalue_neumann_iff_gt_Pi_q`, `steklov_exists_isEigenvalue_at_Lambda_q_constr_unitBallR2`, `neumann_isEigenvalue_at_Lambda_q_constr_unitBallR2` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`, $1 < p, q < \infty$, $p \ne q$ | Steklov ($m \equiv 0, \rho \equiv 1$) and Neumann ($m \equiv 1, \rho \equiv 0$) spectra equal $(\Gamma_q, \infty)$ and $(\Pi_q, \infty)$ over unconstrained $\Lambda_q$; constrained-$\mathcal{C}$ versions refuted | `Lambda_q`, `Lambda_q_constr`, `IsEigenvalue` | Both (i) and (ii) proved unconstrained and refuted constrained on `unitBallR2` | `REPAIRED` (with counterexample in `## Formalization Notes`) |
| Proposition 14 (782–784) | `exists_subseq_tendsto_of_bddAbove_of_fderiv_tendsto` | $N \ge 2$, bounded Lipschitz domain $\Omega$, `(C1)`, `(C3)`–`(C5)`, $1 < p, q < \infty$, $(u_n)$ bounded in $W$ with $J'(u_n) \to 0$ | Strong convergent subsequence in $W$ | `nonlinearFunctional`, `TauCeti.PDE.tendsto_gradient_of_pLaplacePairing_sub_tendsto` | Full $(S_+)$-type $(p,q)$-Laplacian proof via compact subcritical traces | `FAITHFUL` |
| Theorem 2 (200–208) | `exists_weakSolution_of_lt_Lambda_q`, `exists_nonresonance_weak_solution_witness_unitBallR2`, `not_exists_weakSolution_below_Lambda_q_constr_unitBallR2` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`–`(C5)`, $1 < p, q < \infty$, uniform asymptotic bounds with $\max\{\lambda,\mu\} < \Lambda_q$ | Existence of a weak solution in $W$; non-vacuity witness on `unitBallR2`; constrained-$\mathcal{C}$ version refuted on `unitBallR2` | `UniformAsymptoticRpowBound`, `nonlinearFunctional`, `IsWeakSolution`, `Lambda_q` | Repaired over unconstrained $\Lambda_q$; Ekeland + Proposition 14 minimization | `REPAIRED` (with counterexample in `## Formalization Notes`) |
| Theorem 3 & Figure 1 (212–249) | `exists_weakSolution_of_below_steklov_neumann_line`, `exists_nonresonance_weak_solution_witness_unitBallR2`, `not_exists_weakSolution_below_constr_line_unitBallR2` | $N \ge 2$, bounded preconnected Lipschitz domain $\Omega$, `(C1)`–`(C5)`, $1 < p, q < \infty$, uniform asymptotic bounds in shaded region $R$ ($\lambda < \Pi_q$, $\mu < \Gamma_q$, $\Pi_q\mu + \Gamma_q\lambda < \Pi_q\Gamma_q$) | Existence of a weak solution in $W$; constrained-$\mathcal{C}$ version refuted on `unitBallR2` | `UniformAsymptoticRpowBound`, `nonlinearFunctional`, `IsWeakSolution`, `Lambda_q` | Repaired over unconstrained $\Pi_q, \Gamma_q$; Figure 1 region $R$ including negative quadrant verified | `REPAIRED` (with counterexample in `## Formalization Notes`) |
