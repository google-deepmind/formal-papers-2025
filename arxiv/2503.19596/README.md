# Classification of Gradient Einstein-Type Kähler Manifolds with $\alpha = 0$ (`arXiv:2503.19596v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shun Maeta's preprint *"Classification of gradient Einstein-type Kähler
manifolds with $\alpha=0$"* (`arXiv:2503.19596v1`), proved completely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

Source: Shun Maeta, *"Classification of gradient Einstein-type Kähler manifolds with $\alpha=0$"*,
`arXiv:2503.19596v1` (`main.tex`).

All three discrepancies below are local and repairable: each literal discrepancy is
established by an explicit counterexample on flat Kähler $\mathbb{R}^4 \cong \mathbb{C}^2$
($m = 2 > 1$) under standard Lean axioms, and the sharp repaired classification together with
all downstream results (including Corollary 1.3 and all five parts of Corollary 1.4) is proved
in full in `Papers/arxiv_2503_19596/MainTheorem.lean`.

---

### 1. Theorem 1.1(III) (`main.tex:177`, `arXiv:2503.19596v1`) — Opposite-Sign Non-Existence Claim

- **Compiled claim (`main.tex:177`)**: *"When $\beta$ and $\mu$ have opposite signs, there exists
  no non-trivial Einstein-type Kähler manifold."*
- **Why the literal claim fails**: In the proof (`main.tex:350-354`, `main.tex:470-494`), the
  warping function is written as $\psi(r) = F'(r) e^{-c F(r)}$ with the claim that $F' > 0$.
  In fact, the radial warping factor satisfies $\psi(r) \propto |F'(r)| e^{-c F(r)}$, allowing
  $F'(r) < 0$ when $c = -\mu / \beta > 0$ ($\beta \mu < 0$).
- **Counterexample (`Papers.arxiv_2503_19596.counterexample_theorem_main_part_III`,
  `Papers.arxiv_2503_19596.not_theorem_main_part_III_literal`)**:
  On complete, connected, boundaryless flat Kähler $\mathbb{R}^4 \cong \mathbb{C}^2$ ($m = 2 > 1$)
  with $(\alpha, \beta, \mu, \rho) = (0, 1, -1, 0)$ (so $\beta \mu = -1 < 0$ and $c = 1$), the
  smooth non-constant potential
  $$F(x) = -\log\Bigl(1 + \frac{1}{2}\|x\|^2\Bigr), \qquad \lambda(x) = -\frac{1}{1 + \frac{1}{2}\|x\|^2}$$
  satisfies $\nabla\nabla F - \nabla F \otimes \nabla F = \lambda g = (\rho R + \lambda) g$.
- **Adjusted formulation (`Papers.arxiv_2503_19596.classification_beta_mu_ne_zero`,
  `Papers.arxiv_2503_19596.classification_opposite_sign_form`,
  `Papers.arxiv_2503_19596.theorem_main`)**:
  For any nonzero $\beta$ and $\mu$ (whether $\beta \mu > 0$ or $\beta \mu < 0$), with
  $c = -\mu / \beta \neq 0$, the manifold is globally Kähler-isometric to complex Euclidean space
  $(\mathbb{R}^{2m}, J_{\mathrm{std}}) \cong \mathbb{C}^m$ via a smooth Riemannian isometry
  $\Phi$ whose differential $d\Phi$ intertwines `stdKahlerJ m` with $J$, and
  $$F(\Phi(x)) = -\frac{1}{c}\log\Bigl(u_0 + \frac{k}{2}\|x\|^2\Bigr)$$
  for some constants $u_0 > 0$ and $k > 0$. When $\beta \mu < 0$ ($c > 0$), this writes
  equivalently as $F(\Phi(x)) = -\frac{1}{c}\log\bigl(c(\frac{a}{2}\|x\|^2 + c_1)\bigr)$ with
  $a > 0, c_1 > 0$. Rotational symmetry in Corollary 1.4(5) continues to hold without change
  (indeed, for a gradient quasi-Yamabe soliton with constant $\lambda$, flatness forces $R \equiv 0$
  and hence triviality; see
  `Papers.arxiv_2503_19596.not_isNontrivialPotential_of_gradientQuasiYamabeSoliton`).

---

### 2. Theorem 1.1(II)(B) (`main.tex:173-174`, `arXiv:2503.19596v1`) — Sign Restriction `a > 0`

- **Compiled claim (`main.tex:173-174`)**: When $\mu = 0$, the non-product case is *"the complex
  Euclidean space and the potential function $F$ is $F(r) = a r^2 + b$ for some constants $a > 0$
  and $b$."*
- **Why the literal claim fails**: As in Note 1, assuming $F' > 0$ excludes decreasing radial
  quadratic potentials ($a < 0$). Replacing $F$ by $-F$ changes the potential itself (a function
  bounded above and unbounded below cannot equal $a\|x\|^2 + b$ with $a > 0$ after any isometry).
- **Counterexample (`Papers.arxiv_2503_19596.counterexample_theorem_main_part_II_B_pos`)**:
  On flat Kähler $\mathbb{R}^4 \cong \mathbb{C}^2$ ($m = 2 > 1$) with $(\alpha, \beta, \mu, \rho)
  = (0, 1, 0, 1)$, the smooth non-constant potential $F(x) = -\|x\|^2$ with constant $\lambda = -2$
  is a complete non-trivial gradient Yamabe soliton ($\nabla\nabla F = -2 g$). It admits neither
  a direct-product affine representation (since $\mathrm{Hess}\,F \neq 0$) nor a Euclidean
  representation $F(\Phi(x)) = a\|x\|^2 + b$ with $a > 0$ (since $F$ is unbounded below).
- **Adjusted formulation (`Papers.arxiv_2503_19596.classification_mu_eq_zero`,
  `Papers.arxiv_2503_19596.theorem_main`)**:
  In Part (II)(B), $\Phi$ is a Kähler isometry from $(\mathbb{R}^{2m}, \mathrm{stdKahlerJ}\,m) \cong \mathbb{C}^m$
  onto $(M, g, J)$ and the quadratic coefficient satisfies $a \neq 0$ (with $a > 0$ iff
  $(\rho R + \lambda) / \beta > 0$). (In Part (II)(A), rescaling $g_N$ by $a^2 > 0$ yields the
  isometric Riemannian product $\mathbb{R} \times N^{2m-1}$.)

---

### 3. Theorem 1.1(IV) (`main.tex:181-182`, `arXiv:2503.19596v1`) — Normalization of the Warping Function $\psi(r)$

- **Compiled claim (`main.tex:181-182`)**: When $\beta$ and $\mu$ have the same sign,
  *$g = dr^2 + \psi^2(r) g_S$ where $\psi(r) = F'(r) e^{-c F(r)}$* and
  $F(r) = -\frac{1}{c}\log\bigl(c(-\frac{a}{2} r^2 - c_1)\bigr)$ for some $a > 0, c_1 > 0$.
- **Why the literal equality $\psi(r) = F'(r) e^{-c F(r)}$ fails without scaling**: Direct
  differentiation gives $F'(r) e^{-c F(r)} = a r$. Smoothness of $dr^2 + (a r)^2 g_{\mathbb{S}^{2m-1}}$
  at $r = 0$ requires the warping factor to be $r$ (corresponding to flat Euclidean space
  $\mathbb{R}^{2m}$), whereas $a > 0$ is an arbitrary positive parameter of $F$; whenever
  $a \neq 1$, $F'(r) e^{-c F(r)} = a r \neq r$.
- **Counterexample (`Papers.arxiv_2503_19596.counterexample_theorem_main_part_IV_warping_scale`)**:
  On flat Kähler $\mathbb{R}^4 \cong \mathbb{C}^2$ with $(\alpha, \beta, \mu, \rho) = (0, 1, 1, 0)$
  ($c = -1$), $F(x) = \log(1 + \|x\|^2)$ and $\lambda(x) = 2 / (1 + \|x\|^2)$ give a smooth
  complete gradient Einstein-type Kähler manifold whose radial profile $f(r) = \log(1 + r^2)$
  satisfies $f'(r) e^{-c f(r)} = 2 r$ (hence $2 \neq 1$ at $r = 1$), while the metric is flat
  Euclidean $dr^2 + r^2 g_{\mathbb{S}^3}$.
- **Adjusted formulation (`Papers.arxiv_2503_19596.classification_beta_mu_ne_zero`,
  `Papers.arxiv_2503_19596.classification_same_sign_maeta_form`)**:
  The manifold $(M, g, J)$ is globally Kähler-isometric to flat complex Euclidean space
  $(\mathbb{R}^{2m}, \mathrm{stdKahlerJ}\,m) \cong \mathbb{C}^m$ (i.e., warping function
  $\psi(r) = r = a^{-1} |F'(r)| e^{-c F(r)}$), with
  $F(\Phi(x)) = -\frac{1}{c}\log\bigl(c(-\frac{a}{2}\|x\|^2 - c_1)\bigr)$ for $a > 0, c_1 > 0$.

---

### Minor Typographical Notes (Statements Unaffected)

- In the proof of Lemma 1.2 (`main.tex:277` and `main.tex:287`), intermediate lines omit a `+`
  sign and transpose $\nabla_\ell F \nabla_j F$ with $\nabla_\ell \nabla_j F$; the stated
  identities (1.4), (1.5), and (1.6) (`main.tex:212-233`) are
  completely accurate and proved as stated in `Papers/arxiv_2503_19596/KeyLemma.lean`.
- In Corollary 1.3 (`main.tex:499-501`), the phrase *"non-trivial, complete, gradient
  Einstein-type manifold with $\alpha = \beta = 0$ is trivial"* means that any such complete
  gradient Einstein-type manifold is trivial (no non-trivial one exists).

## Source & Attribution

- **Title**: *Classification of gradient Einstein-type Kähler manifolds with $\alpha=0$*
- **Author(s)**: Shun Maeta
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.19596 (`arXiv:2503.19596v1`); arXiv math.DG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Notes

Every compiled definition, identity, theorem, and corollary of `main.tex`
is formalized on canonical smooth Riemannian and Kähler manifold carriers from `TauCeti` and
`PaperLib`, under standard Lean axioms only.

During formalization, three local, repairable discrepancies were identified in the literal wording
of Theorem 1.1 (see [Formalization Notes](#formalization-notes) for full details and counterexamples on flat Kähler
$\mathbb{R}^4 \cong \mathbb{C}^2$):

1. **Theorem 1.1(III) (`main.tex:177`)**: Non-trivial complete gradient Einstein-type Kähler
   manifolds with $\alpha = 0$ and $\beta \mu < 0$ do exist (e.g., $F(x) = -\log(1 + \frac{1}{2}\|x\|^2)$
   on $\mathbb{R}^4 \cong \mathbb{C}^2$ with $\beta = 1, \mu = -1$). The sharp classification
   unifies $\beta \mu < 0$ and $\beta \mu > 0$: $(M, g, J)$ is globally Kähler-isometric to
   $(\mathbb{R}^{2m}, \mathrm{stdKahlerJ}\,m) \cong \mathbb{C}^m$ with
   $F(\Phi(x)) = -\frac{1}{c}\log(u_0 + \frac{k}{2}\|x\|^2)$ ($u_0 > 0, k > 0$, $c = -\mu/\beta$).
2. **Theorem 1.1(II)(B) (`main.tex:174`)**: The quadratic coefficient in $F(\Phi(x)) = a\|x\|^2 + b$
   satisfies $a \neq 0$ rather than $a > 0$ (witnessed by the shrinking gradient Yamabe soliton
   $F(x) = -\|x\|^2$ on $\mathbb{R}^4 \cong \mathbb{C}^2$).
3. **Theorem 1.1(IV) (`main.tex:181-182`)**: The smooth metric is flat Euclidean
   $\mathbb{R}^{2m}$ (warping factor $\psi(r) = r = a^{-1} |F'(r)| e^{-c F(r)}$), whereas the
   unscaled expression $F'(r) e^{-c F(r)} = a r$ differs from $r$ whenever $a \neq 1$.

All downstream results — including compact triviality, Corollary 1.3, and all five rotational
symmetry results in Corollary 1.4 — hold unconditionally under the sharp classification and are
proved in full.

## Module Structure

### Paper Modules (`Papers/arxiv_2503_19596/`)

- `Papers/arxiv_2503_19596/Defs.lean` — Einstein-type (Eq. (1.1), via canonical
  `TauCeti.Manifold.lieDerivMetric`), gradient Einstein-type (Eq. (1.2)), $\alpha = 0$ and
  normalized reductions (Eqs. (1.3), (1.7)), the five soliton specializations
  (Yamabe, almost Yamabe, $k$-Yamabe, conformal, quasi-Yamabe), the canonical complex Euclidean
  Kähler structure `stdKahlerJ`, and rotational symmetry.
- `Papers/arxiv_2503_19596/KeyLemma.lean` — Lemma 1.2 (Eqs. (1.4), (1.5),
  (1.6)), closed conformal gradient of $\exp(-c F)$, Riemann curvature action on
  $\nabla F$, and the Kähler gradient identity Eq. (1.11) ($\nabla\varphi = c\varphi\nabla F$).
- `Papers/arxiv_2503_19596/MainTheorem.lean` — Theorem 1.1 (Cases (I), sharp (II), unified
  sharp (III)–(IV) with explicit `stdKahlerJ m` intertwining, geodesic and metric completeness
  forms), compact triviality (`main.tex:399`), Corollary 1.3 (`main.tex:499-501`), and
  Corollary 1.4(1)–(5) (`main.tex:506-520`), plus triviality of complete Kähler gradient
  quasi-Yamabe solitons.
- `Papers/arxiv_2503_19596/ErrataWitnesses.lean` — Explicit flat Kähler $\mathbb{R}^4$
  counterexamples for the three literal discrepancies in Theorem 1.1 and non-vacuity witnesses for
  Theorem 1.1(II)(A), (II)(B), (IV) and Corollary 1.4(1)–(4).

### Reusable Library Modules (`PaperLib/`)

- `PaperLib/Geometry/Riemannian/TashiroRigidityExt.lean` — Self-contained proof of Tashiro's
  Euclidean rigidity theorem for $\mathrm{Hess}\,h = g$ and its constant-multiple / positive
  potential corollaries (`exists_riemannianIsometry_euclideanSpace_of_hessian_eq_inner`,
  `exists_riemannianIsometry_of_hessian_eq_smul_inner_of_pos`).
- `PaperLib/Geometry/Riemannian/SchoutenCurvature.lean` — Self-adjoint Schouten endomorphism,
  ordered eigenvalues, and $\sigma_k$-curvature (`kthSchoutenCurvature`) used to define gradient
  $k$-Yamabe solitons.

## Theorem Correspondence

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2503_19596.*`) | Notes |
| --- | --- | --- |
| Eqs. (1.1), (1.2) (L129–139) | `IsEinsteinType`, `IsGradientEinsteinType`, `isEinsteinType_mgradient_iff` | Exact match |
| Eqs. (1.3), (1.7) (L198–241) | `IsGradientEinsteinTypeAlphaZero`, `IsNormalizedGradientEinsteinTypeAlphaZero`, `.toAlphaZero`, `.toNormalized` | Exact match |
| Soliton classes (L143–151) | `IsGradientYamabeSoliton`, `IsGradientAlmostYamabeSoliton`, `IsGradientKYamabeSoliton`, `IsGradientConformalSoliton`, `IsGradientQuasiYamabeSoliton` | Exact match |
| Lemma 1.2, Eqs. (1.4)–(1.6) (L209–234) | `key_eq_one`, `key_eq_two`, `key_eq_three` | Exact match |
| Kähler identity, Eq. (1.11) (L394–396) | `kahler_mgradient_phi_eq` | Exact match |
| Compact triviality (L399) | `isTrivialPotential_of_compactSpace` | Exact match |
| Theorem 1.1(I) (L168) | `theorem_main_part_I` | Exact match |
| Theorem 1.1(II) (L171–175) | `classification_mu_eq_zero`, `classification_mu_eq_zero_of_exists_ne_zero` | Adjusted formulation ($a \neq 0$ and Kähler `stdKahlerJ m` intertwining in (B); see `## Formalization Notes`) |
| Theorem 1.1(III)–(IV) (L177–191) | `classification_beta_mu_ne_zero`, `classification_same_sign_maeta_form`, `classification_opposite_sign_form` | Adjusted formulation unifying $\beta \mu < 0$ and $\beta \mu > 0$ via Kähler isometry to $(\mathbb{R}^{2m}, \mathrm{stdKahlerJ}\,m)$ (see `## Formalization Notes`) |
| Theorem 1.1 (L164–193) | `theorem_main`, `theorem_main_of_completeSpace` | Unified sharp classification |
| Corollary 1.3 (L499–501) | `corollary_alpha_beta_zero` | Exact match (proved for all $n \ge 3$) |
| Corollary 1.4(1)–(5) (L506–520) | `isRotationallySymmetricPotential_of_gradient*Soliton`, `corollary_soliton_rotational_symmetry`, `corollary_soliton_rotational_symmetry_of_completeSpace`, `not_isNontrivialPotential_of_gradientQuasiYamabeSoliton` | All 5 cases proved |
| Formalization notes counterexamples & witnesses | `counterexample_theorem_main_part_III`, `not_theorem_main_part_III_literal`, `counterexample_theorem_main_part_II_B_pos`, `counterexample_theorem_main_part_IV_warping_scale`, `witness_theorem_main_part_II_A`, `witness_solitons_corollary_four` | Standard Lean axioms only |
