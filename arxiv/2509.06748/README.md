# Differential Geometry on Pointwise Affine Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Dan Jonsson, *Differential Geometry on Pointwise Affine
Spaces* (`arXiv:2509.06748`, version `v1`, submitted `2025-09-08`, source
`PointwiseAffine_25Arxiv3.tex`).

## Formalization Notes

All section, definition, lemma, proposition, corollary, and equation numbers below refer to the
compiled text of Dan Jonsson, *Differential Geometry on Pointwise Affine Spaces*
(`arXiv:2509.06748v1`, submitted `2025-09-08`). All mathematical discrepancies
listed in Section 1 are accompanied by compiling Lean 4 counterexamples on genuine carriers
satisfying every standing assumption of the paper in
[`Papers/arxiv_2509_06748/Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) (inside namespace
`Papers.arxiv_2509_06748.Affine.Pointwise`) and sharp amended theorems in
[`Curvature.lean`](Papers/arxiv_2509_06748/Curvature.lean), [`FieldDerivatives.lean`](Papers/arxiv_2509_06748/FieldDerivatives.lean),
[`ProductRules.lean`](Papers/arxiv_2509_06748/ProductRules.lean), and [`Applications.lean`](Papers/arxiv_2509_06748/Applications.lean).

### 1. Statement Discrepancies Verified with Lean Counterexamples

#### 1.1 Cumulative second-order skew-curvature at `w = 0` (`Section 5.3`, remarks following Proposition 5.10)
- **Source claim (`arXiv:2509.06748v1`, Section 5.3, following Proposition 5.10)**:
  "It follows from $\mathrm{D}_0 u(p) = \mathrm{D}_u 0(p) = 0$ that
  $\mathrm{C}_{0vw}(p) = \mathrm{C}_{u0w}(p) = \mathrm{C}_{uv0}(p) = 0$ for all $u,v,w \in V$
  and $p \in \mathcal{A}$, and similarly for $\vec{\mathrm{C}}$."
- **Note**: By Definition 5.9,
  $\mathrm{C}_{uvw}(p) = \mathrm{T}_{uv}(p) + \mathrm{R}_{uvw}(p)$. While $\mathrm{R}_{uv0}(p) = 0$,
  the torsion term $\mathrm{T}_{uv}(p)$ is independent of $w$, so
  $\mathrm{C}_{uv0}(p) = \mathrm{T}_{uv}(p)$ and $\vec{\mathrm{C}}_{uv0}(p) = \vec{\mathrm{T}}_{uv}(p)$,
  which vanish if and only if $\mathrm{T}_{uv}(p) = 0$.
- **Lean counterexample**:
  `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_discreteCumulativeCurvature_zero_right_ne_zero`
  in [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) proves on the smooth non-flat 2D pointwise affine space
  `curvedTwoSpace` that `discreteCumulativeCurvature ![1, 0] ![0, 1] 0 0 ≠ 0` and
  `transDiscreteCumulativeCurvature ![1, 0] ![0, 1] 0 0 ≠ 0`.
- **Amended theorems**: `PointwiseAffineSpace.discreteCumulativeCurvature_zero_right` and
  `PointwiseAffineSpace.discreteCumulativeCurvature_zero_right_eq_zero_iff` in
  [`Curvature.lean`](Papers/arxiv_2509_06748/Curvature.lean).

#### 1.2 Linearity of infinitesimal cumulative curvature in `w` (`Section 5.3`, Definition 5.11)
- **Source claim (`arXiv:2509.06748v1`, Section 5.3, Definition 5.11)**:
  "$C_{uvw}(p)$ inherits anti-symmetry with respect to $u,v$ from $\mathrm{C}_{uvw}(p)$ and is
  clearly linear in $u,v,w$, and hence a $(3,1)$-tensor."
- **Note**: Since $C_{uvw}(p) = T_{uv}(p) + R_{uvw}(p)$ and $R_{uvw}(p)$ is linear in $w$,
  $C_{uv0}(p) = T_{uv}(p)$ (`infinitesimalCumulativeCurvature_zero_right`). Thus
  $w \mapsto C_{uvw}(p)$ is additive (or linear) in $w$ if and only if $T_{uv}(p) = 0$.
- **Lean counterexample**:
  `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_infinitesimalCumulativeCurvature_not_additive_right`
  in [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) shows on `curvedTwoSpace` that
  `C_{e₀, e₁, 0+0}(0) ≠ C_{e₀, e₁, 0}(0) + C_{e₀, e₁, 0}(0)`.
- **Formalized statement**: `PointwiseAffineSpace.infinitesimalCumulativeCurvature_add_right_iff_torsion_eq_zero`
  in [`Curvature.lean`](Papers/arxiv_2509_06748/Curvature.lean).

#### 1.3 Linearity in `v` of complete vector-field derivatives (`Sections 7.2 & 7.5`, remarks following Definition 7.2 and in Section 7.5)
- **Source claim (`arXiv:2509.06748v1`, Section 7.2 following Definition 7.2, and Section 7.5)**:
  "It is clear from these definitions that $\overline{\nabla}_u \boldsymbol{v}$ and
  $\nabla_u \boldsymbol{v}$ are linear in $\boldsymbol{v}$ as well as $u$" (and likewise in
  Section 7.5).
- **Note**: In Equation (7.6) (Definition 7.2),
  $\overline{\mathsf{D}}_{\tau u} \boldsymbol{v}(p) = \boldsymbol{\mathfrak{b}}(\boldsymbol{v}(p))^{-1} \circ \boldsymbol{\mathfrak{b}}(\boldsymbol{v}(p + \overline{\tau u}))(\boldsymbol{v}(p + \overline{\tau u})) - \boldsymbol{v}(p)$
  evaluates $\boldsymbol{\mathfrak{b}}$ at the field values $\boldsymbol{v}(p)$ and
  $\boldsymbol{v}(p + \overline{\tau u})$. Whenever the target system $\mathscr{B}$ is not
  affine flat, $\overline{\nabla}_u \boldsymbol{v}(p)$ (and similarly $\overline{\triangledown}_u
  \boldsymbol{v}(x)$) need not be additive or $K$-homogeneous in $\boldsymbol{v}$.
- **Lean counterexamples**:
  `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_completeVecDeriv_not_additive` and
  `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_completeVecDeriv_not_smul` in
  [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) exhibit smooth vector fields on `ℝ` into the curved
  differentiable target `expOneSpace` violating both additivity and scalar homogeneity of
  `completeVecDeriv`.
- **Amended theorems**: `hasCompleteVecDerivAt_iff_hasPlainDerivAt_of_isAffineFlat`,
  `completeVecDeriv_add_of_isAffineFlat`, `completeVecDeriv_eq_plainDeriv_of_isAffineFlat`, and
  `plainDeriv_linear_right` in [`FieldDerivatives.lean`](Papers/arxiv_2509_06748/FieldDerivatives.lean) establish linearity
  under `SB.IsAffineFlat` (and for $\nabla_u \boldsymbol{v}$, $\delta_u \boldsymbol{v}$,
  $\triangledown_u \boldsymbol{v}$, $\partial_u \boldsymbol{v}$ unconditionally).

#### 1.4 Continuity under parallel transport (`Section 8.2`, Lemma 8.2)
- **Source claim (`arXiv:2509.06748v1`, Section 8.2, Lemma 8.2)**:
  "If the pointwise affine space considered is differentiable then
  $\lim_{\tau \to 0} p^{-1} \circ (p + \overline{\tau u})(\boldsymbol{v}(p + \overline{\tau u})) = \boldsymbol{v}(p)$."
- **Note**: Two issues affect the literal statement and proof:
  1. No continuity or directional continuity assumption is placed on $\boldsymbol{v}$ along
     $\tau \mapsto p + \overline{\tau u}$; even in the flat canonical space $\mathbb{R}$, a
     discontinuous vector field fails the conclusion.
  2. The proof treats $\tau \mapsto p^{-1} \circ (p + \overline{\tau u})(\boldsymbol{v}(p + \overline{\tau u})) - \boldsymbol{v}(p + \overline{\tau u})$
     as tending to $0$ using only pointwise convergence (Equation (4.4)) for fixed vectors $v$; in
     infinite dimensions this requires uniform operator-norm boundedness near $\tau = 0$ (which
     follows via the Banach–Steinhaus theorem when $U$ is Banach and the frames are continuous
     linear isomorphisms).
- **Lean counterexample**: `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_lem29_counterexample`
  in [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) provides a counterexample to the literal statement on the flat differentiable
  space `PointwiseAffineSpace.canonical ℝ ℝ` using `vField x = if x = 0 then 0 else 1`.
- **Amended theorems**: `NormedPointwiseAffineSpace.eventually_norm_ctransition_step_le`,
  `NormedPointwiseAffineSpace.tendsto_transition_eval_of_tendsto`,
  `NormedPointwiseAffineSpace.IsDifferentiable.tendsto_transition_eval_of_tendsto`, and
  `PointwiseAffineSpace.tendsto_transition_eval_of_tendsto` in
  [`ProductRules.lean`](Papers/arxiv_2509_06748/ProductRules.lean) establish the sharp result via the Banach–Steinhaus
  theorem under directional continuity of $\boldsymbol{v}$.

#### 1.5 Covector-pairing product rules (`Section 8.3`, Corollaries 8.6 and 8.8; `Section 9.4`, Proposition 9.6)
- **Source claim (`arXiv:2509.06748v1`, Section 8.3, Corollaries 8.6 & 8.8; Section 9.4, Proposition 9.6)**:
  Corollary 8.6 states
  $\delta_u(\varphi(\boldsymbol{v}))(p) = \varphi(\nabla_u\boldsymbol{v})(p) + (\delta_u\varphi)(\boldsymbol{v})(p)$,
  claiming that the mixed derivative $\nabla\delta_u(\varphi(\boldsymbol{v}))$ "reduces to
  $\delta_u(\varphi(\boldsymbol{v}))$, a plain derivative to $K$" (and similarly Corollary
  8.8 writes $\partial_u(\varphi(\boldsymbol{v}))(p) = \varphi(\triangledown_u\boldsymbol{v})(p) + (\partial_u\varphi)(\boldsymbol{v})(p)$).
  Section 9.4 rewrites the identity of Corollary 8.6 and specializes to constant
  $\boldsymbol{v}(x) = v$ to conclude Proposition 9.6, $(\delta_u\varphi)(\boldsymbol{v})(p) = \delta_u(\varphi(\boldsymbol{v}))(p) - \varphi(\Delta_u\boldsymbol{v})(p)$.
- **Note**: In Proposition 8.5, the mixed derivative
  $\nabla\delta_u\langle\!\langle \varphi, \boldsymbol{v}\rangle\!\rangle(p)$ transports the second
  argument by $P_\tau = p^{-1} \circ (p + \overline{\tau u})$, so for the evaluation pairing
  it differentiates $\tau \mapsto \varphi(p + \overline{\tau u})(P_\tau(\boldsymbol{v}(p + \overline{\tau u})))$,
  NOT $\tau \mapsto \varphi(p + \overline{\tau u})(\boldsymbol{v}(p + \overline{\tau u}))$.
  Since $P_\tau(\boldsymbol{v}(p + \overline{\tau u})) \neq \boldsymbol{v}(p + \overline{\tau u})$
  on curved spaces, $\nabla\delta_u(\varphi(\boldsymbol{v}))(p)$ differs from
  $\delta_u(\varphi(\boldsymbol{v}))(p)$ by $\varphi(p)(\Delta_u\boldsymbol{v}(p))$ whenever
  $\Delta_u\boldsymbol{v}(p) \neq 0$ (and likewise $\delta_u(\varphi(\boldsymbol{v}))(p)$ uses
  $\delta_u\boldsymbol{v}$ rather than $\nabla_u\boldsymbol{v}$). Note that Corollary
  9.7 (Section 9.4) in the canonical flat space $\boldsymbol{\mathfrak{ci}}_U$ *is*
  true as written because $\Delta_u v(x) = 0$ on flat spaces.
- **Lean counterexamples**:
  `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_cor40_counterexample`,
  `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_cor40_1_counterexample`, and
  `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_prop94_counterexample`
  in [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) evaluate `φ _ = ContinuousLinearMap.id ℝ ℝ` and
  `vField _ = 1` on `expOneSpace` at `p = 0`, where the left-hand side vanishes while the stated
  right-hand sides evaluate to `1` and `-1`, respectively.
- **Amended theorems**: `mixedReducedPlainDeriv_eval`, `plainDeriv_eval_bilin`,
  `mixedReducedPlainOnVecDeriv_eval`, and `plainOnVecDeriv_eval_bilin` in
  [`ProductRules.lean`](Papers/arxiv_2509_06748/ProductRules.lean), and `plainDeriv_eval_of_const` and
  `plainDeriv_eval_of_const_eq_mixed_sub_pseudoDeriv` in [`Applications.lean`](Papers/arxiv_2509_06748/Applications.lean).

#### 1.6 Existence of the gradient (`Section 9.1`, Proposition 9.1)
- **Source claim (`arXiv:2509.06748v1`, Section 9.1, Proposition 9.1)**:
  For an arbitrary vector space $V$ with a nondegenerate bilinear form and an arbitrary scalar
  function $\phi : V \to K$, asserts existence of a unique $\nabla\phi(x) \in V$ such that
  $\langle \nabla\phi(x), u\rangle = \partial_u\phi(x)$ for all $u,x \in V$.
- **Note**: The existence proof constructs a *different* vector
  $v_u = \frac{\partial_u\phi(x)}{\langle v, u\rangle} v$ for each direction $u \neq 0$, which
  depends on $u$ and does not produce a single vector $\nabla\phi(x)$ independent of $u$. Without
  regularity ensuring that $u \mapsto \partial_u\phi(x)$ is linear (and continuous / finite-dimensional
  so the dual pairing is surjective), no gradient need exist.
- **Lean counterexample**: `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_gradient_nonexistence`
  in [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) proves on `EuclideanSpace ℝ (Fin 2)` that
  $\phi(x_0, x_1) = x_0^3 / (x_0^2 + x_1^2)$ (and $0$ at $0$) admits a directional derivative
  $\partial_u\phi(0)$ in every direction $u$, yet no vector $g$ satisfies
  $\langle g, u\rangle = \partial_u\phi(0)$ for all $u$ because $u \mapsto \partial_u\phi(0)$ is
  nonlinear.
- **Amended theorems**: `gradient_unique_of_nondegenerate`,
  `existsUnique_gradient_of_finiteDimensional` (assuming additivity of $u \mapsto \partial_u\phi(x)$),
  and `existsUnique_gradient_of_hilbert` (for Fréchet-differentiable $\phi$ on any Hilbert space) in
  [`Applications.lean`](Papers/arxiv_2509_06748/Applications.lean).

#### 1.7 Uniqueness of Koszul connections (`Section 9.6`)
- **Source claim (`arXiv:2509.06748v1`, Section 9.6)**:
  "Conversely, it has been shown that there is only one function $\nabla : (\boldsymbol{u}, \boldsymbol{v}) \mapsto \nabla_{\boldsymbol{u}}\boldsymbol{v}$ satisfying these conditions [Koszul axioms (1)–(3)]."
- **Note**: Koszul's axioms (1)–(3) define an affine space of affine connections (differing
  by arbitrary $(2,1)$-tensor fields); uniqueness fails without further conditions such as
  torsion-freeness and metric compatibility (the Fundamental Theorem of Riemannian Geometry /
  Levi-Civita theorem).
- **Lean counterexample**: `Papers.arxiv_2509_06748.Affine.Pointwise.erratum_koszul_nonunique` in
  [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) exhibits two distinct operators `conn₁ u v x = ∂_u v(x)` and
  `conn₂ u v x = ∂_u v(x) + u(x) v(x)` on `ℝ` both satisfying `IsKoszulConnection`.

### 2. Minor Typographical Notes (Formalized in Intended Meaning)

For transparency, the following purely typographical slips in `arXiv:2509.06748v1` were read in
their clear intended mathematical meaning:
- **Section 4.1, Equation (4.1)**: writes $\left(p + u\right)$ in place of $\left(p + \overline{u}\right)$ in the second
  line of Equation (4.1).
- **Section 5.2, Definition 5.8**: displays $\Delta_u(\Delta_u w)(p) - \Delta_u(\Delta_u w)(p)$ in place of
  $\Delta_u(\Delta_v w)(p) - \Delta_v(\Delta_u w)(p)$ for $R_{uvw}(p)$.
- **Section 5.3 (immediately following Definition 5.9)**: writes $\vec{\mathrm{T}}_{uu}(p)$ in place of $\vec{\mathrm{T}}_{uv}(p)$ in the
  formula for $\vec{\mathrm{C}}_{uvw}(p)$.
- **Section 7.4 (plain covector-field derivative on vector spaces)**: writes $\phi(x)$ in place of $\varphi(x)$ in the numerator
  (and $p$ as subscript in the on-vector plain derivative displays of Section 7.4).
- **Section 8.2 (applications of Proposition 8.4)**: writes unmatched $\langle (\delta_u\boldsymbol{v}) \otimes \boldsymbol{w}\rangle(p)$
  etc. for the second summands.
- **Section 8.3 (Propositions 8.5 and 8.7)**: Proposition 8.5 writes $\nabla\partial_u$ for
  $\nabla\delta_u$, and its on-vector counterpart (Proposition 8.7) swaps $(\partial_u\varphi, \triangledown_u\boldsymbol{v})$
  with $(\delta_u\varphi, \nabla_u\boldsymbol{v})$ in the hypotheses.
- **Section 9.3, Lemma 9.3**: omits the implicit $\boldsymbol{v}$ continuity / operator-norm
  boundedness hypotheses inherited from Lemma 8.2 (formalized sharply in Banach
  spaces via Banach–Steinhaus in `NormedPointwiseAffineSpace.tendsto_transition_plainDiff_quot`).
- **Section 9.3, Proposition 9.4 and Corollary 9.5**: write $U \subseteq V$ as a reversal of
  $V \leq U$ (compare Section 7.2); in our formalization the ambient space for $\boldsymbol{v}$ is
  the ground vector space $U$ matching Proposition 9.4's $P_\tau(\boldsymbol{v}(\dots))$.

## Source & Attribution

- **Title**: Differential Geometry on Pointwise Affine Spaces
- **Author**: Dan Jonsson
- **Copyright**: Copyright © 2025 Dan Jonsson (retained by the author under the CC BY 4.0 license)
- **Source**: [arXiv:2509.06748](https://arxiv.org/abs/2509.06748) (`arXiv:2509.06748v1`, submitted
  2025-09-08; arXiv math.DG (2025))
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this formalization are provided as-is and
  without warranties of any kind (see Section 5 of CC BY 4.0 at
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2509_06748.lean`,
  the modules under `Papers/arxiv_2509_06748/`, this `README.md`) is an
  AI-generated formalization adapted from the source preprint `arXiv:2509.06748v1`, translating its
  definitions, statements, and proofs into Lean 4 (with explicit regularity/flatness refinements
  documented in `## Formalization Notes`). No endorsement by or affiliation with Dan Jonsson or the
  copyright holder is implied.

## Scope

All mathematical definitions, propositions, lemmas, and corollaries in Sections 2–9 of
`arXiv:2509.06748v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) under namespace `Papers.arxiv_2509_06748.Affine.Pointwise` — zero `sorry`, zero
custom axioms, and zero external theorem pillars. Section 1 (informal motivation) and Section 10
(informal concluding remarks) contain no formal results.

Where statements in `arXiv:2509.06748v1` omit hypotheses needed for general validity (such as
directional continuity and Banach completeness in Lemma 8.2 and Lemma 9.3,
affine flatness in completeness linearity, finite dimensionality/Fréchet regularity for gradients,
or mixed-derivative vs. plain-derivative distinctions for covector pairings), the formalization proves
the sharp amended statements alongside compiling counterexamples on genuine non-flat models in
[`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean); see `## Formalization Notes` for details.

## Module Structure

| Paper Section | Topic | Lean Module |
|:--- |:--- |:--- |
| Sections 2, 3, Lemma 5.6 | Affine actions, translation spaces, Weyl's axioms, pointwise affine spaces, affine flatness, normed frames, four-point torsor identity | [`AffineAction.lean`](Papers/arxiv_2509_06748/AffineAction.lean) |
| Sections 4, 5, Section 6 | Deviation, dissociation, discrete/infinitesimal connections, displacement, parallel transport, pseudo-derivatives, differentiability, discrete/infinitesimal torsion, affine Riemann curvature, cumulative skew-curvature, field substitutions | [`Curvature.lean`](Papers/arxiv_2509_06748/Curvature.lean) |
| Sections 6, 7 | $S$-fields, complete/reduced/plain derivatives of point, vector, scalar, and covector fields, derivatives on vector spaces, linearity properties | [`FieldDerivatives.lean`](Papers/arxiv_2509_06748/FieldDerivatives.lean) |
| Section 8 (excl. Clifford) | Limit-composition compatibility, pseudo-derivative product rules, Banach–Steinhaus repair of parallel-transport continuity, coherent reduced product rule, plain product rules (scalar, bilinear, cross, projective-tensor, exterior), mixed-derivative product rules | [`ProductRules.lean`](Papers/arxiv_2509_06748/ProductRules.lean) |
| Section 8.2 (Clifford) | Plain derivative product rule for multiplication in `CliffordAlgebra (TauCeti.realCliffordForm r s)` | [`CliffordProduct.lean`](Papers/arxiv_2509_06748/CliffordProduct.lean) |
| Section 9 | Gradients (uniqueness and sharp finite-dimensional / Hilbert existence), affine geodesics (Section 9.2, vanishing-derivative characterization forward and converse), decompositions of $\nabla_u \boldsymbol{v}$ and $\triangledown_u \boldsymbol{v}$, covector decompositions, Lie derivative and torsion identity, Koszul connection axioms (1)–(3) | [`Applications.lean`](Papers/arxiv_2509_06748/Applications.lean) |
| Section 2 ($\vec{A}$), Validation | Transported vector space `PointVectorSpace`, smooth curved models `expOneSpace` and `curvedTwoSpace` (non-flat, nonzero torsion and Riemann curvature, curved affine geodesic, curved Koszul connection), and compiling `## Formalization Notes` counterexamples | [`Witnesses.lean`](Papers/arxiv_2509_06748/Witnesses.lean) |
| Umbrella export | Re-exports all seven modules | [`../arxiv_2509_06748.lean`](Papers/arxiv_2509_06748/) |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2509_06748
```
