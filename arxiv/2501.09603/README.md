# On the Inverse-Closedness of Operator-Valued Matrices with Polynomial Off-Diagonal Decay (`arXiv:2501.09603v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lukas Köhldorfer and Peter Balazs, *On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay*, `arXiv:2501.09603v1` (2025-01-16).

## Formalization Notes

Source: Lukas Köhldorfer and Peter Balazs, *On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay*, `arXiv:2501.09603v1` (`main.tex`).

### 1. Proposition 2.3 (`main.tex:176–178`): Moderate Weight Argument

- **Compiled statement (`main.tex:176–178`)**:
  For $s > d + r$, $r \ge 0$, and $m : \mathbb{R}^d \to [0, \infty)$, Proposition 2.3 prints the weight hypothesis as
  $$m(x + y) \le C \, m(y) \, \nu_r(y) \qquad (\forall x, y \in \mathbb{R}^d)$$
  for some $C > 0$, where $\nu_r(z) = (1 + |z|)^r$, and concludes that every $A \in \mathcal{J}_s$ defines a bounded operator on $\ell^p_m(X; \mathcal{H})$ for every $\frac{d}{s - r} < p \le \infty$.
- **Proof usage (`main.tex:185`)**:
  In the proof of Proposition 2.3 (`main.tex:185`), the authors estimate $m(k)^p \le C^p m(l)^p (1 + |k - l|)^{r p}$, which corresponds to substituting $x = k - l$ and $y = l$ into the standard $\nu_r$-moderate weight inequality
  $$m(x + y) \le C \, m(y) \, \nu_r(x) \qquad (\forall x, y \in \mathbb{R}^d),$$
  with $\nu_r(x)$ rather than $\nu_r(y)$ on the right-hand side. Corollary 2.4 (`main.tex:206–209`) sets $r = 0$ and $m \equiv 1$, where both conditions coincide, so no downstream result in Section 2.1 or Section 2.2 is affected.
- **Counterexample to the printed inequality (`Papers/arxiv_2501_09603/JaffardErrata.lean`)**:
  Under standard Lean axioms on canonical carriers ($d = 1$, $X = \mathbb{Z} \subseteq \mathbb{R}^1$ formalized as `intLattice 1`, $\mathcal{H} = \mathbb{C}$, $r = 3 \ge 0$, and $s = 5 > d + r$), the strictly positive weight
  $$m(x) = \begin{cases} 1 & \text{if } x_0 \in 2\mathbb{Z}, \\ (1 + \|x\|)^{-3} & \text{otherwise} \end{cases}$$
  (`errataOscillatingWeight`) satisfies $m(x + y) \le 1 \cdot m(y) \nu_3(y)$ for all $x, y \in \mathbb{R}^1$ (`errataOscillatingWeight_printed_bound`), because $m(x + y) \le 1 \le m(y) \nu_3(y)$ everywhere. However, the unit-shift matrix $A_{k,l} = \delta_{k, l+1} \mathrm{id}_{\mathbb{C}}$ (`errataShiftJaffard : JaffardSpace (intLattice 1) ℂ 5`) shifts odd lattice points $2n - 1$ (where $m(2n - 1) = (2n)^{-3}$) to even lattice points $2n$ (where $m(2n) = 1$):
  - For every $0 < p \le \infty$, single-coordinate vectors supported at $2n - 1$ have $\ell^p_m$-norm $(2n)^{-3}$ while their images have $\ell^p_m$-norm $1$, ruling out any uniform operator-norm bound (`not_exists_norm_errataShiftJaffard_le`, `not_exists_clm_errataShiftJaffard`).
  - For every $\frac{1}{2} = \frac{d}{s - r} < p \le \infty$, the sequence $g_{2n - 1} = n$ ($n \ge 1$, zero elsewhere; `errataUnboundedSeq`) belongs to $\ell^p_m(\mathbb{Z}; \mathbb{C})$ with unconditionally summable rows under $A$, whereas $(A g)_{2n} = n$ has weighted coordinate $m(2n) |(A g)_{2n}| = n \to \infty$ and therefore does not belong to $\ell^p_m(\mathbb{Z}; \mathbb{C})$ (`not_memℓp_errataShiftJaffard_errataUnboundedSeq`, `not_prop_bounded_on_weightedLp_of_printed_hypothesis`).
- **Amended formalization (`Papers/arxiv_2501_09603/JaffardSpace.lean`)**:
  `IsModerateWeight r m` formalizes the $\nu_r$-moderate condition $\exists C > 0, \forall x, y \in \mathbb{R}^d, m(x + y) \le C \, m(y) \, \nu_r(x)$, and `jaffardWeightedLpLinearMap`, `exists_norm_jaffardWeightedLpLinearMap_le`, and `jaffardToWeightedLpCLM` establish Proposition 2.3 across the full range $\frac{d}{s - r} < p \le \infty$ (via direct subadditivity for $p \le 1$, Schur–Hölder series estimates for $1 < p < \infty$, and weighted supremum bounds for $p = \infty$).

## Source & Attribution

- **Title**: *On the inverse-closedness of operator-valued matrices with polynomial off-diagonal decay*
- **Author(s)**: Lukas Köhldorfer, Peter Balazs
- **Copyright**: Copyright © 2025 Lukas Köhldorfer, Peter Balazs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.09603 (`arXiv:2501.09603v1`, submitted 2025-01-16); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, corollary, and theorem of `main.tex` (`arXiv:2501.09603v1`) is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All declarations reside in `namespace Papers.arxiv_2501_09603` and use shared upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
- Euclidean ambient space `EuclideanSpace ℝ (Fin d)` (`Mathlib.Analysis.InnerProductSpace.PiL2`),
- Bochner sequence spaces `lp (fun _ : X ↦ H) p` (`Mathlib.Analysis.Normed.Lp.lpSpace`, `TauCeti.Analysis.Normed.Lp.Basic`) and weighted sequence spaces `SequenceSpace.WeightedLp` (`PaperLib.Analysis.SequenceSpace.WeightedLp`),
- Bounded linear operators `H →L[ℂ] H` and `lp (fun _ : X ↦ H) p →L[ℂ] lp (fun _ : X ↦ H) p` (`Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap`),
- Symmetric unital `⋆`-algebras `StarAlgebra.IsSymmetricStarAlgebra` (`PaperLib.Analysis.StarAlgebra.SymmetricBanach`).

In Proposition 2.3 (`main.tex:176–178`), the printed weight inequality $m(x + y) \le C m(y) \nu_r(y)$ is a typographical variant of the $\nu_r$-moderate weight condition $m(x + y) \le C m(y) \nu_r(x)$ applied in `main.tex:185`; see `## Formalization Notes` and `Papers/arxiv_2501_09603/JaffardErrata.lean` for details and a counterexample on $\mathbb{Z} \subseteq \mathbb{R}^1$.

## Module Map

| Module | Source Coverage (`main.tex`) | Mathematical Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2501_09603/OperatorMatrix.lean` | §1 Eq. (1.1), §2.2 Lemma 2.10 | Coordinate inclusions `lpSingleCLM`, projections `lpCoordProjCLM`, matrix entries `lpMatrixEntry`, column-vector action, matrix product and Hilbert-adjoint `matrixStar` compatibility, and $\ell^p$ column/entry operator-norm inequalities (`1 ≤ p ≤ ∞`). |
| `Papers/arxiv_2501_09603/Hulanicki.lean` | §2.2 Proposition 2.7, Theorem 2.12 proof | Equivalence of Raikov symmetry `IsSymmetricStarAlgebra` with $\sigma_{\mathcal{B}}(B^* B) \subseteq [0, \infty)$, Hulanicki's Lemma (`hulanicki_tfae`, `subalgebra_hulanicki_tfae`), symmetry permanence, equivalent-norm Gelfand formula, and Brandenburg's square-norm trick. |
| `Papers/arxiv_2501_09603/RelativelySeparated.lean` | §2.1 Eq. (2.1), Lemma 2.1; §2.2 Lemma 2.8 & Eq. (2.5) | Unit cube `unitCube`, relative separation `IsRelativelySeparated`, integer lattice `intLattice`, polynomial weight `polyWeight`, $\ell^\infty$ norm `linfNorm`, uniform decay and convolution bounds, and near/far index-set estimates (`nearIndexSet`, `farIndexSet`). |
| `Papers/arxiv_2501_09603/JaffardSpace.lean` | §1 Eq. (1.2); §2.1 Definition 2.2 & Eq. (2.2), Proposition 2.3, Corollary 2.4 | Jaffard membership `MemJaffard`, Banach space `JaffardSpace` via `SequenceSpace.WeightedLp ∞`, isometric involution, $\nu_r$-moderate weights `IsModerateWeight`, bounded action on $\ell^p_m(X; \mathcal{H})$ for $\frac{d}{s - r} < p \le \infty$, and canonical embedding `jaffardToLpCLM` into $\mathcal{B}(\ell^p(X; \mathcal{H}))$. |
| `Papers/arxiv_2501_09603/JaffardErrata.lean` | §2.1 Proposition 2.3 | Counterexample on `d = 1`, `X = intLattice 1`, `H = ℂ`, `r = 3`, `s = 5` showing the printed inequality $m(x + y) \le C m(y) \nu_r(y)$ fails to ensure boundedness or self-mapping on $\ell^p_m(X; \mathcal{H})$ for all $\frac{1}{2} < p \le \infty$. |
| `Papers/arxiv_2501_09603/JaffardAlgebra.lean` | §2.1 Proposition 2.5 & Eq. (2.3), Eq. (2.4), Corollary 2.6 | Matrix multiplication `JaffardSpace.mul`, unital `⋆`-algebra `JaffardClass` with isometric involution, left-regular Banach `⋆`-algebra `JaffardAlgebra` and unit-sphere norm formula, `toLp2StarAlgHom`, and `jaffardStarSubalgebra`. |
| `Papers/arxiv_2501_09603/JaffardInverseClosed.lean` | §1 Eq. (1.3); §2.2 Lemma 2.9 & Eq. (2.6), Lemma 2.11 & Eq. (2.7), Theorem 2.12 | Continuous embedding into $\mathcal{B}(\ell^2(X; \mathcal{H}))$, quadratic interpolation inequality ($\gamma = 1 - d/s$), inverse-closedness and symmetry of $\mathcal{J}_s$ in $\mathcal{B}(\ell^2(X; \mathcal{H}))$, Wiener pair property, and non-normal infinite-dimensional shift perturbation witness on $\mathbb{Z}$ and $\ell^2(\mathbb{N}; \mathbb{C})$. |
| `Papers/arxiv_2501_09603.lean` | Full paper (`arXiv:2501.09603v1`) | Top-level umbrella module re-exporting all modules of the formalization. |
