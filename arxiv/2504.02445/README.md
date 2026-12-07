# Improved Universal Approximation with Neural Networks Studied via Affine-Invariant Subspaces of $L_2(\mathbb{R}^n)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2504.02445v1` by Samuel Probst and Cornelia Schneider.

## Formalization Notes

None. Every theorem, lemma, and remark statement in the compiled manuscript `arXiv:2504.02445v1` holds as stated under standard mathematical conventions and is formalized without modification.

## Source & Attribution

- **Title**: *Improved universal approximation with neural networks studied via affine-invariant subspaces of $L_2(\mathbb{R}^n)$*
- **Author(s)**: Samuel Probst, Cornelia Schneider
- **Copyright**: Copyright © 2025 Samuel Probst, Cornelia Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.02445 (`arXiv:2504.02445v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and remark in `arXiv:2504.02445v1` is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the full proof of Wiener's $L_2(\mathbb{R}^n)$ translation-invariant subspace theorem and the Lebesgue density theorem on open Euclidean balls. No external megatheorems or conditional open-conjecture hypotheses are used.

## Mathematical Summary & Module Mapping

All paper-specific declarations reside in `namespace Papers.arxiv_2504_02445` across three modules:

1. **`Papers/arxiv_2504_02445/MeasureTheory.lean` (Section 2: Measure Theory & $\mathrm{GL}(n, \mathbb{Q})$ Orbits)**
   - Models $\mathbb{R}^n$ as `EuclideanSpace ℝ (Fin n)` with its canonical $2$-norm, open balls `Metric.ball`, and $n$-dimensional Lebesgue `volume`, together with continuous linear equivalence actions `glRealEquiv` and `glRatEquiv` of `Matrix.GeneralLinearGroup (Fin n) ℝ` and `Matrix.GeneralLinearGroup (Fin n) ℚ`.
   - **Theorem 4**: `lebesgue_density` and `lebesgue_density_ennreal` establish almost-everywhere convergence $\lim_{r \searrow 0} \mathcal{L}^n(B_r(x) \cap E) / \mathcal{L}^n(B_r(x)) = 1$ on open balls for Lebesgue measurable (`NullMeasurableSet E volume`) $E \subseteq \mathbb{R}^n$.
   - **Lemma 5**: `intersection_volume_transitive` (in `EReal`, avoiding truncated subtraction even when $\mathcal{L}^n(M_1 \cap M_k) = \infty$) and `intersection_volume_transitive_real` prove $\mathcal{L}^n(M_1 \cap M_k) \ge \sum_{i=1}^{k-1} \mathcal{L}^n(M_i \cap M_{i+1}) - \sum_{i=2}^{k-1} \mathcal{L}^n(M_i)$ for $k \ge 3$ and Lebesgue measurable $M_1, \dots, M_k$ when $M_2, \dots, M_{k-1}$ have finite measure.
   - **Lemma 6**: `exists_glRat_ball_volume_approx` constructs $M \in \mathrm{GL}(n, \mathbb{Q})$ approximating $B_{r_b}(b)$ by $M(B_{r_a}(a))$ in both volume and overlap volume whenever $\|b\|_2 / \|a\|_2 = r_b / r_a$.
   - **Theorem 7**: `glRatOrbit_ae_eq_univ` and `volume_compl_glRatOrbit_eq_zero` prove $\mathrm{GL}(n, \mathbb{Q}) \cdot A =_{\mathrm{a.e.}} \mathbb{R}^n$ for every Lebesgue measurable set $A \subseteq \mathbb{R}^n$ of positive Lebesgue measure, accompanied by the null-set sharpness witness `not_aeEqSet_glRatOrbit_singleton_zero_univ`.

2. **`Papers/arxiv_2504_02445/WienerTauberianL2.lean` (Section 2: $L_2(\mathbb{R}^n)$ Wiener Subspace Theorem & Fourier Covariance)**
   - Connects real $L_2(\mathbb{R}^n)$ (`Lp ℝ 2 volume`) and complex $L_2(\mathbb{R}^n)$ (`Lp ℂ 2 volume`) via `toComplexL2`, `reL2`, `imL2`, and the Plancherel transform `fourierL2Real`.
   - **Theorem 3**: `exists_measurableSet_eq_zeroFourierSubspace` and `exists_measurableSet_eq_zeroFourierSubspaceComplex` prove that every closed translation-invariant subspace $U \subseteq L_2(\mathbb{R}^n)$ has the form $\mathcal{U}(E) = \{f \in L_2(\mathbb{R}^n) : \widehat{f}|_E = 0\}$ (`zeroFourierSubspace E`) for a measurable set $E \subseteq \mathbb{R}^n$.
   - **Lemma 8 & Fourier Linear Covariance**: `HasNoZerosIn` formalizes representative-independent nonvanishing on $M$, `volume_inter_eq_zero_of_mem_zeroFourierSubspace` proves $\mathcal{L}^n(M \cap E) = 0$ for $f \in \mathcal{U}(E)$ whose Fourier transform has no zeros in $M$, and `coeFn_fourierL2Real_compCLEReal` together with `hasNoZerosIn_fourierL2Real_compCLEReal` establish $\widehat{f \circ A}(x) = |\det A|^{-1} \widehat{f}(A^{-\top} x)$ a.e. and transport of zero-free spectral sets along $A^\top$.

3. **`Papers/arxiv_2504_02445/NeuralNetworks.lean` (Sections 1–3: Affine-Invariant Subspaces, Neural Networks & $\mathrm{ReLU}$)**
   - **Affine-Invariant Subspaces & Theorem 2**: `compAffineL2`, `IsAffineInvariant`, and `isAffineInvariant_iff_matrix_trans` model invariance under invertible affine maps $x \mapsto M x + v$ ($\det M \neq 0$); `affineInvariant_eq_top_or_bot` (and `affineInvariantComplex_eq_top_or_bot`) prove that every closed affine-invariant subspace of $L_2(\mathbb{R}^n)$ is either $\top$ ($L_2(\mathbb{R}^n)$) or $\bot$ ($\{0\}$).
   - **Theorem 1**: `affineAtom1D`, `neuralNetSet`, and `neuralNetSubmodule` define one-hidden-layer neural networks $\sum_{i=1}^N \lambda_i f(\alpha_i x - \theta_i)$ ($\alpha_i \neq 0$) in $L_2(\mathbb{R})$; `dense_neuralNetSet`, `topologicalClosure_neuralNetSubmodule_eq_top`, and `exists_neuralNet_approx` prove density in $L_2(\mathbb{R})$ for every $f \in L_2(\mathbb{R})$ with $f \neq 0$.
   - **Remark 1 (General Activations & $\mathrm{ReLU}$)**: `generalNeuralNetSubmodule` models $N_\sigma \cap L_2(\mathbb{R})$ for arbitrary $\sigma : \mathbb{R} \to \mathbb{R}$, `dense_generalNeuralNetSubmodule_of_exists_closure_ne_zero` and `dense_generalNeuralNetSubmodule_of_exists_ne_zero` establish universal approximation whenever a single nonzero $L_2(\mathbb{R})$ function lies in its closure, and `relu`, `not_memLp_relu_two`, `reluHat`, `reluHat_eq_piecewise`, and `dense_generalNeuralNetSubmodule_relu` prove density of square-integrable one-hidden-layer $\mathrm{ReLU}$ networks in $L_2(\mathbb{R})$.
   - **Non-Vacuity & Sharpness**: `zeroFourierSubspace_ball_nontrivial` and `not_isAffineInvariant_zeroFourierSubspace_ball` exhibit a closed translation-invariant subspace strictly between $\bot$ and $\top$ in every dimension $n \ge 1$; `exists_activation_dense_neuralNetSet_not_dense_translations` constructs an explicit band-limited $f \in L_2(\mathbb{R}) \setminus \{0\}$ whose affine neural networks are dense in $L_2(\mathbb{R})$ while its pure translates are not; `not_dense_neuralNetSet_zero` confirms sharpness of $f \neq 0$.
