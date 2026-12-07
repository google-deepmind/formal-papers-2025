# Leveraging Time and Parameters for Nonlinear Model Reduction Methods

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of `arXiv:2501.03853v1` (*Leveraging time and parameters for nonlinear model reduction methods* by Silke Glas and Benjamin Unger) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The items below record discrepancies and modeling conventions encountered in the compiled LaTeX source `GlaU25.tex` (`arXiv:2501.03853v1`) together with the repaired Lean constructions and compiling counterexamples.

### 1. Extended decoder formula and block dimensions in the proof of Theorem 2 (`GlaU25.tex:186-200`)

* **Source location**: `GlaU25.tex` (`arXiv:2501.03853v1`), Section 3, statement and proof of Theorem 2 (`GlaU25.tex:173-202`, specifically lines 186–191 and lines 197–200).
* **Observation**:
  1. `GlaU25.tex:199` defines the extended decoder by
     $$\varphi_{\mathrm{ext}}([t, \mu]^{\mathsf{T}}) = [1, \varphi(t, \mu), 1_{1\times p}]^{\mathsf{T}},$$
     placing the constant $1$ in the time slot and the constant vector $1_{1\times p}$ in the parameter slot rather than $t$ and $\mu$. Because the extended snapshots are $z_i = [t_i, x_i, \mu_i]^{\mathsf{T}}$, this formula does not reconstruct $z_i$ whenever $t_i \neq 1$ or $\mu_i \neq 1_{1\times p}$.
  2. `GlaU25.tex:186-191` writes $W_{\mathrm{ext}} = [W_{\mathrm{t}}, W_{\mathrm{x}}, W_{\mathrm{p}}] \in \mathbb{R}^{(1+n+p)\times r}$ horizontally, and `GlaU25.tex:197` writes $W_{\mathrm{t}} = 1$ and $W_{\mathrm{p}} = [0_{(1+n)\times r}, \mathrm{Id}_{\mathbb{R}^p}]$, which have incompatible matrix dimensions for extracting $[t, \mu]^{\mathsf{T}}$ from $z = [t, x, \mu]^{\mathsf{T}}$.
* **Counterexample in Lean**: `Papers.arxiv_2501_03853.paperProofDecoder_counterexample` (in [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean)) instantiates `paperProofDecoder` (`y ↦ packExt 1 (φ y) (fun _ ↦ 1)`) on the single snapshot $z_0 = [2, 0, 0]^{\mathsf{T}}$ ($n = 1$, $p = 1$, $M = 1$, $(t_0, \mu_0) = (2, 0)$) of the smooth zero solution $x(t; \mu) = 0$, proving that for every $\varphi : \mathbb{R}^2 \to \mathbb{R}^1$,
  $$\sum_{i=1}^1 \|z_i - \varphi_{\mathrm{ext}}(W_{\mathrm{ext}}^{\mathsf{T}} z_i)\|_2^2 \ge 2 > 0,$$
  whereas the repaired decoder attains $0$.
* **Formalized statement**: [`Setting.lean`](Papers/arxiv_2501_03853/Setting.lean) defines the vertical block matrix `extCanonicalMatrix n p : Matrix (Fin (1 + n + p)) (Fin (1 + p)) ℝ` with top block $[1, 0_{1\times p}]$, zero middle block $0_{n\times(1+p)}$, and bottom block $[0_{p\times 1}, I_p]$, satisfying `(extCanonicalMatrix n p)ᵀ *ᵥ packExt t x μ = packTP t μ`. [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean) defines `extCanonicalDecoder x` mapping $[t, \mu]^{\mathsf{T}} \mapsto [t, x(t; \mu), \mu]^{\mathsf{T}}$ and proves `extSnapshotReconLoss_extCanonicalMatrix_eq_zero` and `thm_linEncoder_eq`.

### 2. Implicit injectivity in $\rho = \varphi^{-1}$ in the proof of Theorem 2 (`GlaU25.tex:197`)

* **Source location**: `GlaU25.tex` (`arXiv:2501.03853v1`), Section 3, proof of Theorem 2 (`GlaU25.tex:197`).
* **Observation**: `GlaU25.tex:197` sets $\rho = \varphi^{-1}$ where $\varphi$ is the `(time × parameter)`-to-solution map. When $(t, \mu) \mapsto x(t; \mu)$ is not globally injective on the parameter–time domain, a left inverse $\rho$ recovering $(t, \mu)$ from $x(t; \mu)$ does not exist globally, even for non-constant smooth IVP solutions.
* **Counterexample in Lean**: `Papers.arxiv_2501_03853.noGlobalInverse_counterexample` (in [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean)) instantiates the non-constant, globally analytic two-dimensional parametric IVP $\dot{x}_0 = x_0$, $\dot{x}_1 = 1$, $x(0; \mu) = [\exp(\mu_0), \mu_0]^{\mathsf{T}}$ with global solution $x(t; \mu) = [\exp(\mu_0 + t), \mu_0 + t]^{\mathsf{T}}$ on $\mathbb{R} \times \mathbb{R}$, proving $x(1; [0]) = x(0; [1])$ and hence that no encoder $\rho : \mathbb{R}^2 \to \mathbb{R}^2$ satisfies $\rho(x(t; \mu)) = [t, \mu]^{\mathsf{T}}$ (equivalently $\neg \exists \rho,\, \rho \circ \varphi = \mathrm{id}$).
* **Formalized statement**: [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean) separates the two cases cleanly: on any finite snapshot family `{x_i}_{i=1}^M` with reduced dimension $r \ge 1$, zero reconstruction loss is unconditionally attained even by a smooth (polynomial) decoder and linear encoder (`isLeast_snapshotReconLoss_contDiff`, `thm_linEncoder_smooth`), and when a smooth left-inverse encoder $\rho$ exists on the snapshots, the same $\rho$ and `timeParamDecoder x` attain zero loss (`thm_linEncoder_smooth_with_encoder`).

### 3. Extended linear-decoder optimality remark (`GlaU25.tex:228-233`)

* **Source location**: `GlaU25.tex` (`arXiv:2501.03853v1`), Section 3, extended-state discussion following Theorem 3 (`GlaU25.tex:228-233`).
* **Observation**:
  1. `GlaU25.tex:232` writes $\rho_{\mathrm{ext}} \colon \mathbb{R}^{n+1} \to \mathbb{R}^r$, a domain typo for $\mathbb{R}^{1+n+p} \to \mathbb{R}^r$ (matching $z_i \in \mathbb{R}^{1+n+p}$ and $V_{\mathrm{ext}} \in \mathbb{R}^{(1+n+p)\times r}$).
  2. `GlaU25.tex:230-232` omits the column-orthonormality condition $V_{\mathrm{ext}}^{\mathsf{T}} V_{\mathrm{ext}} = I_r$ when claiming that $\rho_{\mathrm{ext}}(z) = V_{\mathrm{ext}}^{\mathsf{T}} z$ minimizes $\sum_{i=1}^M \|z_i - V_{\mathrm{ext}} \rho_{\mathrm{ext}}(z_i)\|_2^2$.
* **Counterexample in Lean**: `Papers.arxiv_2501_03853.nonOrthonormal_extLinearDecoder_counterexample` (in [`LinearDecoder.lean`](Papers/arxiv_2501_03853/LinearDecoder.lean)) takes $n = 1, p = 0, M = 1, r = 1$, $Z = [1, 0]^{\mathsf{T}}$, and $V_{\mathrm{ext}} = [2, 0]^{\mathsf{T}}$, proving `linearDecoderLoss Z V_ext (fun z ↦ V_extᵀ *ᵥ z) = 9 > 0` while `ρ_ext _ := ![1 / 2]` attains `0`.
* **Formalized statement**: `Papers.arxiv_2501_03853.isLeast_linearDecoderLoss_ext` uses domain `Fin (1 + n + p) → ℝ` and requires `V_ext.IsOrthonormalCols`.

### 4. Smoothness domain convention and Section 4.3 notation (`GlaU25.tex:124,135-138,173-194,512`)

* **Smoothness domain**: Matching the paper's total decoder and encoder domains $\varphi \colon \mathbb{R}^r \to \mathbb{R}^n$ and $\rho \colon \mathbb{R}^n \to \mathbb{R}^r$ (`GlaU25.tex:124`), `thm_cor3_6_smooth_surrogate` and `thm_linEncoder_smooth` assume global `ContDiff ℝ k` on `ℝ × (Fin p → ℝ)`. Local domain counterparts on `I ×ˢ P` (`contDiffOn_timeParamDecoder`, `thm_cor3_6_smoothOn_surrogate`, `contDiffOn_extCanonicalDecoder`, `isLeast_extSnapshotReconLoss_contDiffOn`, and `thm_linEncoder_smoothOn`) are also provided in [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean).
* **Advection initial profile notation**: `GlaU25.tex:512` writes $x(t, \xi) = x(\xi - ct)$ with the subscript $0$ omitted on the right-hand side; `sawtoothAdvectionSol` in [`Benchmarks.lean`](Papers/arxiv_2501_03853/Benchmarks.lean) formalizes the intended travelling-wave solution $x_0(\xi - ct)$.

## Source & Attribution

- **Title**: *Leveraging time and parameters for nonlinear model reduction methods*
- **Author(s)**: Silke Glas, Benjamin Unger
- **Copyright**: Copyright © 2025 Silke Glas, Benjamin Unger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.03853 (`arXiv:2501.03853v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, analytical PDE models, autoencoder architectures, and exact numerical examples from `GlaU25.tex` (`arXiv:2501.03853v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical PyTorch/Adam optimization runs, training runtimes, and plotted simulation tables reported in Section 4 (whose `.dat` data files are not bundled in the LaTeX source) are outside the scope of this formalization; instead, the formalization covers the exact autoencoder architectures, parameter counts, error functional, Burgers' analytical Cole–Hopf solution, and sawtooth advection PDE and non-smoothness properties.

## Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Section 2 & 3, Eq. (1)–(4) (`GlaU25.tex:101-163`) | [`Setting.lean`](Papers/arxiv_2501_03853/Setting.lean) | `ParametricIVP`, `IsErrorFreeSurrogate`, `HasPointProjection`, linear/nonlinear Petrov–Galerkin ROMs, `packExt`, `extendedIVP_isSolutionOn_iff`, `extCanonicalMatrix` |
| Section 2 & 3, Theorems 1 & 2 (`GlaU25.tex:135-202`) | [`LinearEncoder.lean`](Papers/arxiv_2501_03853/LinearEncoder.lean) | Error-free `(p + 1)`-dimensional surrogates (`thm_cor3_6_timeParamSurrogate`, `thm_cor3_6_smooth_surrogate`, `thm_cor3_6_smoothOn_surrogate`, `thm_cor3_6_petrovGalerkin`), linear-encoder reconstruction equivalence (`thm_linEncoder_eq`, `thm_linEncoder_smooth`, `thm_linEncoder_smoothOn`), `paperProofDecoder_counterexample`, `noGlobalInverse_counterexample`, 2D IVP witnesses |
| Section 3, Theorem 3, Eq. (5) & Example 1 (`GlaU25.tex:211-273`) | [`LinearDecoder.lean`](Papers/arxiv_2501_03853/LinearDecoder.lean) | Eckart–Young–Mirsky linear-decoder optimality (`thm_linearDecoder_linear_eq_nonlinear`), discrete Kolmogorov width identity, extended-state bounds (`isLeast_linearDecoderLoss_ext`, `nonOrthonormal_extLinearDecoder_counterexample`) & singular-value interlacing (`singularValues_ext_add_le`), Example 1 bounds (`ex1_comparison`) |
| Section 4, Eq. (7)–(8) (`GlaU25.tex:275-645`) | [`Benchmarks.lean`](Papers/arxiv_2501_03853/Benchmarks.lean) | `NeuralNetwork.ANN` configurations (I)–(V) and scenarios (A)–(C) with parameter counts, `avgRelativeL2Error`, Cole–Hopf Burgers' solution (`isClassicalViscousBurgersOn_burgersSol`), sawtooth advection PDE and non-differentiability |
