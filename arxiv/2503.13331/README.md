# Bifurcations and Intermittency in Coupled Dissipative Kicked Rotors

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical definitions, bifurcation equations, order-parameter identities, and linear stability proofs in Jin Yan, *"Bifurcations and Intermittency in Coupled Dissipative Kicked Rotors"* (`arXiv:2503.13331v2`).

## Formalization Notes

The notes below record two minor statement discrepancies observed while formalizing Jin Yan, *"Bifurcations and Intermittency in Coupled Dissipative Kicked Rotors"* (`arXiv:2503.13331v2`, `mainArxiv2.tex`).

### 1. Sign condition $\cos(2\theta) \ge 0$ for $|Z_2| = 2|Z_1|^2 - 1$ and $Q = 0$ in Section 3.3 (Order parameter and phase diagram)

- **Source location**: `mainArxiv2.tex` (`arXiv:2503.13331v2`), Section 3.3 (Order parameter and phase diagram):
  > *"Consider an angle configuration with perfect spatial symmetry where there are equal numbers of $\pm \theta$ ($\theta$ is a constant), then $Z_1 = \cos \theta$ and $Z_2 = \cos 2\theta$, and thus the relation $|Z_2| = 2|Z_1|^2 - 1$ holds."*
- **Note**: For an angle configuration of $2M$ rotors ($M > 0$) with $M$ phases equal to $+\theta$ and $M$ phases equal to $-\theta$ ($\theta \in [-\pi, \pi]$), one indeed has $Z_1 = \cos\theta$ and $Z_2 = \cos(2\theta) = 2\cos^2\theta - 1 = 2|Z_1|^2 - 1$. Taking the modulus gives $|Z_2| = |\cos(2\theta)|$, which equals $2|Z_1|^2 - 1 = \cos(2\theta)$ (so that $Q = |Z_2| - (2|Z_1|^2 - 1) = 0$) **if and only if** $\cos(2\theta) \ge 0$ (e.g., $|\theta| \le \pi/4$ or $|\theta| \ge 3\pi/4$ on $[-\pi, \pi]$). Whenever $\cos(2\theta) < 0$, one instead has $Q = |\cos(2\theta)| - \cos(2\theta) = -2\cos(2\theta) > 0$; for example, at $\theta = \pi/2 \in [-\pi, \pi]$ on $N = 2$ rotors, $\theta = (\pi/2, -\pi/2)$ is $\pm\theta$-balanced yet satisfies $Z_1 = 0$, $Z_2 = -1$, $|Z_2| = 1 \neq -1 = 2|Z_1|^2 - 1$, and $Q = 2 \neq 0$.
- **Formalization resolution**: In [`Papers/arxiv_2503_13331/PatternsAndOrder.lean`](Papers/arxiv_2503_13331/PatternsAndOrder.lean), `combinedOrderParam_balanced_pm_theta_eq` proves unconditionally for every $\pm\psi$-balanced configuration that $Q = |\cos(2\psi)| - \cos(2\psi)$ and $Q = 0 \iff 0 \le \cos(2\psi)$, `combinedOrderParam_balanced_pm_theta` states $Q = 0$ under the sharp hypothesis $0 \le \cos(2\psi)$, and `combinedOrderParam_balanced_pm_pi_div_two_counterexample` proves the concrete counterexample at $\psi = \pi/2$ on `![Real.pi / 2, -(Real.pi / 2)]`.

### 2. Asymptotic limit of $f'(A)$ as $A \to -\infty$ in Appendix B (Linear stability analysis for the coupled system)

- **Source location**: `mainArxiv2.tex` (`arXiv:2503.13331v2`), Appendix B (Linear stability analysis for the coupled system):
  > *"Moreover, $\lim_{A \to -\infty} f'(A) = -\infty$. Therefore, for $A \leq -2\sqrt{\gamma}$ we have $f(A) \in (-\infty, -\sqrt{\gamma}]$."*
- **Note**: For $\gamma \in (0, 1)$ and $A < -2\sqrt{\gamma}$, the real negative eigenvalue branch is
  $$f(A) = \frac{1}{2}\left(A - \sqrt{A^2 - 4\gamma}\right),$$
  whose derivative is
  $$f'(A) = \frac{1}{2} - \frac{A}{2\sqrt{A^2 - 4\gamma}} = \frac{1}{2}\left(1 + \frac{|A|}{\sqrt{A^2 - 4\gamma}}\right) > 1.$$
  Because $|A| / \sqrt{A^2 - 4\gamma} \to 1$ as $A \to -\infty$, the derivative satisfies $\lim_{A \to -\infty} f'(A) = +1$ (never $-\infty$), whereas the function value itself diverges to $-\infty$: $\lim_{A \to -\infty} f(A) = -\infty$. The conclusion $f(A) \in (-\infty, -\sqrt{\gamma}]$ for $A \le -2\sqrt{\gamma}$ remains valid.
- **Formalization resolution**: In [`Papers/arxiv_2503_13331/LinearStability.lean`](Papers/arxiv_2503_13331/LinearStability.lean), `deriv_negBranchReal_gt_one` proves $1 < f'(A)$ for all $\gamma > 0$ and $A < -2\sqrt{\gamma}$, `not_tendsto_deriv_negBranchReal_atBot` provides an explicit counterexample to $\lim_{A \to -\infty} f'(A) = -\infty$, `tendsto_deriv_negBranchReal_atBot` proves $\lim_{A \to -\infty} f'(A) = 1$, and `tendsto_negBranchReal_atBot` proves $\lim_{A \to -\infty} f(A) = -\infty$.

## Source & Attribution

- **Title**: *Bifurcations and Intermittency in Coupled Dissipative Kicked Rotors*
- **Author(s)**: Jin Yan
- **Copyright**: Copyright © 2025 Jin Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.13331 (`arXiv:2503.13331v2`); DOI: https://doi.org/10.1063/5.0271877; Chaos 35, 073143 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalized theorem and lemma is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- The formalization covers all analytical results in Sections 2–3 and Appendix B of `arXiv:2503.13331v2`. Numerical continuation curves (`BifurcationKit.jl` curve $C_2$), basin-of-attraction visualizations, Monte Carlo momentum histograms, and empirical power-law transient fits are simulation observations in the source article and are outside the scope of deductive proof.
- Two minor statement discrepancies in `arXiv:2503.13331v2` — the condition $\cos(2\theta) \ge 0$ needed for $|Z_2| = 2|Z_1|^2 - 1$ (and $Q = 0$) on $\pm\theta$-balanced configurations in Section 3.3, and the display typo $\lim_{A \to -\infty} f'(A) = -\infty$ (where $\lim_{A \to -\infty} f'(A) = 1$ and $\lim_{A \to -\infty} f(A) = -\infty$) in Appendix B — are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Source section | Main formal content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2503_13331/SingleRotor.lean`](Papers/arxiv_2503_13331/SingleRotor.lean) | Section 2 (Single dissipative kicked rotor) | Zaslavsky map on `ℝ × Real.Angle` and lifted `ℝ × ℝ` with Fréchet derivative matching the `2 × 2` Jacobian `zaslavskyJacMat`, `γ = 0` Arnold circle map and `γ = 1` Chirikov standard map limits, Jacobian determinant `γ` and invertibility for `γ ≠ 0`, average momentum quantization `m p̄ ∈ 2πℤ` for `m`-periodic orbits, fixed-point characterization `p* = 2nπ` and `K₀ sin θ* = 2nπ(γ - 1)`, cone momentum bound `|p*| ≤ |K₀| / (1 - γ)`, complex characteristic equation (`λ ∈ ℂ`, plus real specialization), and explicit fold (`K₀^{\text{fold},n}`) and period-doubling (`K₀^{\text{PD},n}`, `θ = ±arccos(2(1+γ)/K₀)`) bifurcation curves. |
| [`Papers/arxiv_2503_13331/CoupledRotors.lean`](Papers/arxiv_2503_13331/CoupledRotors.lean) | Sections 3 & 3.1 (Coupled dissipative kicked rotors; Simple regular states and their bifurcations) | Nearest-neighbor sine-coupled rotor lattice on `ZMod N`, reduction of spatially homogeneous states to the single-rotor map, critical stability curve `C₁` (`K₀* = -4J + 2(γ + 1)`), period-2 spatial-temporal alternating state characterization on both `coupledRotorMapLift` (`p₀ = 2θ₀`, `R(θ₀) = 0`) and cylinder `coupledRotorMap`, cubic Taylor expansion with fifth-order remainder bound, and pitchfork bifurcation of `R(θ*)` including exact local count of two nonzero roots `±θ*` near `C₁`. |
| [`Papers/arxiv_2503_13331/PatternsAndOrder.lean`](Papers/arxiv_2503_13331/PatternsAndOrder.lean) | Sections 3.2–3.4 (Regular states inside the strip region; Order parameter and phase diagram; Spatiotemporal intermittency near chaos) | Local patch diagnostic `Z` versus `overline{|θ|}` (`0 ≤ Z ≤ 2 overline{|θ|}`, `Z = 0` on homogeneous states, `Z = 2 overline{|θ|}` on pure alternating states, `Z ∈ (0, overline{|θ|})` on general multi-patch HP states and two-block HP families, `Z ∈ (overline{|θ|}, 2 overline{|θ|})` on general multi-patch AP states and two-block AP families), Kuramoto (`Z₁`), Daido (`Z₂`), and combined (`Q`) order parameters (`Q ∈ [-1, 2]`, `Q = 2 ↔ |Z₂| = 1 ∧ Z₁ = 0`, `Q = |cos(2θ)| - cos(2θ)` on `±θ`-balanced configurations so `Q = 0 ↔ cos(2θ) ≥ 0`, `Q = 1` when `Z₁ = Z₂ = 0`), and coarse-grained spatiotemporal spin `s_j(t)` invariance and alternation properties. |
| [`Papers/arxiv_2503_13331/LinearStability.lean`](Papers/arxiv_2503_13331/LinearStability.lean) | Appendix B (Linear stability analysis for the coupled system) | Linearized lattice equations around `(0, 0)` proved as the Fréchet derivative of `coupledRotorMapLift`, discrete Fourier mode reduction (`w = 2πl/N`), `2 × 2` mode matrix and real/complex characteristic polynomial, proof that `‖λ_w^+‖ < 1` for all `w` and `‖λ_w^-‖ ≤ ‖λ_π^-‖`, exact critical crossing `λ_π^- = -1` at `K₀ = K₀*`, and asymptotic limits of `f(A)` and `f'(A)` as `A → -∞`. |
