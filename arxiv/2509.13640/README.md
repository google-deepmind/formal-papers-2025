# Local Energy Decay for 2-D Wave Equations with Variable Coefficients (`arXiv:2509.13640`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryo Ikehata, *"Local energy decay for 2-D wave equations with variable
coefficients"* (`arXiv:2509.13640v1`, Journal of Mathematical Analysis and Applications, 2026, DOI:
`10.1016/j.jmaa.2026.130554`).

All theorems, lemmas, propositions, and counterexamples in this formalization are verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems
and zero `sorry`s.

## Source & Attribution

- **Title**: *Local energy decay for 2-D wave equations with variable coefficients*
- **Author(s)**: Ryo Ikehata
- **Copyright**: Copyright © 2026 Ryo Ikehata (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.13640v1 (`arXiv:2509.13640v1`); DOI: https://doi.org/10.1016/j.jmaa.2026.130554; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

The formalization covers the entire 2-D variable-coefficient Cauchy problem
$\partial_t^2 u - \nabla \cdot (K(x)\nabla u) = 0$ on $(0, \infty) \times \mathbb{R}^2$ with
smooth compactly supported initial data $(u_0, u_1)$ in $B_L$ (`HasInitialData`), bounded $C^1$
bulk modulus $K \in \mathrm{BC}^1(\mathbb{R}^2)$ (`IsBC1`), ellipticity `(K-1)` (`HasK1`),
far-field constancy `(K-3)` (`HasK3`), and the three radial/Lipschitz structural conditions
`(K-2)`, `(K-4)`, and `(K-5)`:

- **General variable-speed wave infrastructure**: `PaperLib/Analysis/PDE/Wave/VariableSpeed.lean`
  and `PaperLib/Analysis/PDE/Wave/LightCone.lean` establish Green identities, energy conservation,
  time antiderivative identities, backward light-cone vanishing, and finite propagation speed on
  any finite-dimensional real inner product space under standard Lean axioms.
- **Section 2 multipliers & weighted energy**: `Multipliers.lean` proves the Morawetz identity
  (Lemma 2.1), the Todorova–Yordanov identity (Lemma 2.2), and the far-field weighted energy
  estimate (Lemma 2.3).
- **Section 2 Newtonian potential & $L^2$ growth**: `NewtonianEstimates.lean` realizes the planar
  Newtonian potential `h`, proves Poisson's equation `-Δ h = u₁`, Lemmas 2.4 and 2.6, inequality
  (2.16), the sharp annular estimate `lemma_N10_sharp` (repairing Lemma 2.5), and Proposition 2.1
  (`‖u(t)‖ ≤ C₁(‖u₀‖ + ‖u₁‖_∞) + C₂ √(log t) ‖u₁‖₁`).
- **Sections 1, 3–5 local energy decay theorems**: `DecayRates.lean` proves Lemmas 3.1 and 3.2,
  Theorem 1.1 (`E_{u,R}(t) = O(t⁻¹ √(log t))`), Theorem 4.1 (`E_{u,R}(t) = O(t^{γ₀ - 1} √(log t))`),
  and Theorem 5.1 (`E_{u,R}(t) = O(t^{η₀ - 1} √(log t))`).
- **Non-vacuity & strict separation witnesses**: `Witnesses.lean` constructs a non-zero classical
  Cauchy solution for `K ≡ 1` via 3D-to-2D Kirchhoff descent (`non_vacuity_joint_hypotheses`) and
  non-constant smooth witnesses for `(K-2)`, Remark 4.2 / `(K-4)` failing `(K-2)`, and `(K-5)`.

Two minor statement discrepancies in Section 2 (`ψ` differentiability at `x = 0` and an omitted
`- log(2L)` term in Lemma 2.5 when `0 < L < 1/2`) are documented with counterexamples and sharp
repairs in [Formalization Notes](#formalization-notes); all downstream theorems hold unconditionally for all `L > 0`
and `r₀ > 0`.

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2509_13640.lean` | Public re-export umbrella for the paper formalization |
| `Papers/arxiv_2509_13640/Basic.lean` | `E2`, `L¹`/`L²`/`L^∞` norms, energies `E_u`/`E_{u,R}`, `k₁`, `(1.3)`, `BC¹`, `(K-1)`–`(K-5)`, 2-D FSP and energy conservation |
| `Papers/arxiv_2509_13640/Multipliers.lean` | Lemma 2.1, Lemma 2.2, weights `ψ`/`φ`, regularity of `ψ` at `0`, Lemma 2.3 |
| `Papers/arxiv_2509_13640/NewtonianEstimates.lean` | Planar potential `h`, Poisson equation (2.12), Lemmas 2.4 & 2.6, inequality (2.16), sharp Lemma 2.5 repair & counterexample, Proposition 2.1 |
| `Papers/arxiv_2509_13640/DecayRates.lean` | Inequality (3.1), Lemmas 3.1 & 3.2, inequalities (4.1) & (5.1), Theorems 1.1, 4.1, and 5.1 |
| `Papers/arxiv_2509_13640/Witnesses.lean` | Joint Cauchy non-vacuity witness and non-constant `(K-2)`, Remark 4.2 `(K-4)`, and `(K-5)` witnesses |
| `PaperLib/Analysis/PDE/Wave/VariableSpeed.lean` | Dimension-independent scalar variable-speed wave operators, energy balance, time antiderivative |
| `PaperLib/Analysis/PDE/Wave/LightCone.lean` | Backward light-cone vanishing and finite speed of propagation |

## Formalization Notes

Source: Ryo Ikehata, *Local energy decay for 2-D wave equations with variable coefficients*, `arXiv:2509.13640v1` (`2025-local_decay.tex`, DOI `10.1016/j.jmaa.2026.130554`).

All proofs and counterexamples below are established in Lean 4 under standard Lean axioms.

### 1. Regularity of the Todorova–Yordanov Weight $\psi$ at the Origin (Section 2, equations (2.1)–(2.3))

- **Compiled source claim**: Section 2 defines $\psi(t, x) = 1 + |x| - \sqrt{k_0}\,t$ for $|x| \ge \sqrt{k_0}\,t$ and $(1 + \sqrt{k_0}\,t - |x|)^{-1}$ for $|x| < \sqrt{k_0}\,t$, and states that $\psi \in C^1([0, \infty) \times \mathbb{R}^2)$ satisfies $\psi_t < 0$, $k_0 |\nabla \psi|^2 - \psi_t^2 = 0$, and $\psi > 0$ for all $(t, x) \in [0, \infty) \times \mathbb{R}^2$.
- **Discrepancy**: Because $x \mapsto \|x\|$ is not differentiable at $x = 0$, $\psi(t, \cdot)$ is not Fréchet differentiable at the origin for any $t \in \mathbb{R}$, so $\psi \notin C^1([0, \infty) \times \mathbb{R}^2)$ and the classical eikonal equation is undefined at $x = 0$.
- **Counterexamples in Lean**: `Papers.arxiv_2509_13640.erratum1_psi_not_differentiableAt_zero`, `Papers.arxiv_2509_13640.erratum1_psi_not_differentiableWithinAt_origin`, and `Papers.arxiv_2509_13640.erratum1_psi_not_contDiffOn` (`Papers/arxiv_2509_13640/Multipliers.lean`).
- **Resolution**: Away from the origin, $\psi \in C^1(\mathbb{R} \times (\mathbb{R}^2 \setminus \{0\}))$ (`contDiffOn_psi_punctured`) and $k_0 \|\nabla \psi(t, x)\|^2 - (\partial_t \psi(t, x))^2 = 0$ (`eikonal_psi_eq_zero`) hold verbatim. Since Lemma 2.3 only applies $\psi$ on $\{x : \|x\| \ge r_0\}$ with $r_0 > 0$, patching $\phi(t)$ on $B_{r_0}$ with $\psi(t, x)$ on $\{x : \|x\| > r_0\}$ via a smooth radial cutoff in $(r_0/2, r_0)$ establishes Lemma 2.3 (`lemma2_6_weighted_energy`) unconditionally for every $r_0 > 0$.

### 2. Omitted $-\log(2L)$ Term in Lemma 2.5 (Section 2, Lemma 2.5 and equation (2.18))

- **Compiled source claim**: Under the standing support hypothesis $\mathrm{supp}\, u_1 \subset B_L$ ($L > 0$), Lemma 2.5 states that for all $t \ge 0$,
  $$\int_{|x| \le 2L + k_1 t} |\nabla h(x)|^2\,dx \le I_h + 2\pi C^2 \|u_1\|_{L^1}^2 \log(2L + k_1 t),$$
  dropping $-\log(2L)$ in equation (2.18).
- **Discrepancy**: Dropping $-\log(2L)$ requires $2L \ge 1$ ($L \ge 1/2$). When $0 < L < 1/2$ and $t = 0$, $\log(2L + k_1 t) = \log(2L) < 0$, so the right-hand side is strictly smaller than $I_h$ whenever $u_1 \not\equiv 0$ and $C > 0$.
- **Counterexample in Lean**: `Papers.arxiv_2509_13640.erratum2_lemma_N10_false_at_quarter` (`Papers/arxiv_2509_13640/NewtonianEstimates.lean`) exhibits $K \equiv 1$ ($k_m = k_0 = r_0 = 1$), $L = 1/4$, $t = 0$, and a smooth radial bump $u_1$ supported in $B_{1/4}$ satisfying all standing hypotheses `(1.3)`, `BC^1`, `(K-1)`–`(K-3)`, for which the literal inequality of Lemma 2.5 fails for every $C > 0$.
- **Resolution**: Replacing $\log(2L + k_1 t)$ by $\log\bigl((2L + k_1 t) / (2L)\bigr)$ yields the sharp estimate `lemma_N10_sharp` for all $L > 0$, while `lemma_N10_of_half_le` recovers the literal inequality when $L \ge 1/2$. For $t \ge \max(e, 1 + k_1 / (2L))$, $\log\bigl((2L + k_1 t)/(2L)\bigr) \le 2 \log t$, so Proposition 2.1 (`prop2_7_l2_growth`) and Theorems 1.1, 4.1, and 5.1 hold for every $L > 0$.
