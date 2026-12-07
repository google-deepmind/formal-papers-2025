# Nonlinear Oscillators at Resonance with Periodic Forcing

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Root Lean Module**: `Papers.arxiv_2512_14940` (`Papers/arxiv_2512_14940.lean`)

## Source & Attribution

- **Title**: *Nonlinear oscillators at resonance with periodic forcing*
- **Author(s)**: Philip Korman, Yi Li
- **Copyright**: Copyright © 2025 Philip Korman, Yi Li (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2512.14940> (`arXiv:2512.14940v1`); *Quarterly of Applied Mathematics* 2025, Vol. 83, No. 3, 573–579
- **Source file**: `harmonic-new9.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Paper Reference | Description | Lean Module & Declarations |
|:--- |:--- |:--- |
| Sec. 1, Eqs. `(1.1)`–`(1.5)` (`\lbl{1}`, `\lbl{2}`, `\lbl{2.1}`, `\lbl{1a}`, `\lbl{1b}`) | Resonant oscillator ODEs, Liénard primitive $F(x) = \int_0^x f(z)\,dz$, Fourier coefficients $A_n, B_n$, and finite limit conditions at $\pm\infty$ | `NecessityAndUnboundedness` (`HasFiniteLimitsBetween`) & `PaperLib.Analysis.ResonantOscillator.Basic` |
| Sec. 1, Theorem 1.1 | Lazer–Leach necessary and sufficient existence theorem for $x'' + g(x) + n^2 x = e(t)$ | `LazerLeachExistence` (`thm_lazer_leach`) |
| Sec. 1, Theorem 1.2 (`\lbl{thm:2}`) | Lazer–Korman–Li necessary and sufficient existence theorem for $x'' + f(x)x' + n^2 x = e(t)$ | `KormanLiExistence` (`thm_lazer_korman_li`) |
| Sec. 1, Proposition 1 (`\lbl{prop:30}`) & Sec. 2, Proposition 4 (`\lbl{prop:2}`) | Necessary condition $\sqrt{A_n^2 + B_n^2} < 2n(F(+\infty)-F(-\infty)) + 2(g(+\infty)-g(-\infty))$ and its $\sup/\inf$ generalization | `NecessityAndUnboundedness` (`prop_necessary_condition`, `prop_necessary_condition_exists`, `prop_necessary_condition_bdd`) |
| Sec. 1, Proposition 2 (`\lbl{prop:20}`) & Sec. 2, Eqs. `(2.3)`–`(2.8)` (`\lbl{n1}`–`\lbl{n5}`) | Non-sufficiency of the combined resonance bound for $x'' + f(x)x' + g(x) + n^2 x = e(t)$ via high-frequency harmonic forcing | `NonSufficiencyCounterexample` (`prop_condition_not_sufficient`) |
| Sec. 1, Proposition 3 (`\lbl{prop:1}`) & Sec. 2, Proposition 6 (`\lbl{prop:4}`) | Global divergence $\lim_{t \to \pm\infty} (x(t)^2 + x'(t)^2) = \infty$ and Poincaré-map divergence above the resonance threshold | `NecessityAndUnboundedness` (`prop_unbounded_solutions_sup_inf`, `prop_unbounded_solutions_limits`, `prop_poincare_map_divergence_of_lipschitz`) |
| Sec. 2, Lemmas 2.1 & 2.2 (`\lbl{lma:1}`, `\lbl{lma:2}`) | Sign-locus integrals of $\cos(nt - \varphi)$ and $\sin(nt - \varphi)$ on $(0, 2\pi)$ | `NecessityAndUnboundedness` (`lemma_cos_sign_integrals`, `lemma_sin_sign_integrals`) |
| Sec. 2, Proposition 5 (`\lbl{prop:o}`) & Lemma 2.3 (`\lbl{lma:*}`) | Discrete Alonso–Ortega Lyapunov divergence on $\mathbb{R}^2$ and a priori energy bound on $[0, 2\pi]$ | `NecessityAndUnboundedness` (`prop_alonso_ortega_discrete`, `lemma_interval_energy_bound`) |
| Non-vacuity witnesses | Unconditional non-degenerate joint-hypothesis witnesses for all headline theorems and propositions | `Witnesses` (`prop_necessary_condition_witness`, `prop_necessary_condition_bdd_witness`, `thm_lazer_leach_witness`, `thm_lazer_korman_li_witness`, `prop_condition_not_sufficient_witness`, `lemma_interval_energy_bound_witness`, `prop_unbounded_solutions_limits_witness`, `prop_unbounded_solutions_sup_inf_witness`, `prop_poincare_map_divergence_witness`, `prop_alonso_ortega_discrete_witness`) |
