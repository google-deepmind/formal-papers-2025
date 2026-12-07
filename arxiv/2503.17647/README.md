# A Note on the State Occupancy Distribution for Markov Chains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Phil Pollett, *"A note on the state occupancy distribution for Markov chains"* (`arXiv:2503.17647v2`).

## Source & Attribution

- **Title**: *A note on the state occupancy distribution for Markov chains*
- **Author(s)**: Phil Pollett
- **Copyright**: Copyright © 2025 Phil Pollett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.17647 (`arXiv:2503.17647v2`, version `arXiv:2503.17647v2`, 2025-03-29); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, operator equations, generating-function identities, closed-form two-state occupancy distributions, and expected-occupancy identities in Sections 1–3 of `arXiv:2503.17647v2` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or unformalized sections.

- **Countable-state generality**: Sections 1 and 3 are formalized over arbitrary countable measurable state spaces $S$ with measurable singletons, modeling transition operators $P$, $A$, and $B$ and column vectors $g(n, k)$, $\mathbf{1}$, $G(t, k)$, $H(n, z)$, and $e(n)$ in the Banach space $\ell^\infty(S, \mathbb{R})$ (`lp (fun _ : S ↦ ℝ) ⊤`). Conditional probabilities $\mathbb{P}(N_n = k \mid X_0 = i)$, conditional probability generating functions $\mathbb{E}(z^{N_n} \mid X_0 = i)$, and conditional expectations $\mathbb{E}(N_n \mid X_0 = i)$ are defined on canonical path laws started at $i$ and proved equal to conditional probability measures `P[|{ω | X 0 ω = i}]` for arbitrary Markov chain realizations `(X_n, n ≥ 0)` with positive initial mass at $i$.
- **Two-state occupancy distribution**: Section 2 instantiates the general countable-state framework on $S = \{0, 1\}$ (`Fin 2`) with transition matrix $P = \begin{pmatrix} 1 - p & p \\ q & 1 - q \end{pmatrix}$ for $p, q \in (0, 1)$ and target subset $U = \{0\}$, deriving Theorem 1 directly from the generating-function equations of Section 1.

## Section-to-Module Mapping

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 1 (*The general setup*, Eqs. `(1)`–`(5)`) | `Papers.arxiv_2503_17647.GeneralSetup` (`Papers/arxiv_2503_17647/GeneralSetup.lean`) | Positive-time occupancy count $N_n$, conditional occupancy probabilities $g_i(n, k)$, first-step conditioning recurrences, bounded $\ell^\infty(S, \mathbb{R})$ operators $P, A, B$, generating functions $G_i(t, k)$ and $G(t, k)$, Banach-algebra resolvent formula $G(t, k) = [(I - B t)^{-1} A]^k (I - B t)^{-1} \mathbf{1}$ for $\lvert t \rvert < 1$, and $2 \times 2$ block decompositions across $U$ and $U^c$ ($V$, $W$). |
| Section 2 (*The two-state chain*, Theorem 1, Eqs. `(6)`–`(7)`) | `Papers.arxiv_2503_17647.TwoStateChain` (`Papers/arxiv_2503_17647/TwoStateChain.lean`) | Two-state transition matrix and Markov kernel on `Fin 2`, rational generating functions $G(t, 0)$ and $G(t, k)$, negative binomial series and polynomial convolution inversion, state-relabeling and complement symmetries, closed-form occupancy distributions of Theorem 1 ($p + q = 1$ binomial case and general $r = 1 - p - q$ finite sums for $g_0(n, k)$ and $g_1(n, k)$), and concrete numerical benchmarks. |
| Section 3 (*Concluding remarks*, Eq. `(8)`) | `Papers.arxiv_2503_17647.ProbabilityGeneratingFunction` (`Papers/arxiv_2503_17647/ProbabilityGeneratingFunction.lean`) | Conditional probability generating function $H_i(n, z)$ and vector $H(n, z)$, recurrence $H(n, z) = (B + A z) H(n - 1, z)$ and power formula $(B + A z)^n \mathbf{1}$, non-commutativity of $A$ and $B$, differentiation as $z \uparrow 1$ recovering expected occupancy $e(n)$, recurrence $e(n) = P e(n - 1) + A \mathbf{1}$, and finite potential sum $e(n) = (I + P + \dots + P^{n - 1}) A \mathbf{1}$. |
| Umbrella | `Papers.arxiv_2503_17647` (`Papers/arxiv_2503_17647.lean`) | Re-exports all modules of the formalization. |
