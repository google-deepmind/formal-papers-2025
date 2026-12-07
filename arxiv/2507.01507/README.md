# About the Relatively Uniform Completion of a Principal Ideal (`arXiv:2507.01507`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Elmiloud Chil, *About the relatively uniform completion of a principal ideal* (`arXiv:2507.01507`), analyzing the relationship between the relatively uniform completion $(E_x)^{ru}$ of a principal order ideal and the principal order ideal $(E^{ru})_x$ inside the relatively uniform completion of an Archimedean Riesz space $E$.

## Formalization Notes

Source: Elmiloud Chil, *About the relatively uniform completion of a principal ideal*, `arXiv:2507.01507` (`M-h.tex`).

### 1. Reverse Inclusion in Lemma 1 (`M-h.tex:106-113`)

- **Compiled statement**: For every Archimedean Riesz space $E$ and every $0 \neq x \in E$,
  $$(E^{ru})_x = (E_x)^{ru}.$$
- **Formalization note**: Under the canonical injective Riesz homomorphism $\Phi_x : (E_x)^\delta \to E^\delta$ (`VectorLattice.DedekindCompletion.principalOrderIdealHom x`), the one-sided inclusion
  $$\Phi_x\bigl((E_x)^{ru}\bigr) \subseteq (E^{ru})_x$$
  holds for every Archimedean Riesz space $E$ and $x \in E$ (`VectorLattice.uniformCompletion_principalOrderIdeal_subset` in [RelativelyUniform.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/VectorLattice/RelativelyUniform.lean)). However, the reverse inclusion $(E^{ru})_x \subseteq \Phi_x((E_x)^{ru})$ does not hold in general: the space $E = \mathrm{PL}[0, 1]$ and $x = u$ ($u(t) = t$) from Example 2 of `arXiv:2507.01507` provide an explicit counterexample (`Papers.arxiv_2507_01507.not_forall_archimedean_uniformCompletion_principalOrderIdeal_eq` in [ErrataCounterexample.lean](Papers/arxiv_2507_01507/ErrataCounterexample.lean)).

### 2. Strict Inclusion $(E_u)^{ru} \subsetneq (E^{ru})_u$ in Example 2 (`M-h.tex:117-126`)

- **Compiled statement**: For the Archimedean Riesz space $E = \mathrm{PL}[0, 1]$ of continuous piecewise linear functions on $[0, 1]$ and $u(t) = t$, $(E_u)^{ru} = (E^{ru})_u$ (where $E^{ru} \simeq C([0, 1], \mathbb{R})$).
- **Formalization note**: While $E^{ru} \simeq C([0, 1], \mathbb{R})$ (`uniformCompletionPiecewiseLinearEquiv`) and $(E^{ru})_u \simeq (C([0, 1], \mathbb{R}))_u$ (`principalOrderIdealUniformCompletionEquiv`), the inclusion of $(E_u)^{ru}$ into $(E^{ru})_u$ is strict:
  - Define $f \in C([0, 1], \mathbb{R})$ by $f(t) = t \sin(1/t)$ for $t \in (0, 1]$ and $f(0) = 0$. Since $|f(t)| \le t = u(t)$ for all $t \in [0, 1]$, $f$ belongs to $(C([0, 1], \mathbb{R}))_u \simeq (E^{ru})_u$.
  - Every $q \in E_u$ vanishes at $0$ and is linear on some initial interval $[0, t_1]$ ($t_1 > 0$), so $q(t) = a_0 t$ on $[0, t_1]$. Evaluating at points $t^{(1)} = (2\pi k + \pi/2)^{-1}$ and $t^{(2)} = (2\pi k + 3\pi/2)^{-1}$ inside $(0, t_1)$ shows that no $q \in E_u$ satisfies $|q(t) - f(t)| \le \frac{1}{2} t$ for all $t \in [0, 1]$ (`exists_principalOrderIdeal_idContUnit_not_idUnit_approx` in [PiecewiseLinearApprox.lean](Papers/arxiv_2507_01507/PiecewiseLinearApprox.lean)).
  - Because $u$ is a strong order unit of $(E_u)^\delta$, every element of $(E_u)^{ru}$ is a $u$-uniform limit of elements of $E_u$, so $f$ corresponds to an element of $(E^{ru})_u \setminus \Phi_u((E_u)^{ru})$ (`not_mem_range_principalOrderIdealHom_uniformCompletion`, `uniformCompletion_principalOrderIdeal_idUnit_ssubset`, and `not_exists_rieszEquiv_uniformCompletion_idUnit_comm` in [ErrataCounterexample.lean](Papers/arxiv_2507_01507/ErrataCounterexample.lean)).

### 3. Supremum-Norm vs. $u$-Uniform Convergence in $(E^\delta)_u$ (`M-h.tex:130-143`)

- **Compiled proof step**: The proof of Example 2 identifies relatively uniform convergence in $(E^\delta)_u$ with supremum-norm uniform convergence on $[0, 1]$, and deduces from uniform convergence of $q_n = p_n - p_n(0) \in E_u$ to $f$ on $[0, 1]$ that $f \in (E_u)^{ru}$.
- **Formalization note**: Since $u(t) = t$ is a strong order unit of $(E^\delta)_u$ (and of $(C([0, 1], \mathbb{R}))_u$), relatively uniform convergence in $(E^\delta)_u$ is $u$-uniform convergence ($|g_n(t) - g(t)| \le \varepsilon t$), which is strictly stronger than uniform convergence on $[0, 1]$ ($|g_n(t) - g(t)| \le \varepsilon$). Choosing $q_n \in E_u$ converging uniformly on $[0, 1]$ to $f(t) = t \sin(1/t)$ via `exists_piecewiseLinear_idUnit_uniform_approx` yields a sequence in $E_u$ that converges uniformly on $[0, 1]$ to $f \in (C([0, 1], \mathbb{R}))_u$ yet fails to converge relatively uniformly in $(C([0, 1], \mathbb{R}))_u$ (`exists_uniform_convergent_not_relUniformlyConvergent_in_principalOrderIdeal` in [ErrataCounterexample.lean](Papers/arxiv_2507_01507/ErrataCounterexample.lean)).
- **Valid sufficiency criterion**: When $f \in C([0, 1], \mathbb{R})$ satisfies $f(0) = 0$ and $\lim_{t \to 0^+} f(t)/t$ exists, the right-hand difference quotient extends continuously to $[0, 1]$, so $f$ can be approximated $u$-uniformly by elements of $E_u$ (`exists_piecewiseLinear_idUnit_approx`) and its image does belong to $\Phi_u((E_u)^{ru})$ (`mem_range_principalOrderIdealHom_uniformCompletion_of_tendsto_div` in [UniformCompletionExample.lean](Papers/arxiv_2507_01507/UniformCompletionExample.lean)).

## Source & Attribution

- **Title**: *About the relatively uniform completion of a principal ideal*
- **Author(s)**: Elmiloud Chil
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2507.01507 (`arXiv:2507.01507v1`); arXiv math.FA (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **General Riesz-space foundations (`PaperLib/Algebra/VectorLattice/RelativelyUniform.lean`)**: formalizes relatively uniform convergence (`VectorLattice.IsRelUniformlyConvergent`), equivalence of uniqueness of relatively uniform limits with the Archimedean property, relatively uniformly closed subsets and closures, relative uniform completeness of Dedekind complete spaces, construction and universal minimality/uniqueness of the relatively uniform completion `VectorLattice.uniformCompletion E` inside `VectorLattice.DedekindCompletion E`, and the unconditional one-sided principal-ideal inclusion $(E_x)^{ru} \subseteq (E^{ru})_x$ (`VectorLattice.uniformCompletion_principalOrderIdeal_subset`).
- **Piecewise linear function space and uniform completion (`Papers/arxiv_2507_01507/`)**: formalizes the Archimedean Riesz space `PiecewiseLinearUnit` of continuous piecewise linear functions on $[0, 1]$, the coordinate element `idUnit` ($u(t) = t$), Riesz isomorphisms $E^{ru} \simeq C([0, 1], \mathbb{R})$ (`uniformCompletionPiecewiseLinearEquiv`) and $(E^{ru})_u \simeq (C([0, 1], \mathbb{R}))_u$ (`principalOrderIdealUniformCompletionEquiv`), a right-derivative sufficiency criterion for membership in $(E_u)^{ru}$ (`mem_range_principalOrderIdealHom_uniformCompletion_of_tendsto_div`), and formal counterexamples (`ErrataCounterexample.lean`) showing that $(E_u)^{ru} \subsetneq (E^{ru})_u$ via $f(t) = t \sin(1/t)$ (documented in `## Formalization Notes`).

## Module Map

- [Papers/arxiv_2507_01507.lean](Papers/arxiv_2507_01507/): top-level umbrella module re-exporting all submodules below.
- [Papers/arxiv_2507_01507/PiecewiseLinear.lean](Papers/arxiv_2507_01507/PiecewiseLinear.lean): unit interval `[0, 1]`, piecewise linear continuous functions `PiecewiseLinearUnit`, coordinate element `idUnit`, and majorizing / order-dense properties inside `C(UnitInterval, ℝ)`.
- [Papers/arxiv_2507_01507/PiecewiseLinearApprox.lean](Papers/arxiv_2507_01507/PiecewiseLinearApprox.lean): uniform hat-function approximation on `[0, 1]`, characterization of `VectorLattice.principalOrderIdeal idUnit`, $u$-uniform approximation when $f(t)/t$ has a right-hand limit at $0$, and non-approximability of $t \mapsto t \sin(1/t)$.
- [Papers/arxiv_2507_01507/UniformCompletionExample.lean](Papers/arxiv_2507_01507/UniformCompletionExample.lean): relative uniform completeness of `C(UnitInterval, ℝ)`, canonical embedding into `VectorLattice.DedekindCompletion PiecewiseLinearUnit`, Riesz isomorphisms for $E^{ru}$ and $(E^{ru})_u$, and the positive inclusion criterion for $(E_u)^{ru}$.
- [Papers/arxiv_2507_01507/ErrataCounterexample.lean](Papers/arxiv_2507_01507/ErrataCounterexample.lean): formal counterexamples disproving the reverse inclusion in Lemma 1 and Example 2 of `arXiv:2507.01507`, plus the non-equivalence of supremum-norm uniform convergence and relatively uniform convergence in $(C([0, 1], \mathbb{R}))_u$.
- [PaperLib/Algebra/VectorLattice/RelativelyUniform.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/VectorLattice/RelativelyUniform.lean): reusable theory of relatively uniform convergence, closures, completions, and principal-ideal inclusions in Archimedean real vector lattices.
- `## Formalization Notes`: detailed statement discrepancies and formalization notes for `arXiv:2507.01507`.
