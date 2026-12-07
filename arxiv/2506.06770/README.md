# Almost-invariant elements of group actions on $\mathrm{Lip}_0$ spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tomáš Raunig, *"Almost-invariant elements of group actions on $\mathrm{Lip}_0$ spaces"* (`arXiv:2506.06770v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor mathematical discrepancies identified while formalizing Tomáš Raunig, *"Almost-invariant elements of group actions on $\mathrm{Lip}_0$ spaces"*, `arXiv:2506.06770v1` (`clanek.tex`). Both discrepancies are formalized with compiling genuine-carrier counterexamples and adjusted formulations in `Papers/arxiv_2506_06770/Errata.lean` under standard Lean axioms.

### 1. Semigroup (`n ∈ ℕ`) vs. Cyclic Subgroup (`n ∈ ℤ`) Orbits in Theorem `thm:badGroup`

- **Source location**: `clanek.tex` (`arXiv:2506.06770v1`), Theorem `thm:badGroup` hypothesis (i) (line 817, also line 199 in the Introduction, where `x \in X` also appears for `x \in M`) and its proof (line 839).
- **Note**: Hypothesis (i) states that $\{g^n x : n \in \mathbb{N}\}$ is not bi-Lipschitz equivalent to $(\mathbb{Z}, |\cdot|)$ for every $g \in G$ and $x \in M$, and the proof at line 839 deduces: *"From assumption (i) it follows that no cyclic subgroup of $G$ equipped with the pseudometric $d'$ is bi-Lipschitz equivalent to $(\mathbb{Z}, |\cdot|)$."* Because a one-sided forward semigroup orbit $\{g^n x : n \in \mathbb{N}\}$ is one-ended (isometric to $\mathbb{N}$ when $g$ acts with infinite order and discrete orbit) rather than two-ended, hypothesis (i) with $n \in \mathbb{N}$ does not prevent the full cyclic subgroup orbit $\{g^n x : n \in \mathbb{Z}\}$ from being bi-Lipschitz equivalent to $(\mathbb{Z}, |\cdot|)$.
- **Counterexample (`Papers/arxiv_2506_06770/Errata.lean`)**: Let $G = \mathrm{Multiplicative}(\mathbb{Z})$ act on $M = \mathbb{Z}$ ($o = 0$, $d(x, y) = |x - y|$) by translations $g \cdot x = \mathrm{toAdd}(g) + x$.
  - `not_areBiLipschitzEquiv_mulInt_natOrbit_int` proves that for every $g \in G$ and $x \in \mathbb{Z}$, the forward orbit $\{g^n \cdot x : n \in \mathbb{N}\}$ is either a singleton ($g = 1$) or bi-Lipschitz equivalent to $\mathbb{N}$ ($g \neq 1$), hence never bi-Lipschitz equivalent to $(\mathbb{Z}, |\cdot|)$.
  - `mulInt_fundamentalDomain_cond` proves that hypothesis (ii) holds with $D = \{0\}$ and $\alpha = 1$.
  - `mulInt_top_orbit_areBiLipschitzEquiv_int` proves that the cyclic subgroup $H = G$ equipped with the orbit pseudometric $d'(h_1, h_2) = d(h_1 \cdot 0, h_2 \cdot 0)$ is $(1, 1)$-bi-Lipschitz equivalent (isometric) to $(\mathbb{Z}, |\cdot|)$, giving a counterexample to the intermediate deduction at line 839.
- **Formalization**: Replacing $n \in \mathbb{N}$ by the full cyclic subgroup orbit $\{g^n x : n \in \mathbb{Z}\}$ (`not_areBiLipschitzEquiv_zpowers_orbit_of_not_range_int` in `Errata.lean` and `exists_isInvariant_norm_sub_le_of_closure_orbit` in `ContractingOrbits.lean`) makes the deduction at line 839 hold unconditionally.

### 2. Non-Vanishing at the Identity in Section 4

- **Source location**: `clanek.tex` (`arXiv:2506.06770v1`), Section 4 (`\label{sect:quasimorphisms}`, lines 926–938).
- **Note**: The theorem states that if $G$ is equipped with a uniformly discrete bi-invariant metric $d$ and $f : G \to \mathbb{R}$ is Lipschitz, then $f$ is a partial quasimorphism, writing in the proof (line 930): *"Let $A > 0$ be such that for any $g \in G$ we have $A \leq d(g, e)$ and hence also $|f(e)| = \frac{|f(e)|}{A} A \leq \frac{|f(e)|}{A} d(g, e)$."* Because $d(e, e) = 0$, uniform discreteness only yields $A \le d(g, e)$ for $g \neq e$; when $f(e) \neq 0$, evaluating the partial quasimorphism inequality at $g = e$ gives $|f(eh) - f(e) - f(h)| = |f(e)| > 0 = D \min\{d(e, e), d(h, e)\}$ for every $D \ge 0$.
- **Counterexample (`Papers/arxiv_2506_06770/Errata.lean`)**: On $G = \mathrm{WithWordDist}(\mathrm{intSymmetricGenSet})$ (isometric to $(\mathbb{Z}, |\cdot|)$ with separation $A = 1$), the constant function `constOneWordDistInt` ($f(g) = 1$) is globally $0$-Lipschitz (`isLipschitz_constOneWordDistInt`), yet `not_isPartialQuasimorphism_constOneWordDistInt` proves that $f$ is not a partial quasimorphism.
- **Adjusted formulation (`Papers/arxiv_2506_06770/Quasimorphisms.lean`)**: For any Lipschitz $f : G \to \mathbb{R}$ on a uniformly $A$-discrete bi-invariant metric group ($A > 0$), the inequality $|f(gh) - f(g) - f(h)| \le (2 L(f) + |f(e)| / A) \min\{d(g, e), d(h, e)\}$ holds for all $g \neq e$ and $h \neq e$ (`abs_map_mul_sub_le_of_ne_one`), and holds globally for all $g, h \in G$ with constant $2 L(f)$ whenever $f(e) = 0$ (`isPartialQuasimorphismWith_of_isLipschitz`).

## Source & Attribution

- **Title**: *Almost-invariant elements of group actions on Lip$_0$ spaces*
- **Author(s)**: Tomáš Raunig
- **Copyright**: Copyright © 2025 Tomáš Raunig (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.06770 (`arXiv:2506.06770v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For a group $G$ acting by isometries on a pointed metric or pseudometric space $(M, d, o)$, the induced isometric action on the Lipschitz-free space $\mathcal{F}(M)$ dualizes via $\mathcal{F}(M)^* \cong \mathrm{Lip}_0(M)$ to the pointed cocycle action $(g \cdot f)(x) = f(g^{-1} \cdot x) - f(g^{-1} \cdot o)$. This formalization proves all definitions, auxiliary propositions, main approximation theorems, and quasimorphism connections of `arXiv:2506.06770v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with every declaration scoped inside `namespace Papers.arxiv_2506_06770`:

- **Characterizations & Directional Growth (`AlmostInvariant.lean`)**: equivalence between contragredient $(\delta)$-almost-invariance on $\mathcal{F}(M)^*$ and cocycle $(\delta)$-almost-invariance on $\mathrm{Lip}_0(M)$; Lipschitz and finite word-product characterizations of $\delta$-invariance; characterization of $G$-invariance via homomorphisms $G \to \mathbb{R}$; upper, lower, and mean directional growth functionals $c^+_f, c^-_f, c_f$ with oscillation bounds; and ray-supremum formula for the Lipschitz norm of group homomorphisms.
- **Free & Finitely Presented Groups (`FreeAndPresented.lean`)**: canonical invariant approximation $\bar{f}$ on free groups $F_S$ equipped with the word metric satisfying $\|f - \bar{f}\| \le \delta/2$ and optimality $\|f - \bar{f}\| \le \|f - \tilde{f}\|$ over all invariant $\tilde{f}$; sharpness example on $F_{\{1\}} = \mathbb{Z}$; perturbed generator extension; quotient transfer to $F_S / N$; and $O(\delta)$ invariant approximation for arbitrary finitely presented groups equipped with word metrics.
- **Contracting Cyclic Orbits (`ContractingOrbits.lean`)**: norm bound $\|f\| \le \delta$ for cyclic groups and groups whose cyclic subgroups are not bi-Lipschitz equivalent to $(\mathbb{Z}, |\cdot|)$; orbit-cocycle restriction to subgroups; and $(2\alpha + 1)\delta$ invariant approximation for isometric actions whose cyclic orbits are not bi-Lipschitz equivalent to $(\mathbb{Z}, |\cdot|)$ and whose orbit closures (or orbits) admit a bounded-distortion fundamental domain.
- **Partial Quasimorphisms (`Quasimorphisms.lean`)**: equivalence between $\delta$-almost-invariance under left and right translations and $D$-partial quasimorphisms on groups with bi-invariant metrics, and partial quasimorphism bounds for Lipschitz maps on uniformly discrete and conjugation-invariant word-metric groups.
- **Source Discrepancies (`Errata.lean`, `## Formalization Notes`)**: formal counterexamples and adjusted formulations for two minor domain conditions in `arXiv:2506.06770v1`.

## Module Structure

- `Papers/arxiv_2506_06770.lean` — root barrel module importing all formalization components.
- `Papers/arxiv_2506_06770/MetricAndWord.lean` — bi-Lipschitz equivalence, one-ended vs. two-ended non-equivalence, word-metric group geometry, free-group forward orbits, quotient geodesic lifts, and finite-rank kernel approximation.
- `Papers/arxiv_2506_06770/AlmostInvariant.lean` — invariance, $\delta$-almost-invariance, contragredient duality, directional growth $c^+_f, c^-_f, c_f$, and Lipschitz norms of homomorphisms.
- `Papers/arxiv_2506_06770/FreeAndPresented.lean` — free-group optimal approximation, $\mathbb{Z}$ sharpness example, generator perturbation, quotient transfer, and finitely presented groups.
- `Papers/arxiv_2506_06770/ContractingOrbits.lean` — cyclic-group rigidity, orbit-cocycle subgroup restriction, and contracting cyclic-orbit approximation.
- `Papers/arxiv_2506_06770/Quasimorphisms.lean` — partial quasimorphisms and uniformly discrete / word-metric Lipschitz applications.
- `Papers/arxiv_2506_06770/Errata.lean` — genuine-carrier counterexamples and adjusted formulations for the two statement refinements documented in `## Formalization Notes`.
