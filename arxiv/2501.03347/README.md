# A Study on $\mathscr{F}$-Simultaneous Approximative $\tau$-Compactness Property in Banach Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Syamantak Das and Tanmoy Paul, *"A study on $\mathscr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces"* (`arXiv:2501.03347v1`, submitted 2025-01-06, DOI `10.1134/S1234567826010015`).

## Formalization Notes

All references below follow the compiled numbering of Syamantak Das and Tanmoy Paul, *"A study on $\mathscr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces"* (`arXiv:2501.03347v1`, `main.tex`, where `Notation` blocks are unnumbered).

### 1. Theorem 3.3 (Section 3, `main.tex`, lines 357–373)

#### Statement and Discrepancy

Theorem 3.3 states that for a Banach space $X$, the following are equivalent:
- `(a)` $X$ is Fréchet smooth;
- `(b)` for any $w^*$-closed convex subset $V$ of $X^*$, $(X^*, V, \mathcal{F}(X^*))$ has $\mathscr{F}_{msn}$-SACP and for all $F \in \mathcal{F}(X^*)$ and monotone smooth norm $\gamma : \mathbb{R}^N \to \mathbb{R}_{\ge 0}$ with $\mathrm{card}(F) = N$, $\mathrm{Cent}_V^\gamma(F)$ is singleton;
- `(c)` every $w^*$-closed convex subset of $X^*$ is approximatively compact and Chebyshev in $X^*$.

Two adjustments are required for the three-way equivalence to hold:
1. **Reflexivity of $X$**: In the proof of `(a) ⇒ (c)` (`main.tex`, line 366), separating the norm-open unit ball of $X^*$ from a weak-$*$ closed convex set $V$ with $d(0, V) = 1$ via Megginson Theorem 2.2.26 produces a bidual functional $x^{**} \in S_{X^{**}}$ (not necessarily $x \in S_X$ unless $X$ is reflexive). Without reflexivity (for example, $c_0$ equipped with an equivalent Fréchet smooth norm), a non-norm-attaining functional $x^{**} \in S_{X^{**}} \setminus \iota_X(X)$ defines a norm-closed (not $w^*$-closed) convex hyperplane $\{f \in X^* : x^{**}(f) = 1\}$ at distance $1$ from $0$ with empty metric projection, illustrating why the norm-separation step in `(a) ⇒ (c)` requires reflexivity to produce a functional in $S_X$.
2. **Dual norms $\gamma^\circ$ rather than primal norms $\gamma \in \mathscr{F}_{msn}$ in `(b)`**: As written, `(b)` asks for $\mathrm{Cent}_V^\gamma(F)$ to be a singleton for every monotone smooth norm $\gamma$ on $\mathbb{R}^N$. However, smoothness of $\gamma$ does not imply strict convexity of $\gamma$: a monotone smooth norm $\gamma$ on $\mathbb{R}^2$ can have a flat segment on its unit sphere, yielding a non-singleton $\mathrm{Cent}_{X^*}^\gamma(F)$ even for $X = \mathbb{R}$ and $V = X^*$. In the proof (`main.tex`, line 372), the authors pass to $\Delta_{\gamma^\circ}(V, N) \subseteq \ell_{\gamma^\circ}^N(X^*)$, which corresponds to the dual norm $\gamma^\circ$ (which is strictly convex whenever $\gamma$ is smooth on $\mathbb{R}^N$).

#### Counterexamples

1. **Non-singleton $\mathrm{Cent}_{X^*}^\gamma(F)$ for $\gamma \in \mathscr{F}_{msn}$**: Take $X = \mathbb{R}$ (so $X^* = \mathrm{StrongDual}\ \mathbb{R}\ \mathbb{R}$ is Fréchet smooth and reflexive) and $V = X^*$. Define the monotone strictly convex norm $\gamma_0(y_0, y_1) = \sqrt{y_0^2 + y_1^2} + 2 \max(|y_0|, |y_1|)$ on $\mathbb{R}^2$, and let $\gamma = \gamma_0^\circ$ be its dual norm. Since $\gamma_0$ is strictly convex on $\mathbb{R}^2$, $\gamma$ is a monotone smooth norm on $\mathbb{R}^2$. For the two-point subset $F = \{f_0, f_1\} \subseteq X^*$ defined by $f_0(1) = 0$ and $f_1(1) = 2 + \sqrt{2}$, every $g \in X^*$ with $0 \le g(1) \le 2 + \sqrt{2}$ satisfies $\gamma(\|g - f_0\|, \|g - f_1\|) = 1 = \mathrm{rad}_{X^*}^\gamma(F)$, so $\mathrm{Cent}_{X^*}^\gamma(F)$ is a non-degenerate closed interval rather than a singleton.
   - Formalized counterexample: `Papers.arxiv_2501_03347.exists_monotoneSmoothRnNorm_not_singleton_restrictedCent_dual` in [`Papers/arxiv_2501_03347/ErrataCounterexamples.lean`](Papers/arxiv_2501_03347/ErrataCounterexamples.lean).
2. **Norm-closed (not $w^*$-closed) bidual separation hyperplane without reflexivity**: In any non-reflexive real Banach space $X$, a non-norm-attaining functional $\Phi \in S_{X^{**}} \setminus \iota_X(X)$ yields a nonempty **norm-closed** (not $w^*$-closed, since $\Phi \notin \iota_X(X)$ is not weak-$*$ continuous) convex hyperplane $V = \{f \in X^* : \Phi(f) = 1\}$ with $d(0, V) = 1$ and $P_V(0) = \emptyset$. This witnesses the separation-step obstruction in `(a) ⇒ (c)` when $X$ is not reflexive (rather than directly providing a $w^*$-closed counterexample to `(c)`).
   - Formalized lemma and concrete $c_0(\mathbb{N}, \mathbb{R})$ witness: `Papers.arxiv_2501_03347.exists_norm_closed_convex_not_chebyshev_of_not_surjective_inclusionInDoubleDual` and `Papers.arxiv_2501_03347.exists_norm_closed_convex_not_chebyshev_zeroAtInfty` in [`Papers/arxiv_2501_03347/ErrataCounterexamples.lean`](Papers/arxiv_2501_03347/ErrataCounterexamples.lean).

#### Amended Statement

Replacing primal monotone smooth norms $\gamma$ in `(b)` with dual norms $\gamma^\circ = \mathrm{dualRnNorm}\ \gamma$ for monotone smooth norms $\gamma$, the implications `(b) → (c)` (`isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual`), `(c) → (a)` (`isFrechetSmooth_of_wstar_chebyshev`), and `(b) → (a)` (`isFrechetSmooth_of_hasTauFSACP_dual`) hold without reflexivity. Assuming $X$ is a reflexive Banach space (`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`), the full three-way equivalence `(a) ↔ (b) ↔ (c)` holds.

- Formalized theorems: `Papers.arxiv_2501_03347.isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual`, `Papers.arxiv_2501_03347.isFrechetSmooth_of_wstar_chebyshev`, `Papers.arxiv_2501_03347.isFrechetSmooth_of_hasTauFSACP_dual`, and `Papers.arxiv_2501_03347.isFrechetSmooth_tfae` in [`Papers/arxiv_2501_03347/SmoothnessRotundity.lean`](Papers/arxiv_2501_03347/SmoothnessRotundity.lean).

### 2. Proposition 3.4 (Section 3, `main.tex`, lines 374–384)

#### Statement and Discrepancy

Proposition 3.4 states:

> For an $N \in \mathbb{N}$ and monotone norm $\gamma : \mathbb{R}^N \to \mathbb{R}_{\ge 0}$, if $(f_1, \dots, f_N) \in NA(\ell_\gamma^N(X))$, then $\frac{f_i}{\|f_i\|} \in NA(X)$ for all $i = 1, \dots, N$ such that $f_i \neq 0$.

In the proof, an attaining unit vector $(x_1, \dots, x_N) \in S_{\ell_\gamma^N(X)}$ is chosen with $\sum_{i=1}^N f_i(x_i) = 1$, and the argument concludes that $f_i(x_i / \|x_i\|) = \|f_i\|$ whenever $f_i \neq 0$. When $\gamma$ is not smooth (for instance, $\gamma(u_1, u_2) = |u_1| + |u_2|$ on $\mathbb{R}^2$), an attaining unit vector $(x_1, \dots, x_N)$ can satisfy $x_i = 0$ at a coordinate where $f_i \neq 0$, in which case $x_i / \|x_i\|$ is undefined and $f_i / \|f_i\|$ need not belong to $NA(X)$.

#### Counterexample

Take any real normed space $X$ admitting $f_0 \in NA(X)$ and $f_1 \in S_{X^*} \setminus NA(X)$ (such as $X = c_0(\mathbb{N}, \mathbb{R})$ with $f_0(u) = u_0$ and $f_1(u) = \sum_{n=0}^\infty 2^{-(n+1)} u_n$, or any non-reflexive Banach space by James's theorem), and equip $\mathbb{R}^2$ with the monotone norm $\gamma(u_0, u_1) = |u_0| + |u_1|$, whose dual norm is $\gamma^\circ(y_0, y_1) = \max(|y_0|, |y_1|)$. If $x_0 \in S_X$ satisfies $f_0(x_0) = 1$, then $x = (x_0, 0)$ satisfies $\|(x_0, 0)\|_{\ell_\gamma^2(X)} = 1$, $f = (f_0, f_1)$ satisfies $\|(f_0, f_1)\|_{\ell_{\gamma^\circ}^2(X^*)} = 1$, and $f(x) = f_0(x_0) + f_1(0) = 1$, so $f \in NA(\ell_\gamma^2(X))$ with $f_1 \neq 0$, yet $\|f_1\|^{-1} f_1 = f_1 \notin NA(X)$.

- Formalized counterexample and unconditional $c_0(\mathbb{N}, \mathbb{R})$ witness: `Papers.arxiv_2501_03347.not_normAttainingDuals_coord_of_nonSmooth` in [`Papers/arxiv_2501_03347/RotundityLEmbedded.lean`](Papers/arxiv_2501_03347/RotundityLEmbedded.lean) and `Papers.arxiv_2501_03347.exists_not_normAttainingDuals_coord_of_nonSmooth_c0` in [`Papers/arxiv_2501_03347/ErrataCounterexamples.lean`](Papers/arxiv_2501_03347/ErrataCounterexamples.lean).

#### Amended Statements

1. **General monotone norm $\gamma$ with nonvanishing attaining coordinate ($x_i \neq 0$)**: if $f = (f_0, \dots, f_{N-1}) \in S_{\ell_{\gamma^\circ}^N(X^*)}$ attains its norm at $x = (x_0, \dots, x_{N-1}) \in S_{\ell_\gamma^N(X)}$ and both $f_i \neq 0$ and $x_i \neq 0$, then $\|f_i\|^{-1} f_i \in NA(X)$ (attained at $\|x_i\|^{-1} x_i$).
   - Formalized theorem: `Papers.arxiv_2501_03347.normAttainingDuals_coord_of_gammaDualPair_attained` in [`Papers/arxiv_2501_03347/RotundityLEmbedded.lean`](Papers/arxiv_2501_03347/RotundityLEmbedded.lean).
2. **Smooth monotone norm $\gamma$**: when $\gamma$ is additionally smooth on its unit sphere, $f_i \neq 0$ alone implies $\|f_i\|^{-1} f_i \in NA(X)$.
   - Formalized theorem: `Papers.arxiv_2501_03347.normAttainingDuals_coord_of_gammaDualPair_of_isSmoothRnNorm` in [`Papers/arxiv_2501_03347/RotundityLEmbedded.lean`](Papers/arxiv_2501_03347/RotundityLEmbedded.lean).

### 3. Theorem 3.6 (Section 3, `main.tex`, lines 418–432)

#### Statement and Discrepancy

Theorem 3.6 states that for a Banach space $X$, the following are equivalent:
- `(a)` $X$ is $\tau$-ALUR;
- `(b)` for every $V \in \mathcal{CC}(X)$ such that $(X, V, \mathcal{F}(X))$ has $\mathscr{F}_{scmn}$-rcp, $(X, V, \mathcal{F}(X))$ has $\tau$-$\mathscr{F}_{scmn}$-SACP and for every $F \in \mathcal{F}(X)$ and strictly convex monotone norm $\gamma : \mathbb{R}^N \to \mathbb{R}_{\ge 0}$ with $\mathrm{card}(F) = N$, $\mathrm{Cent}_V^\gamma(F)$ is singleton;
- `(c)` every proximinal closed convex subset of $X$ is approximatively compact and Chebyshev in $X$.

Two points require adjustment in Theorem 3.6:
1. **Missing $\tau$- prefix in `(c)` (`main.tex`, line 423)**: `(c)` prints "approximatively compact" instead of "approximatively $\tau$-compact"; when $\tau$ is the weak topology, the proof explicitly cites Bandyopadhyay–Li–Lin–Narayana (2008, Theorem 2.11) for approximative $\tau$-compactness, which is formalised verbatim in `bandyopadhyayLiLinNarayanaThm211` and `isTauALUR_tfae_of_reflexive`.
2. **Reflexivity for `(b) → (c)`**: while `(a) ↔ (c)` and `(a) → (b)` hold in arbitrary Banach spaces, the implication `(b) → (c)` for an arbitrary proximinal $V \in \mathcal{CC}(X)$ uses that $(X, V, \mathcal{F}(X))$ satisfies $\mathscr{F}_{scmn}$-rcp (which in a non-reflexive $\tau$-ALUR space can fail even for $V = X$, by Veselý 1997, Theorem 2.4). Assuming $X$ is reflexive guarantees that every $V \in \mathcal{CC}(X)$ has $\mathscr{F}_{scmn}$-rcp (by Theorem 2.3), restoring the full three-way equivalence `(a) ↔ (b) ↔ (c)`.

#### Counterexample

In any normed space $X$ admitting a nonempty finite subset $F$ and strictly convex monotone norm $\gamma$ with $\mathrm{Cent}_X^\gamma(F) = \emptyset$ (as constructed in any non-reflexive Banach space by Veselý 1997, Theorem 2.4), the whole space $V = X$ belongs to $\mathcal{CC}(X)$ and is proximinal in $X$, yet $(X, X, \mathcal{F}(X))$ fails $\mathscr{F}_{scmn}$-rcp.

- Formalized counterexample and unconditional `VeselyRenormedC0` witness: `Papers.arxiv_2501_03347.exists_proximinal_not_hasRestrictedFCenterProp_scmn_of_empty_restrictedCent` and `Papers.arxiv_2501_03347.exists_proximinal_not_hasRestrictedFCenterProp_scmn_veselyRenormedC0` in [`Papers/arxiv_2501_03347/ErrataCounterexamples.lean`](Papers/arxiv_2501_03347/ErrataCounterexamples.lean).

#### Amended Statement

- Formalized theorems: `Papers.arxiv_2501_03347.isTauALUR_imp_hasTauFSACP_scmn` (`(a) → (b)` without reflexivity), `Papers.arxiv_2501_03347.isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_scmn` (`(b) → (c)` on any set satisfying $\mathscr{F}_{scmn}$-rcp), `Papers.arxiv_2501_03347.bandyopadhyayLiLinNarayanaThm211` (`(a) ↔ (c)` without reflexivity), and `Papers.arxiv_2501_03347.isTauALUR_tfae_of_reflexive` (full three-way equivalence under reflexivity) in [`Papers/arxiv_2501_03347/RotundityLEmbedded.lean`](Papers/arxiv_2501_03347/RotundityLEmbedded.lean).

### 4. Theorem 3.7 (Section 3, `main.tex`, lines 434–441)

#### Statement and Discrepancy

Definition 1.3(d) defines weighted-$\tau$-SACP for arbitrary bounded weights $\rho \in \ell_\infty^+(F)$, which permits the identically zero weight $\rho \equiv 0$, whereas the proof of Theorem 3.7 begins by taking positive weights $\rho = (\rho_1, \dots, \rho_N)$. When $\rho \equiv 0$, $r_\rho(v, F) = 0 = \mathrm{rad}_V^\rho(F)$ for every $v \in V$, so every sequence in $V$ is minimizing and weighted-$\tau$-SACP fails whenever $V$ is not $\tau$-compact (for example, $V = X = \mathbb{R}$ with $v_n = n$).

#### Amended Statement

Requiring a nontrivial weight (`∃ t : F, 0 < ρ t`, which is strictly weaker than requiring all coordinates of $\rho$ to be positive) rules out the degenerate $\rho \equiv 0$ case and suffices for Theorem 3.7. `Papers.arxiv_2501_03347.HasWeightedTauSACP` in [`Papers/arxiv_2501_03347/Defs.lean`](Papers/arxiv_2501_03347/Defs.lean) incorporates `∃ t : F, 0 < ρ t`, and `Papers.arxiv_2501_03347.hasWeightedTauSACP_of_isTauCLUR` in [`Papers/arxiv_2501_03347/RotundityLEmbedded.lean`](Papers/arxiv_2501_03347/RotundityLEmbedded.lean) proves `HasWeightedTauSACP` directly.

### 5. Ordered $N$-Tuple Representation (Proposition 4.3 and Theorem 4.5, Section 4, `main.tex`)

In Section 4 of `main.tex`, both the function $f : \mathbb{R}_{\ge 0}^N \to \mathbb{R}_{\ge 0}$ (not assumed symmetric in its coordinates) and the metric $d(F_1, F_2) = \max_{1 \le i \le N} \|x_i - x_i'\|$ on $\mathcal{F}_N(X)$ implicitly depend on a chosen ordering of the $N$ points $x_1, \dots, x_N$. In [`Papers/arxiv_2501_03347/Continuity.lean`](Papers/arxiv_2501_03347/Continuity.lean), we make this ordering explicit by representing elements of $\mathcal{F}_N(X)$ for $N > 0$ as ordered $N$-tuples `Fin N → X` equipped with the standard $\ell_\infty$ product metric `dist F₁ F₂ = sup_i ‖F₁ i - F₂ i‖`, formalizing Proposition 4.3 as `Papers.arxiv_2501_03347.lipschitzOn_bounded_tupleRestrictedRad` and Theorem 4.5 as `Papers.arxiv_2501_03347.isSetValuedUpperSemicontinuous_tupleRestrictedCent`.

### 6. Benign Explicit Domain Hypotheses and Conventions

- **Nonemptiness of $V$ (`V.Nonempty`) and diameter boundedness**: Theorems 2.2 (`hasTauFSACP_iff_hasTauFPropertyP1_and_isCompactTau_restrictedCent`), 3.3 (`isFrechetSmooth_tfae` and its unconditional implications), and 3.10 (`tendsto_of_tendsto_genRadius_iff_forall_diam_lt`) assume `V.Nonempty` explicitly, avoiding Mathlib's totalized real `sInf ∅ = 0` convention for $\mathrm{rad}_V^f(F)$ (when $V = \emptyset$, $\mathrm{rad}_\emptyset^f(F) = 0$ even though $\mathrm{Cent}_\emptyset^f(F) = \delta\text{-}\mathrm{Cent}_\emptyset^f(F) = \emptyset$). Likewise, `approxRestrictedCent_nonempty` (`Defs.lean`) explicitly guards nonnegativity (`∀ φ, 0 ≤ f φ`) so that $\mathrm{rad}_V^f(F)$ is bounded below, and Theorem 3.10 (`tendsto_of_tendsto_genRadius_iff_forall_diam_lt`) conjoins `IsBounded (approxRestrictedCent δ V f hF)` to `Metric.diam (approxRestrictedCent δ V f hF) < ε` to guard Mathlib's totalized `Metric.diam S = 0` convention on unbounded sets.
- **$\sigma$-finite restriction in Corollary 3.9 (`SigmaFinite (μ.trim hm)`)**: `hasTauFSACP_weak_lpMeas_one` assumes `[SigmaFinite (μ.trim hm)]`, which is the standard Mathlib hypothesis required for the conditional expectation operator `MeasureTheory.condExpL1CLM` on $L^1(\Sigma, X)$ to be well-defined onto $L^1(\Sigma', X)$.
- **Sequential Namioka–Phelps property (`HasNamiokaPhelps`)**: `HasNamiokaPhelps` (`Defs.lean`) is formulated sequentially (weak-$*$ and norm sequential convergence coincide on $S_{X^*}$). Under the separability hypothesis of Theorem 2.9 (`TopologicalSpace.SeparableSpace X` in `hasTauFSACP_norm_strongDual_of_separable_of_hasNamiokaPhelps`), the weak-$*$ topology on bounded subsets of $X^*$ is metrizable, so sequential and topological Namioka–Phelps coincide.

### 7. Minor Typographical Notes

- **Example 2.1 (Section 2, line 227)**: the text writes "a three-point set $F \subseteq X$" before $X = Y' \oplus_{\ell_1} \mathbb{R}$ is introduced; as the subsequent sentence indicates, $F$ is a three-point subset of $Y$ (identified with $Y' \times \{0\} \subseteq X$).
- **Theorem 2.2 (Section 2, line 238)**: in the proof of the converse, "converging to some $w \in W$" is a typographical slip for $w \in \mathrm{Cent}_V^f(F)$.
- **Theorem 3.8 (Section 3, line 444)**: the statement prints $\mathscr{F}_{wcmc}$ instead of $\mathscr{F}_{cwmc}$ (convex, weakly strictly monotone, coercive); the proof explicitly invokes convexity via Veselý (1997, Proposition 1.4(iv)) for the weak-$*$ lower semicontinuity of $r_f(\cdot, F)$ on $X^{**}$, matching Corollary 3.9 immediately below it.

## Source & Attribution

- **Title**: A study on $\mathscr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces
- **Authors**: Syamantak Das, Tanmoy Paul
- **Source**: [arXiv:2501.03347v1](https://arxiv.org/abs/2501.03347v1) (`arXiv:2501.03347v1`, DOI: [10.1134/S1234567826010015](https://doi.org/10.1134/S1234567826010015))
- **Copyright**: Copyright © 2025 the author(s), retained under the Creative Commons license.
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer**: This adapted work is provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 license.
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2501_03347/` and this documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, lemmas, propositions, theorems, corollaries, examples, and remarks into Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors is implied.

## Scope

All declarations in `Papers/arxiv_2501_03347/` live in `namespace Papers.arxiv_2501_03347` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

All theorems in the paper are proved directly from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms:
- **Corollary 2.5**: weak compactness of Bochner $L_p(\Sigma, C)$ for weakly compact convex $C \subseteq X$ ($1 \le p < \infty$, finite measure $\mu$) is proved unconditionally via Simons's inequality, James's theorem, and Effros measurable selection (`isCompactTau_weak_bochnerLpSubset` in [`Papers/arxiv_2501_03347/BochnerCompactness.lean`](Papers/arxiv_2501_03347/BochnerCompactness.lean)), yielding unconditional Corollary 2.5 (`hasTauFSACP_weak_bochnerLpSubset_of_isCompactTau` in [`Papers/arxiv_2501_03347/Characterizations.lean`](Papers/arxiv_2501_03347/Characterizations.lean)).
- **Example 2.1, `IsLEmbedded`, and `HasNamiokaPhelps`**: [`Papers/arxiv_2501_03347/ClassicalInstances.lean`](Papers/arxiv_2501_03347/ClassicalInstances.lean) constructs an explicit renormed non-reflexive space `VeselyRenormedC0` realizing Example 2.1 unconditionally (`not_hasTauFSACP_veselyRenormedC0_l1ProdSlice`), proves classical producer theorems and $\ell^1(\iota)$ / $L^1(\mathbb{N})$ witnesses for `IsLEmbedded` (instantiating Theorem 3.8 and Corollary 3.9), and proves finite-dimensional, reflexive Kadec–Klee-dual, and $c_0(\mathbb{N}, \mathbb{R})$ producer theorems for `HasNamiokaPhelps` (instantiating Theorem 2.9).
- **Theorem 3.3, Proposition 3.4, Theorem 3.6, and Theorem 3.7**: the amended statements (`isFrechetSmooth_tfae` with reflexivity and dual norms $\gamma^\circ$ plus unconditional `isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual`, `isFrechetSmooth_of_wstar_chebyshev`, and `isFrechetSmooth_of_hasTauFSACP_dual`; `normAttainingDuals_coord_of_gammaDualPair_attained` / `normAttainingDuals_coord_of_gammaDualPair_of_isSmoothRnNorm`; `isTauALUR_tfae_of_reflexive` with reflexivity for `(b) → (c)`; and `hasWeightedTauSACP_of_isTauCLUR` using `HasWeightedTauSACP` with nontrivial weights `∃ t : F, 0 < ρ t`) are proved under standard Lean axioms alongside compiling counterexamples in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Reference | Description | Module & Main Declarations |
| --- | --- | --- |
| Section 1.1, Defs. 1.1–1.7, unnumbered Notations | Norm/weak topology modes (`\tau`), $\ell_\infty^+(F)$, $\mathscr{F}_{cm}/\mathscr{F}_{cwm}/\mathscr{F}_{cmc}/\mathscr{F}_{cwmc}$, $r_f$, $\mathrm{rad}_V^f$, $\mathrm{Cent}_V^f$, $\delta\text{-}\mathrm{Cent}_V^f$, $\tau$-$\mathscr{F}$-SACP, weighted-$\tau$-SACP, $\tau$-CLUR, $\tau$-ALUR, Namioka–Phelps, Fréchet smoothness, Šmulian's theorem | [`Papers/arxiv_2501_03347/Defs.lean`](Papers/arxiv_2501_03347/Defs.lean): `TopologyMode`, `BoundedNonnegFn`, `familyCm`, `familyCwm`, `familyCmc`, `familyCwmc`, `genRadius`, `restrictedRad`, `restrictedCent`, `HasTauFPropertyP1`, `HasTauFSACP`, `HasWeightedTauSACP`, `IsTauCLUR`, `IsTauALUR`, `HasNamiokaPhelps`, `IsFrechetSmooth`, `IsFrechetSmooth.tendsto_dual_of_tendsto_apply_one` |
| Section 2, Ex. 2.1 | $L$-summand $Y' \times \{0\} \subseteq Y' \oplus_{\ell_1} \mathbb{R}$ is approximatively $\tau$-compact yet fails $\tau$-$\mathscr{F}_{cm}$-SACP (with explicit non-reflexive witness `VeselyRenormedC0`) | [`Papers/arxiv_2501_03347/Characterizations.lean`](Papers/arxiv_2501_03347/Characterizations.lean), [`Papers/arxiv_2501_03347/ClassicalInstances.lean`](Papers/arxiv_2501_03347/ClassicalInstances.lean): `isLProjection_l1ProdFstProj`, `isApproxTauCompact_l1ProdSlice`, `not_hasTauFSACP_l1ProdSlice_of_empty_restrictedCent`, `VeselyRenormedC0`, `restrictedCent_veselyThreePointSet_eq_empty`, `not_hasTauFSACP_veselyRenormedC0_l1ProdSlice` |
| Section 2, Thm. 2.2 | Equivalence of $\tau$-$\mathscr{F}_{cm}$-SACP with $\tau$-$\mathscr{F}_{cm}$-property-$(P_1)$ plus $\tau$-compactness of $\mathrm{Cent}_V^f(F)$ | [`Papers/arxiv_2501_03347/Characterizations.lean`](Papers/arxiv_2501_03347/Characterizations.lean): `hasTauFSACP_iff_hasTauFPropertyP1_and_isCompactTau_restrictedCent` |
| Section 2, Thm. 2.3, Cor. 2.4, Cor. 2.5 | Weak-$\mathscr{F}_{cmc}$-SACP for closed convex sets in reflexive spaces, weakly compact sets, and $L_p(\Sigma, C) \subseteq L_p(\Sigma, X)$ via Diestel–Ülger weak compactness | [`Papers/arxiv_2501_03347/JamesWeakCompactness.lean`](Papers/arxiv_2501_03347/JamesWeakCompactness.lean), [`Papers/arxiv_2501_03347/BochnerCompactness.lean`](Papers/arxiv_2501_03347/BochnerCompactness.lean), [`Papers/arxiv_2501_03347/Characterizations.lean`](Papers/arxiv_2501_03347/Characterizations.lean): `isCompactTau_weak_of_forall_strongDual_attains_sup`, `isCompactTau_weak_bochnerLpSubset`, `hasTauFSACP_weak_of_surjective_inclusionInDoubleDual`, `hasTauFSACP_weak_of_isCompactTau_weak`, `hasTauFSACP_weak_bochnerLpSubset_of_isCompactTau` |
| Section 2, Thm. 2.6, Rem. 2.7 | Characterization of reflexive spaces with the Kadec–Klee property via norm-$\mathscr{F}_{cwmc}$-SACP | [`Papers/arxiv_2501_03347/Characterizations.lean`](Papers/arxiv_2501_03347/Characterizations.lean): `surjective_inclusionInDoubleDual_and_hasKadecKlee_iff_hasTauFSACP_norm`, `exists_mem_nonemptyClosedConvexSets_hasTauFSACP_weak_and_not_norm` |
| Section 2, Prop. 2.8, Thm. 2.9 | Kadec–Klee property via weak-to-norm $\mathscr{F}_{cwm}$-SACP; norm-$\mathscr{F}_{cwmc}$-SACP on weak-$*$ closed subspaces of separable duals with Namioka–Phelps (instantiated on $c_0(\mathbb{N}, \mathbb{R})$) | [`Papers/arxiv_2501_03347/Characterizations.lean`](Papers/arxiv_2501_03347/Characterizations.lean), [`Papers/arxiv_2501_03347/ClassicalInstances.lean`](Papers/arxiv_2501_03347/ClassicalInstances.lean): `hasKadecKlee_iff_weak_imp_norm_hasTauFSACP`, `hasTauFSACP_norm_strongDual_of_separable_of_hasNamiokaPhelps`, `hasNamiokaPhelps_of_finiteDimensional`, `hasNamiokaPhelps_of_surjective_inclusionInDoubleDual`, `hasNamiokaPhelps_zeroAtInfty_nat`, `hasTauFSACP_norm_strongDual_zeroAtInfty_nat` |
| Section 3, unnumbered Notations, Thms. 3.1–3.3 | Product spaces $\ell_\gamma^N(X)$, dual $\ell_{\gamma^\circ}^N(X^*)$, diagonal reduction $\Delta_\gamma(V, N)$, Fréchet smoothness of $\ell_\gamma^N(X)$ and characterization via weak-$*$ closed convex sets | [`Papers/arxiv_2501_03347/SmoothnessRotundity.lean`](Papers/arxiv_2501_03347/SmoothnessRotundity.lean): `GammaLp`, `dualRnNorm`, `GammaLp.gammaDualPair`, `hasTauFSACP_gammaFamily_iff`, `isFrechetSmooth_gammaLp`, `isApproxTauCompact_and_isChebyshev_of_hasTauFSACP_dual`, `isFrechetSmooth_of_wstar_chebyshev`, `isFrechetSmooth_of_hasTauFSACP_dual`, `isFrechetSmooth_tfae` |
| Section 3, Prop. 3.4, Thms. 3.5–3.8, Cor. 3.9, Thm. 3.10 | Coordinate norm attainment in $\ell_{\gamma^\circ}^N(X^*)$, $\tau$-ALUR stability and characterization, weighted-$\tau$-SACP for $\tau$-CLUR spaces, weak-$\mathscr{F}_{cwmc}$-SACP for $L$-embedded subspaces and $L_1(\Sigma', X)$ (instantiated on $\ell^1(\mathbb{N})$ and $L^1(\mathbb{N})$), diameter vanishing of $\delta$-centers | [`Papers/arxiv_2501_03347/RotundityLEmbedded.lean`](Papers/arxiv_2501_03347/RotundityLEmbedded.lean), [`Papers/arxiv_2501_03347/ClassicalInstances.lean`](Papers/arxiv_2501_03347/ClassicalInstances.lean): `normAttainingDuals_coord_of_gammaDualPair_attained`, `normAttainingDuals_coord_of_gammaDualPair_of_isSmoothRnNorm`, `isTauALUR_gammaLp`, `bandyopadhyayLiLinNarayanaThm211`, `isTauALUR_tfae_of_reflexive`, `hasWeightedTauSACP_of_isTauCLUR`, `harmandWernerWernerThmIV12`, `hasTauFSACP_weak_of_isLEmbedded`, `hasTauFSACP_weak_lpMeas_one`, `isLEmbedded_lp_one`, `isLEmbedded_Lp_one_count_nat`, `hasTauFSACP_weak_lp_one_evenSubspace`, `hasTauFSACP_weak_lpMeas_one_dyadicPairs`, `tendsto_of_tendsto_genRadius_iff_forall_diam_lt` |
| Section 4, Props. 4.1–4.3, Def. 4.4, Thm. 4.5, Rem. 4.6 | Bounded Lipschitz continuity of $r_f(\cdot, F)$ and $\mathrm{rad}_Y^f$ (ordered $N$-tuples `Fin N → X` for Prop. 4.3 and Thm. 4.5), localization of centers, metric-$\tau$ upper semicontinuity of $\mathrm{Cent}_Y^f$, and 3D counterexample to lower semicontinuity | [`Papers/arxiv_2501_03347/Continuity.lean`](Papers/arxiv_2501_03347/Continuity.lean): `lipschitzOn_bounded_genRadius`, `restrictedRad_eq_sInf_inter_union_closedBall`, `restrictedCent_subset_inter_iInter_closedBall`, `lipschitzOn_bounded_tupleRestrictedRad`, `isSetValuedUpperSemicontinuous_tupleRestrictedCent`, `not_lowerSemicontinuous_dkRestrictedChebyshevCent` |
| Formalization Notes Counterexamples (Thm. 3.3, Prop. 3.4, Thm. 3.6) | Counterexamples for un-dualized $\gamma \in \mathscr{F}_{msn}$ (`X = ℝ`), norm-closed (not $w^*$-closed) non-reflexive separation hyperplanes (`c_0(ℕ)`), non-smooth $\gamma$ coordinate attainment (`c_0(ℕ)`), and proximinal `V = X` failing $\mathscr{F}_{scmn}$-rcp (`VeselyRenormedC0`) | [`Papers/arxiv_2501_03347/ErrataCounterexamples.lean`](Papers/arxiv_2501_03347/ErrataCounterexamples.lean): `exists_monotoneSmoothRnNorm_not_singleton_restrictedCent_dual`, `exists_norm_closed_convex_not_chebyshev_of_not_surjective_inclusionInDoubleDual`, `exists_norm_closed_convex_not_chebyshev_zeroAtInfty`, `exists_not_normAttainingDuals_coord_of_nonSmooth_c0`, `exists_proximinal_not_hasRestrictedFCenterProp_scmn_of_empty_restrictedCent`, `exists_proximinal_not_hasRestrictedFCenterProp_scmn_veselyRenormedC0` |
