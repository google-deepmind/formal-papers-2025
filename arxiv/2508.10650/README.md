# Formalization of `arXiv:2508.10650v1`: The Φ-Process and Quantitative Sensory Depletion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Faruk Alpay and Bugra Kilictas, *The Φ-Process: Operator--Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion* (`arXiv:2508.10650v1`, August 2025, `v1` in `manuscript.tex`).

## Verification Scope

- **Axioms**: Every theorem in this formalization is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.
- **Namespace**: All declarations live strictly inside `Papers.arxiv_2508_10650`.
- **Formalization notes & Sharp Statements**: Where literal hypotheses of the preprint admit counterexamples, the formalization provides both compiling counterexamples and amended theorems under sharp hypotheses; see `## Formalization Notes`.
- **Non-Theorematic Sections**: Appendix A of the manuscript provides illustrative Python scripts numerically approximating the finite-dimensional witness (`\label{ex:finite}`, formalized rigorously as `example_finite_witness`) and a stochastic simulation variant; the physiological parameter-mapping table in Section 5 is non-theorematic exposition.

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Faruk Alpay and Bugra Kilictas, *The Φ-Process: Operator--Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion* (`arXiv:2508.10650v1`, August 2025, `v1` in `manuscript.tex`). Every discrepancy below is accompanied by a compiling counterexample and a repaired formalization proved under standard Lean axioms.

### 1. Non-Reflexive Powerset Determinization (`\label{lem:determinize}`(ii))

- **Source location**: Section 2, Lemma `\label{lem:determinize}` (`manuscript.tex:167-181`).
- **Note**: For a general transition map $\Phi : X \to 2^X$, neither the chain inclusion $\{x_0\} \subseteq \widehat{\Phi}(\{x_0\})$ nor the fixed-point claim $\widehat{\Phi}(\bigcup_{n \ge 0} \widehat{\Phi}^n(\{x_0\})) = \bigcup_{n \ge 0} \widehat{\Phi}^n(\{x_0\})$ holds without an extra assumption such as anchoring or reflexivity.
- **Counterexample**: `setLift_nonreflexive_counterexample` in [`Determinization.lean`](Papers/arxiv_2508_10650/Determinization.lean) exhibits $\Phi : \mathrm{Fin}\, 2 \to \mathrm{Set}\, (\mathrm{Fin}\, 2)$ with $\Phi(0) = \{1\}$ and $\Phi(1) = \emptyset$, where $\{0\} \nsubseteq \widehat{\Phi}(\{0\})$ and $\widehat{\Phi}(\{0, 1\}) = \{1\} \neq \{0, 1\}$.
- **Resolution**: Formalized both unconditionally for the anchored lift $S \mapsto \{x_0\} \cup \widehat{\Phi}(S)$ (`iUnion_iterate_anchoredSetLift_eq_closureFixedPoint`) and under reflexivity $\forall x, x \in \Phi(x)$ (`iUnion_iterate_setLift_eq_closureFixedPoint`).

### 2. Logical Contraction Fixed Point

- **Source location**: Section 3, Theorem `\label{thm:logical-contraction}` (`manuscript.tex:240-256`).
- **Note**: Fixed-point existence requires the metric space $X$ to be nonempty (`[Nonempty X]`), and the proof in `manuscript.tex:251-255` invokes nonexpansivity of finite tails $T^{m - n_k}$, which does not follow from Axiom `\label{ax:logical-contraction}`.
- **Witness**: `exists_nontrivial_isLogicallyContractive_not_nonexpansive` in [`SpectralStabilization.lean`](Papers/arxiv_2508_10650/SpectralStabilization.lean) constructs `logicalContractionWitness : ℝ → ℝ` ($1 \mapsto 3$, $3 \mapsto 10$, $x \mapsto 0$ otherwise), which satisfies `IsLogicallyContractive` (since $T^3 \equiv 0$) yet is neither nonexpansive nor continuous.
- **Resolution**: Proved `existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive` unconditionally for nonempty complete metric spaces via the contracting iterate $T^{[n_1]}$, without assuming nonexpansivity or continuity of $T$.

### 3. Normal Spectral Contraction

- **Source location**: Section 3, Lemma `\label{lem:normal-omega}` (`manuscript.tex:260-266`).
- **Note**: Bounding $|g(\lambda)| \le r < 1$ only on $\sigma(T) \cap \mathbb{T} \setminus \{1\}$ leaves off-circle spectrum unconstrained when $T$ is merely normal (not unitary).
- **Counterexample**: `counterexample_normal_offCircle_unbounded_orbit` in [`SpectralStabilization.lean`](Papers/arxiv_2508_10650/SpectralStabilization.lean) takes $T = \mathrm{diag}(1, 0)$ on $\mathbb{C}^2$ (so $\sigma(T) \cap \mathbb{T} \setminus \{1\} = \emptyset$) and $g \equiv 1$; then $(g(T))^n e_1 = e_1 \not\to 0 = E(\{1\}) e_1$.
- **Resolution**: Proved the sharp normal theorem `tendsto_borelCalculus_pow_of_norm_lt_one` (requiring $\|g(x)\| \le 1$ on $\sigma(T)$ and $\|g(x)\| < 1$ for $x \in \sigma(T) \setminus \{1\}$) together with `tendsto_borelCalculus_pow_of_unitary`, where the unimodular hypothesis holds verbatim.

### 4. Product-of-Riesz Projections

- **Source location**: Section 3, Theorem `\label{thm:riesz}` (`manuscript.tex:281-291`).
- **Discrepancies**:
  1. For a single operator $T$, $\mathrm{Ran}(P_1) = \mathrm{Fix}(T)$ requires $1 \in \rho(T)$ or $1$ to be a simple spectral pole of $T$ (higher-order poles violate $\mathrm{Ran}(P_1) = \mathrm{Fix}(T)$).
  2. For an infinite uniformly bounded pairwise commuting family $(T_k)_{k \in \mathbb{N}}$ of operators having simple spectral poles at $1$, the finite products $\prod_{k < N} P_k$ need not remain bounded or converge strongly.
- **Counterexamples**:
  - `counterexample_nonSimplePole_riesz` in [`RieszProduct.lean`](Papers/arxiv_2508_10650/RieszProduct.lean) uses $T = I + N$ on $\mathbb{C}^2$ ($N$ nilpotent Jordan block), where $1$ is an isolated non-simple spectral point, $P_1 = I$ has range $\mathbb{C}^2$, and $\mathrm{Fix}(T) = \mathbb{C} e_0 \neq \mathbb{C}^2$.
  - `counterexample_infinite_rieszProduct_diverges` in [`RieszProduct.lean`](Papers/arxiv_2508_10650/RieszProduct.lean) builds a pairwise commuting sequence $(T_k)$ on $\ell^2(\mathbb{N})$ with $\|T_k\| \le 3$ and simple poles at $1$ whose Riesz projection products satisfy $\|\prod_{k < N} P_k x\| \ge \sqrt{N} \to \infty$.
- **Resolution**: Proved `alpay_product_riesz_projections` for arbitrary finite pairwise commuting families whose members each satisfy $1 \in \rho(T_i)$ or `IsSimpleSpectralPole 1`.

### 5. Alternating Noncommuting Projections (Section 3 Proposition)

- **Source location**: Section 3, Proposition *Alternating noncommuting projections need not stabilize* (`manuscript.tex:311-316`).
- **Note**: For orthogonal projections $P, Q$ on a Hilbert space, von Neumann's alternating projection theorem guarantees that $(QP)^n x \to P_{\mathrm{Ran}(P) \cap \mathrm{Ran}(Q)} x$ strongly for every $x$, and the limit is always an orthogonal projection. More generally, any strong limit of operator powers $M^n$ is automatically idempotent. The divergence and non-projection phenomena described in the manuscript arise for oblique idempotent projections ($P^2 = P$, $Q^2 = Q$) rather than orthogonal projections.
- **Counterexample and formalization**: In [`JordanAndAlternating.lean`](Papers/arxiv_2508_10650/JordanAndAlternating.lean), `counterexample_orthogonal_alternating_converges` realizes the exact $\mathbb{R}^3$ subspaces from the manuscript's proof and verifies $(QP)^n x \to P_{A \cap B} x$ strongly; `isIdempotentElem_of_tendsto_pow` proves idempotency of arbitrary strong power limits; and `obliqueAlternatingDivergentWitness` and `obliqueAlternatingNonSymmetricWitness` exhibit oblique idempotent projections whose alternating iterates diverge exponentially or converge to a non-orthogonal idempotent.

### 6. Countable $\Phi$-Packing Closure

- **Source location**: Section 4, Lemma `\label{lem:packing}` (`manuscript.tex:321-334`).
- **Note**: For a countable family $(\Phi_k)_{k \in \mathbb{N}}$ of monotone, Scott-continuous self-maps, the prefix compositions $\Phi_{N-1} \circ \cdots \circ \Phi_0$ need not form a monotone chain, and $\sup_n \Phi_{\mathrm{pack}}^n(\bot)$ need not be fixed by each $\Phi_k$ unless the operators are inflationary ($x \le \Phi_k(x)$).
- **Counterexamples**: `not_monotone_prefixPack_alternatingConstSet` and `packedLimit_alternatingConstSet_not_fixed` in [`Packing.lean`](Papers/arxiv_2508_10650/Packing.lean) analyze $\Phi_k(S) = \mathbb{N}$ (even $k$) and $\Phi_k(S) = \emptyset$ (odd $k$) on `Set ℕ`, showing alternating prefixes (`Set.univ`, `∅`) and failure of $\Phi_1(\mathrm{packedLimit}(\Phi)(\bot)) = \mathrm{packedLimit}(\Phi)(\bot)$.
- **Resolution**: Formalized unconditional finite packing closure (`lfp_finitePack_eq_iSup`) and countable inflationary packing closure (`forall_apply_eq_lfp_packedLimit`, `isLeast_commonFixedPoints_packedLimit`).

### 7. Order-Detecting $L^\infty$ Norm and Order-Reflecting Weights

- **Source locations**: Section 5, Definitions `\label{def:order-detect}` and `\label{def:order-reflect}` (`manuscript.tex:342-348`).
- **Discrepancies**:
  1. $L^\infty(S)$ is listed among spaces with order-detecting norms (`manuscript.tex:343`), whereas $\|u\|_\infty$ need not separate $0 \le u < v$. (Also, strict norm monotonicity $v \succ u \Rightarrow \|v\| > \|u\|$ is restricted to the positive cone $0 \le u < v$ so negative elements such as $-2 < 1$ do not invert norms.)
  2. $U(x) = \langle w, x \rangle$ is stated to be order-reflecting whenever $w \in H_+$ satisfies $w \succ 0$ (`manuscript.tex:347`), whereas $w > 0$ only guarantees at least one positive coordinate.
- **Counterexamples**:
  - `counterexample_lp_top_not_orderDetecting` in [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) gives $u = (1, 0) < (1, 1) = v$ in $L^\infty(\mathrm{Fin}\, 2, \mathrm{count})$ with $\|u\|_\infty = \|v\|_\infty = 1$.
  - `counterexample_weight_nonneg_ne_zero_not_orderReflecting` in [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) takes $w = (1, 0) > 0$ on $\mathbb{R}^2$, where $\langle w, (0, 1) \rangle = 0$ even though $0 < (0, 1)$.
- **Resolution**: Verified `isOrderDetectingNorm_lp` on the positive cone for all finite $1 \le p < \infty$, and `isOrderReflecting_inner_euclidean_iff` characterizing coordinatewise strict positivity ($\forall i, 0 < w_i$) on `EuclideanSpace ℝ ι`.

### 8. Stability, Positivity, Order-Responsiveness, and Forced Contractivity

- **Source locations**: Section 5 Model paragraph and Theorem `\label{thm:depletion}` (`manuscript.tex:350-372`).
- **Discrepancies**:
  1. **Bounded-set vs. global contractivity under forcing**: Assuming only that $B$ is monotone, $1$-Lipschitz, and logically contractive on bounded invariant subsets does not ensure that the forced update $x \mapsto B(x + E(s))$ has bounded orbits or a fixed point. Moreover, even global logical contractivity of unforced $B$ (with monotonicity, $1$-Lipschitz continuity, and $0 \le B(0)$) is not preserved under translation $x \mapsto B(x + E(s))$.
  2. **Cone positivity $0 \le B(0)$**: Theorem `\label{thm:depletion}` omits $0 \le B(0)$ (i.e., $B(H_+) \subseteq H_+$), without which trajectories starting at $x_0 = 0$ can enter the negative cone where $x_{\mathrm{circ}}^\ast < x_{\mathrm{intact}}^\ast < 0$ reverses the norm inequality $\|x_{\mathrm{circ}}^\ast\| > \|x_{\mathrm{intact}}^\ast\|$.
  3. **Order-responsiveness of $B$**: Theorem `\label{thm:depletion}` omits order-responsiveness (`IsOrderResponsive B U`, introduced only later in `\label{prop:minimal-strict}`), without which a constant update $B \equiv 0$ collapses strict stimulus differences into identical fixed points $x_{\mathrm{circ}}^\ast = 0 = x_{\mathrm{intact}}^\ast$.
  4. **Non-autonomous time-varying inputs**: For non-constant stimulus sequences $(s_n)$, the update $x_{n+1} = B(x_n + E(s_n))$ is non-autonomous rather than generated by a single map $\Phi$, and decaying inputs such as $s_n = 2^{-n}$ yield $\Delta_n \to 0$ even when $s_n \mathbf{1}_F \not\equiv 0$ infinitely often.
- **Counterexamples**:
  - `counterexample_boundedLogicalContraction_unbounded` in [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) uses $B(z) = \max(z/2, z - 1)$ on $\mathbb{R}$, which is monotone, $1$-Lipschitz, and logically contractive on every $[-R, R]$ ($R \ge 1$), yet under $E(s) = 2$ satisfies $x_n = n \to +\infty$ and admits no fixed point.
  - `counterexample_globalLogicalContraction_not_shiftInvariant` in [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) constructs a monotone, $1$-Lipschitz map $B : \mathbb{R} \to \mathbb{R}$ with $0 \le B(0)$ and global `IsLogicallyContractive B` (via $B^{[2]}$ being a $1/9$-contraction) whose forced shift $x \mapsto B(x + 8)$ fixes the entire interval $[1, 2]$ and fails `IsLogicallyContractive`.
  - `counterexample_depletion_without_nonneg_B0` in [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) takes $B(z) = \frac{1}{2}z - 10$ on $\mathbb{R}$, satisfying all literal hypotheses of `\label{thm:depletion}` and `\label{prop:minimal-strict}`, where $x_{\mathrm{circ}}^\ast = -20 < -19 = x_{\mathrm{intact}}^\ast < 0$ reverses the norm inequality to $\|x_{\mathrm{circ}}^\ast\| = 20 > 19 = \|x_{\mathrm{intact}}^\ast\|$.
  - `counterexample_depletion_without_orderResponsive` in [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) takes $B \equiv 0$, satisfying all literal hypotheses of `\label{thm:depletion}` and $0 \le B(0)$, where $x_{\mathrm{circ}}^\ast = 0 = x_{\mathrm{intact}}^\ast$.
- **Resolution**: Formalized stationary depletion under `0 ≤ B 0`, `IsOrderResponsive B U`, and global logical contractivity of the forced updates (`alpay_phi_projection_depletion_le`, `alpay_phi_projection_depletion_strict`, `alpay_phi_projection_depletion_limit_lt`) alongside step-wise and trajectory-level non-autonomous depletion (`sensoryTraj_cutOff_le_intact`, `alpay_phi_projection_depletion_step_strict`).

### 9. Quantified Periodic Depletion Gap

- **Source location**: Section 5, Lemma `\label{lem:quant-gap}` (`manuscript.tex:384-403`).
- **Note**: For period $m \ge 2$ with stimulus gaps at multiples $t = km$, the non-autonomous gap sequence $\Delta_n = x_n^{\mathrm{intact}} - x_n^{\mathrm{circ}}$ need not converge as $n \to \infty$, and the constant $\frac{\rho}{1 - \rho^m}\delta v$ is attained along $n = qm + 1$ ($\limsup$), whereas $\Delta_{qm}$ can fall strictly below $\frac{\rho}{1 - \rho^m}\delta v$.
- **Counterexample**: `counterexample_lem_quant_gap` in [`QuantitativeDepletion.lean`](Papers/arxiv_2508_10650/QuantitativeDepletion.lean) takes $\rho = 1/2$, $m = 2$, $\delta = 1$, $v = 1$, with $s_t = 1$ at even $t \ge 2$, where $\Delta_{2q} < \frac{1}{3} \to \frac{1}{3}$ while $\Delta_{2q + 1} \to \frac{2}{3} = \frac{\rho}{1 - \rho^2}$.
- **Resolution**: Proved the sharp universal $\liminf$ bound $\frac{\rho^m}{1 - \rho^m}\delta\,U(v)$ (`periodic_linearDiffTraj_liminf_ge`, `periodic_depletion_ge`), the $\frac{\rho}{1 - \rho^m}\delta\,U(v)$ $\limsup$ bound (`periodic_linearDiffTraj_limsup_ge`), and full limit coincidence for $m = 1$ stationary inputs (`periodic_stationary_depletion_ge`).

### 10. Non-Periodic Banach-Density Bound & Nonlinear Comparison

- **Source location**: Section 5, Proposition `\label{prop:nonperiodic}` (`manuscript.tex:405-428`).
- **Discrepancies**:
  1. In part (A), the bound $\liminf_{n \to \infty} \|\Delta_n\| \ge \frac{\rho}{1 - \rho}\underline{D}\,\delta \|v\|$ does not hold unconditionally at density $\underline{D}$ (the proof step at `manuscript.tex:421` replaces the unweighted event sum over $t \in A_n$ by $\frac{|A_n|}{n}\sum_{j=1}^n \rho^j$, ignoring placement of older vs. recent events).
  2. In part (B), the nonlinear comparison recursion $\tilde{\Delta}_{n+1} = \kappa(\tilde{\Delta}_n + d_n)$ replaces the decay factor $\rho$ by $\kappa$ (as derived in `manuscript.tex:427`), whereas the proposition text (`manuscript.tex:414`) states that $\delta$ is replaced by $\kappa\delta$ while keeping $\rho$.
- **Counterexamples**:
  - `counterexample_lowerBanachDensity_bound_fails` in [`NonperiodicDepletion.lean`](Papers/arxiv_2508_10650/NonperiodicDepletion.lean) uses the even integers (`lowerAsymptoticDensity = 1/2` and `MulAction.lowerBanachDensity (Multiplicative ℤ) = 1/2`) with $\rho = 1/2, \delta = 1, v = 1$, giving $\liminf_n \|\Delta_n\| \le \frac{1}{3} < \frac{1}{2} = \frac{\rho}{1 - \rho}\underline{D}\,\delta\|v\|$.
  - `counterexample_nonlinear_delta_scaled_fails` in [`NonperiodicDepletion.lean`](Papers/arxiv_2508_10650/NonperiodicDepletion.lean) takes $\rho = 3/4, \kappa = 1/4, B(z) = \kappa z, G = 0, \delta = 1, v = 1$, where $\lim_n \|\Delta_n\| = \frac{1}{3} < \frac{3}{4} = \frac{\rho}{1 - \rho}\kappa\delta\|v\|$.
- **Resolution**: Proved `lowerBanachDensity_pos_exists_boundedGap` and `nonperiodic_depletion_of_lowerBanachDensity_pos` (positive lower Banach density implies uniformly bounded gaps $G$ and hence $\liminf_n \|\Delta_n\| \ge \frac{\rho^{G+1}}{1 - \rho^{G+1}}\delta\|v\| > 0$), together with `nonlinear_depletion_boundedGap` ($\kappa \in (0, 1)$, replacing $\rho$ by $\kappa$) and `nonlinear_depletion_kappa_one` (linear divergence at $\kappa = 1$).

## Source & Attribution

- **Title**: *The phi-Process: Operator-Algebraic Embeddings of Possibilities, Transfinite Stabilization, and a Quantitative Application to Sensory Depletion*
- **Author(s)**: Bugra Kilictas, Faruk Alpay
- **Copyright**: Copyright © 2025 Bugra Kilictas, Faruk Alpay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.10650 (`arXiv:2508.10650v1`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

Root entry point: [`Papers/arxiv_2508_10650.lean`](Papers/arxiv_2508_10650/)

1. [`Basic.lean`](Papers/arxiv_2508_10650/Basic.lean) — Structured state-space axioms, transfinite ordinal iteration, Hartogs stabilization, Knaster–Tarski closure bridge, $\omega$-Scott stage bound, and topological stage-$\omega$ limits.
2. [`Packing.lean`](Papers/arxiv_2508_10650/Packing.lean) — Finite and countable $\Phi$-packing, finite and inflationary countable packing closure, infinite lattice witness, and non-inflationary oscillation counterexamples.
3. [`Determinization.lean`](Papers/arxiv_2508_10650/Determinization.lean) — Powerset lifts, Flip–Flop Determinization, set-valued and measurable/Markov-kernel compositionality, the Section 2 two-state Markov kernel example, and a non-reflexive counterexample.
4. [`SpectralStabilization.lean`](Papers/arxiv_2508_10650/SpectralStabilization.lean) — Logical contraction, normal/unitary Borel functional calculus stabilization, concrete $\mathbb{C}^2$ witnesses, and an off-circle spectrum counterexample.
5. [`Orthomodular.lean`](Papers/arxiv_2508_10650/Orthomodular.lean) — Unitary projection conjugation, the orthomodular $\Phi$-operator $\Phi_{\mathrm{oml}}(P) = P \vee (V P V^\ast \wedge Q)$, Section 3 stabilization proposition, and a three-dimensional noncommuting witness.
6. [`JordanAndAlternating.lean`](Papers/arxiv_2508_10650/JordanAndAlternating.lean) — Section 3 Jordan block $O(n^{k-1})$ norm divergence (`jordanBlockCLM`), von Neumann alternating orthogonal projection refutation (`counterexample_orthogonal_alternating_converges`), idempotence of strong power limits, and oblique-projection witnesses.
7. [`RieszProduct.lean`](Papers/arxiv_2508_10650/RieszProduct.lean) — Commuting resolvents and point Riesz projections, finite Alpay Product-of-Riesz Projections Theorem, normal spectral-projection bridge, non-simple pole counterexample, and infinite $\ell^2(\mathbb{N})$ divergent-product counterexample.
8. [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) — Order-detecting norms, order-reflecting utilities, surgical cut-off `cutOffLp` on $L^1(S, \mu)$, Alpay $\Phi$-Projection Depletion Theorems, minimal axioms, and Section 5 counterexamples.
9. [`QuantitativeDepletion.lean`](Papers/arxiv_2508_10650/QuantitativeDepletion.lean) — Linear difference recursion $\Delta_{n+1} = \rho(\Delta_n + d_n)$, periodic quantitative depletion bounds, stationary $m = 1$ convergence, and period-2 non-convergence counterexample.
10. [`NonperiodicDepletion.lean`](Papers/arxiv_2508_10650/NonperiodicDepletion.lean) — Even-integer lower-Banach-density counterexample, Banach-density-to-bounded-gap bridge, uniformly bounded-gap lower bounds (`\label{prop:nonperiodic}`(A)), nonlinear comparison recursion (`\label{prop:nonperiodic}`(B)), and finite-dimensional witness.

## Source-to-Lean Theorem Index

| Source Item | Module | Primary Lean Declarations |
|:--- |:--- |:--- |
| `\label{ax:spaces}` | [`Basic.lean`](Papers/arxiv_2508_10650/Basic.lean) | `axiom1_stateSpaces_inhabited` |
| `\label{def:phi}` | [`Basic.lean`](Papers/arxiv_2508_10650/Basic.lean) | `ordinalOrderIter`, `phiOrderStage`, `phiOrderLimit`, `HasOmegaLimit`, `omegaLimit` |
| `\label{def:embedding}` | [`Determinization.lean`](Papers/arxiv_2508_10650/Determinization.lean) | `setLift`, `anchoredSetLift`, `measure_map_comp`, `kernelPush` |
| `\label{def:packing}` | [`Packing.lean`](Papers/arxiv_2508_10650/Packing.lean) | `prefixPack`, `finitePack`, `packedLimit` |
| `\label{para:oml}` & Sec. 3 OML Prop. | [`Orthomodular.lean`](Papers/arxiv_2508_10650/Orthomodular.lean) | `unitaryImage`, `phiOml`, `isLeast_phiOml_fixedPoints`, `phiOrderStage_phiOml_lt_omega0_of_finiteDimensional`, `omlNoncommutingWitness` |
| `\label{lem:determinize}` | [`Determinization.lean`](Papers/arxiv_2508_10650/Determinization.lean) | `iUnion_iterate_anchoredSetLift_eq_closureFixedPoint`, `iUnion_iterate_setLift_eq_closureFixedPoint`, `IsValidPath`, `mem_iUnion_iterate_anchoredSetLift_of_isValidPath`, `setLift_nonreflexive_counterexample` |
| `\label{thm:compositionality}` | [`Determinization.lean`](Papers/arxiv_2508_10650/Determinization.lean) | `setComp`, `setLift_setComp`, `monotone_setLift_setComp`, `measure_map_comp`, `probabilityMeasure_map_comp` |
| `\label{prop:measurable-composition}` | [`Determinization.lean`](Papers/arxiv_2508_10650/Determinization.lean) | `measure_map_comp`, `probabilityMeasure_map_comp`, `kernelPush`, `kernelPush_comp`, `kernelPushProb_comp` |
| Sec. 2 Toy Markov Kernel (Fig. 1) | [`Determinization.lean`](Papers/arxiv_2508_10650/Determinization.lean) | `toyMarkovKernel`, `toyMarkovKernel_comp_toReal_zero`, `toyMarkovKernel_comp_toReal_one`, `toyMarkovKernel_strict_unitInterval_witness` |
| `\label{ax:logical-contraction}` | [`SpectralStabilization.lean`](Papers/arxiv_2508_10650/SpectralStabilization.lean) | `IsLogicallyContractive`, `ContractingWith.isLogicallyContractive`, `exists_nontrivial_isLogicallyContractive_not_nonexpansive` |
| `\label{thm:logical-contraction}` | [`SpectralStabilization.lean`](Papers/arxiv_2508_10650/SpectralStabilization.lean) | `existsUnique_fixedPt_of_isLogicallyContractive`, `tendsto_iterate_of_isLogicallyContractive`, `omegaLimit_eq_of_isLogicallyContractive`, `existsUnique_fixedPt_and_tendsto_of_isLogicallyContractive` |
| `\label{lem:normal-omega}` | [`SpectralStabilization.lean`](Papers/arxiv_2508_10650/SpectralStabilization.lean) | `tendsto_borelCalculus_pow_of_norm_lt_one`, `tendsto_borelCalculus_pow_of_sup_lt_one`, `tendsto_borelCalculus_pow_of_unitary`, `counterexample_normal_offCircle_unbounded_orbit` |
| `\label{thm:ordinal}` | [`SpectralStabilization.lean`](Papers/arxiv_2508_10650/SpectralStabilization.lean) | `fixedSubmodule`, `spectralPVM_singleton_one_eq_starProjection`, `omegaLimit_borelCalculus_eq_starProjection`, `isFixedPt_omegaLimit_borelCalculus`, `fejer_monotone_borelCalculus_pow`, `residual_norm_antitone_borelCalculus` |
| `\label{thm:riesz}` | [`RieszProduct.lean`](Papers/arxiv_2508_10650/RieszProduct.lean) | `commute_pointRieszProjection_of_commute`, `alpay_product_riesz_projections`, `pointRieszProjection_one_eq_spectralPVM_of_isStarNormal`, `counterexample_nonSimplePole_riesz`, `counterexample_infinite_rieszProduct_diverges` |
| Sec. 3 Jordan Blocks at $\lambda = 1$ | [`JordanAndAlternating.lean`](Papers/arxiv_2508_10650/JordanAndAlternating.lean) | `jordanBlockCLM`, `jordanBlockCLM_pow_apply`, `norm_jordanBlockCLM_one_pow_ge`, `tendsto_norm_jordanBlockCLM_one_pow`, `norm_jordanBlockCLM_one_pow_le`, `not_hasOmegaLimit_jordanBlockCLM_one` |
| Sec. 3 Alternating Projections | [`JordanAndAlternating.lean`](Papers/arxiv_2508_10650/JordanAndAlternating.lean) | `counterexample_orthogonal_alternating_converges`, `isIdempotentElem_of_tendsto_pow`, `obliqueAlternatingDivergentWitness`, `obliqueAlternatingNonSymmetricWitness` |
| `\label{lem:packing}` | [`Packing.lean`](Papers/arxiv_2508_10650/Packing.lean) | `ωScottContinuous_finitePack`, `lfp_finitePack_eq_iSup`, `ωScottContinuous_packedLimit`, `forall_apply_eq_lfp_packedLimit`, `isLeast_commonFixedPoints_packedLimit`, `packedLimit_alternatingConstSet_not_fixed` |
| `\label{def:order-detect}` | [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) | `IsOrderDetectingNorm`, `instIsOrderDetectingNormReal`, `instIsOrderDetectingNormPiLpOne`, `instIsOrderDetectingNormEuclideanSpace`, `isOrderDetectingNorm_lp`, `counterexample_lp_top_not_orderDetecting` |
| `\label{def:order-reflect}` | [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) | `IsOrderReflecting`, `isOrderReflecting_inner_euclidean_iff`, `isOrderReflecting_integral_l1`, `counterexample_weight_nonneg_ne_zero_not_orderReflecting` |
| `\label{thm:depletion}` | [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) | `cutOffLp`, `sensoryUpdate`, `sensoryTraj`, `sensoryTraj_cutOff_le_intact`, `alpay_phi_projection_depletion_le`, `alpay_phi_projection_depletion_strict`, `alpay_phi_projection_depletion_limit_lt`, `counterexample_boundedLogicalContraction_unbounded` |
| `\label{prop:minimal-strict}` & Counterex. | [`SensoryDepletion.lean`](Papers/arxiv_2508_10650/SensoryDepletion.lean) | `IsFDetectable`, `IsOrderResponsive`, `prop_minimal_strict`, `counterexample_not_fDetectable` |
| `\label{lem:quant-gap}` | [`QuantitativeDepletion.lean`](Papers/arxiv_2508_10650/QuantitativeDepletion.lean) | `linearDiffTraj`, `linearDiffTraj_eq_sum`, `periodic_linearDiffTraj_subseq_ge`, `periodic_linearDiffTraj_liminf_ge`, `periodic_linearDiffTraj_limsup_ge`, `periodic_depletion_ge`, `periodic_stationary_depletion_ge`, `counterexample_lem_quant_gap` |
| `\label{prop:nonperiodic}` | [`NonperiodicDepletion.lean`](Papers/arxiv_2508_10650/NonperiodicDepletion.lean) | `counterexample_lowerBanachDensity_bound_fails`, `lowerBanachDensity_pos_exists_boundedGap`, `nonperiodic_depletion_boundedGap`, `nonperiodic_depletion_of_lowerBanachDensity_pos`, `nonlinear_depletion_boundedGap`, `nonlinear_depletion_kappa_one`, `counterexample_nonlinear_delta_scaled_fails` |
| `\label{ex:finite}` | [`NonperiodicDepletion.lean`](Papers/arxiv_2508_10650/NonperiodicDepletion.lean) | `finTwoLpToEuclidean`, `example_finite_witness` |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2508_10650'
```
