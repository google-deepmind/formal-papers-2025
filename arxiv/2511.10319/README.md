# Formalization of `arXiv:2511.10319`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source manuscript: `Hopf-trace_JV_.tex` (`arXiv:2511.10319`, Sajal Mukherjee & Pritam Chandra Pramanik, *Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*, 2025).

### Mathematical Scope Findings (`d = 0`)

Section 2 defines $C_q(\mathcal{K}, \mathbb{Z}) = \{0\}$ for $q < 0$, so $\partial_0 : C_0(\mathcal{K}, \mathbb{Z}) \to C_{-1}(\mathcal{K}, \mathbb{Z}) = \{0\}$ is the zero map (`outBoundary ℤ 0 = 0`). On the $0$-dimensional combinatorial sphere $S^0 = \partial\Delta^1$ (`AbstractSimplicialComplex.standardSuccSimplexBoundary 0`), every $0$-chain is a $0$-cycle and there are no $(-1)$-simplices (so no interior ridges), which causes the following statements of `arXiv:2511.10319` to fail at $d = 0$ unless $1 \le d$ is assumed:

1. **Proposition `A1` (`Hopf-trace_JV_.tex`, L1052–1069)**: claims that for any $d$-cycle $\beta = \sum_i s_i \sigma_i$ on a $d$-pseudomanifold $\mathcal{S}$, $|s_i| = |s_j|$ for all $i, j$. At $d = 0$ on $S^0$, $\beta = v_0$ is a $0$-cycle with $|1| \ne |0|$.
   - Counterexample in Lean: `Papers.arxiv_2511_10319.errata_A1_fails_dim_zero` in `WitnessesAndErrata.lean`.
   - Adjusted formulation: `Papers.arxiv_2511_10319.abs_coeff_eq_of_isPseudomanifold_of_cycle` under `1 ≤ d` in `OrientabilityAndDegree.lean`.

2. **Proposition `A3` (`Hopf-trace_JV_.tex`, L1085–1111)**: claims there are exactly two orientations $r, -r$ on a combinatorial $d$-sphere $\mathcal{S}$. At $d = 0$ on $S^0$, both $v_0 + v_1$ and $v_0 - v_1$ are fundamental $0$-chains satisfying $\partial_0 = 0$ and coefficients in $\{\pm 1\}$, yet neither equals $\pm$ the other.
   - Counterexample in Lean: `Papers.arxiv_2511_10319.errata_A3_fails_dim_zero` in `WitnessesAndErrata.lean`.
   - Adjusted formulation: `Papers.arxiv_2511_10319.eq_or_neg_of_isFundamentalChain` under `1 ≤ d` in `OrientabilityAndDegree.lean`.

3. **Theorem `A4` (`Hopf-trace_JV_.tex`, L1112–1127)**: claims every $d$-cycle $\eta \in Z_d(\mathcal{S}, \mathbb{Z})$ is an integer multiple $k \cdot [\mathcal{S}_r]$. At $d = 0$ on $S^0$, $Z_0(S^0, \mathbb{Z}) \cong \mathbb{Z}^2$, so the $0$-cycle $v_0$ is not an integer multiple of $v_0 + v_1$.
   - Counterexample in Lean: `Papers.arxiv_2511_10319.errata_A4_fails_dim_zero` in `WitnessesAndErrata.lean`.
   - Adjusted formulation: `Papers.arxiv_2511_10319.cycle_eq_smul_isFundamentalChain` under `1 ≤ d` in `OrientabilityAndDegree.lean`.

4. **Theorem `A5` and Definition `d4.6` (`Hopf-trace_JV_.tex`, L774–787, L1130–1146)**: claims the scalar $k$ in $\phi_d([\mathcal{S}_r]) = k \cdot [\mathcal{S}_r]$ exists and is independent of the orientation $r$. At $d = 0$ on $S^0$, the $\mathbb{Z}_2$-equivariant swap $v_0 \leftrightarrow v_1$ acts as $+1$ on $v_0 + v_1$ and as $-1$ on $v_0 - v_1$ (two non-opposite fundamental $0$-chains), and the constant map $v_0, v_1 \mapsto v_0$ sends $v_0 + v_1$ to $2 v_0$, which has no integer degree factor at all.
   - Counterexample in Lean: `Papers.arxiv_2511_10319.errata_A5_swap_fails_dim_zero` in `WitnessesAndErrata.lean`.
   - Adjusted formulation: `Papers.arxiv_2511_10319.chainMapDegree`, `chainMapDegree_spec` (in `OrientabilityAndDegree.lean`) and `Papers.arxiv_2511_10319.combinatorialDegree` (in `DegreeTheorem.lean`) under `1 ≤ d`.

5. **Lemma `A6` (cone lemma, `Hopf-trace_JV_.tex`, L1148–1211)**: claims $\phi_d([\mathcal{S}_r]) = 0$ for any simplicial map $\phi : x * \mathcal{S} \to \mathcal{T}$ with $\dim(\mathcal{T}) \le d$ (`d4.6`/`t1.8` apply this with $\mathcal{T} = \mathcal{S}$). At $d = 0$ on $S^0$, the constant map $x * S^0 \to S^0$ sending all vertices to $v_0$ maps the fundamental $0$-chain $v_0 + v_1$ to $2 v_0 \ne 0$. (In the paper's proof, Equation `E23` omits the empty-face term and evaluates to $\partial_1(x * v_i) = v_i$ rather than the true boundary $\partial_1(x * v_i) = v_i - x$, so the missing $-x$ terms cancel only when $r_1 + r_2 = 0$, failing for $v_0 + v_1$.)
   - Counterexample in Lean: `Papers.arxiv_2511_10319.errata_A6_cone_fails_dim_zero` in `WitnessesAndErrata.lean`.
   - Adjusted formulation: `Papers.arxiv_2511_10319.cone_map_cycle_eq_zero` in `OrientabilityAndDegree.lean` and `combinatorialDegree_eq_zero_of_cone` in `DegreeTheorem.lean` under `1 ≤ d`.

6. **Lemma `L4.9` and Corollary `C4.8` (`Hopf-trace_JV_.tex`, L875–912)**: claim that if $\mathcal{V}$ is a gradient vector field on a combinatorial $d$-sphere with exactly two critical simplices $v$ ($\dim 0$) and $\tau$ ($\dim d$), then for every vertex $u$, there is a unique co-$\mathcal{V}$-trajectory $Q$ from $v$ to $u$ with $w(Q) = 1$ and $\langle \overleftarrow{v}^{(\mathcal{V})}, u \rangle = 1$. When $d = 0$, $\tau$ is also a $0$-simplex, so $\mathcal{V} = \emptyset$ has critical simplices $\{v, \tau\}$ on $S^0 = \{0, 1\}$, and there is no co-$\mathcal{V}$-trajectory from $\{0\}$ to $\{1\}$ (`⟨{0}⃖^(⊥), {1}⟩ = 0 ≠ 1`).
   - Counterexample in Lean: `Papers.arxiv_2511_10319.errata_L49_C48_fails_dim_zero` in `WitnessesAndErrata.lean`.
   - Adjusted formulation: `Papers.arxiv_2511_10319.existsUnique_coVTrajectory_zero`, `coVTrajectory_zero_weight_eq_one`, and `innerProd_coCriticalChain_zero_single` under `1 ≤ d` in `DegreeTheorem.lean`.

7. **Theorems `t1.7` and `t1.9` (`Hopf-trace_JV_.tex`, L154–157, L169–173, L940–976, L1040–1042)**: state $\deg(f) \equiv 1 \pmod p$ for any $\mathbb{Z}_p$-combinatorial sphere (resp. join of spheres) without assuming dimension $\ge 1$. Because `d4.6`, `R4.8`, `L4.9`, `C4.8`, and `A5` fail at $d = 0$ (specifically $S^0$ with $p = 2$, $m = 1$), Theorems `t1.7` and `t1.9` require $1 \le d$ (resp. $1 \le \sum_i d_i + n$, which holds automatically whenever $m \ge 2$ or $p > 2$). Note that **Lemma `l4.9`** (`p > 2 \implies d` odd) and **Theorem `t1.8`** (generalized $\mathbb{Z}_p$-Tucker's lemma) hold **unconditionally** for all dimensions $d \ge 0$ (`GeneralizedTucker.lean` proves the $d = 0$ case of `t1.8` directly from trivial simplex stabilizers without passing through `deg(f)`).

### Minor Typographical Notes

- Line 1022 (`Case 2(ii)` of Proposition `p4.12`): writes $\beta_2 = \gamma_1 \sqcup V_d(\tau_2)$ by Step 4, where $\beta_1 = \emptyset \sqcup V_D(\tau_1)$ and $\alpha_2 = \emptyset \sqcup \tau_2$, which in fact yields $\beta_2 = \emptyset \sqcup V_D(\tau_2)$ by Step 2.
- Line 1030 (`Case 3(i)` of Proposition `p4.12`): writes $\alpha_{k+1} = V_C(\alpha_k) \sqcup \tau$ instead of $V_C(\sigma_k) \sqcup \tau$.
- Line 1036 (end of proof of Proposition `p4.12`): writes $\dim(\gamma_2 \sqcup \delta_2) = m + n - 1$ instead of $m + n + 1$.

## Source & Attribution

- **Title**: *Combinatorial degree version of a generalized $\mathbb{Z}_p$-Tucker's lemma with a combinatorial proof*
- **Author(s)**: Sajal Mukherjee, Pritam Chandra Pramanik
- **Copyright**: Copyright © 2025 Sajal Mukherjee, Pritam Chandra Pramanik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.10319v2 (`arXiv:2511.10319v2`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization verifies the results and combinatorial proofs of `arXiv:2511.10319` over `ℤ` in `namespace Papers.arxiv_2511_10319` entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conjecture hypotheses.

Every result is proved on canonical `TauCeti` / `PaperLib` simplicial complexes (`AbstractSimplicialComplex`), barycentric subdivisions (`barycentricSubdivision`, `iterBd`, `iterSdMap`), simplicial joins (`AbstractSimplicialComplex.join`), discrete vector fields (`FormanVectorField`, `VTrajectory`, `CoVTrajectory`), and ordered simplicial chain complexes (`OrderedSimplicialChain`).

Dimension scope (`1 ≤ d` vs. all `d : ℕ`):
- Lemma `l4.9` (`odd_dim_of_isZpCombinatorialSphere`), Proposition `P4.4` (`IsFormanSphere.barycentricSubdivision`, `IsFormanSphere.iterBd`), Proposition `p4.12` (`IsFormanSphere.join`), Theorem `t1.10` (`combinatorial_hopf_trace_formula_int`), Theorem `A2` (`IsFormanSphere.isOrientablePseudomanifold`), and Theorem `t1.8` (`generalized_zp_tucker`) hold **unconditionally** for all `d : ℕ` (including `d = 0`, where `generalized_zp_tucker` uses a direct cone-and-stabilizer argument at total dimension `0`).
- `A1`, `A3`–`A6`, `d4.6`, `R4.8`, `L4.9`, `C4.8`, `t1.7`, and `t1.9` are sharp and proved under `1 ≤ d` (for `t1.9`, `1 ≤ ∑ i, d i + n`, which is automatic whenever there are at least two join factors or `2 < p`). Counterexamples demonstrating the necessity of `1 ≤ d` on `S^0` are proved in `WitnessesAndErrata.lean` and documented in `## Formalization Notes`.

## Module Map

| File | Paper Section / Contents |
| --- | --- |
| `Papers/arxiv-2511.10319.lean` | Root re-export of all modules in `Papers.arxiv_2511_10319`. |
| `Prelims.lean` | Section 2: topological sort (`t-tp`), free `ℤ`-basis replacement (`treplacement`), trajectory observations (`Ob2.13`), combinatorial `d`-spheres (`IsFormanSphere`) & deletion-collapsibility characterization, `ℤ_p`-combinatorial spheres (`IsZpCombinatorialSphere`), and equivariant trace divisibility. |
| `HopfTraceSection.lean` | Section 3 & Theorem `t1.10`: discrete Morse basis (`l-basis`), cycle representation (`l3.2`), critical-chain boundary (`l3.3`), coordinate duality (`l-3.4`), down-paired trace cancellation (`3.4.`), and the combinatorial Hopf trace formula (`t1.10`). |
| `SubdivisionSpheres.lean` | Section 4 (Part 1): Kozlov collapse preservation (`T2.21`), cone collapse (`th-coll`, `c-4.4`), simplex-boundary deletions (`l-4.2`, `l4.3`), and sphere preservation under barycentric subdivision (`P4.4`). |
| `OrientabilityAndDegree.lean` | Section 4 & Appendix A: cycle constancy (`A1`), top critical cycle (`l4.7`), sphere orientability (`A2`), fundamental-chain uniqueness (`A3`, `A4`), chain-map degree (`A5`), and the cone lemma (`A6`). |
| `PseudomanifoldJoin.lean` | Pseudomanifold join (`IsWeakPseudomanifold.join`, `IsClosedWeakPseudomanifold.join`, `IsPseudomanifold.join`) and simplicial/free group actions under join (`IsSimplicialAction.join`, `HasTrivialSimplexStabilizers.join`). |
| `JoinVectorField.lean` | Steps 1–5 of the discrete vector field `joinVectorField` on `K.join L` and its critical simplices. |
| `JoinSpheres.lean` | Proposition `p4.12` (acyclicity of `joinVectorField` and `IsFormanSphere.join`), `IsZpCombinatorialSphere.join`, and iterated joins (`multiJoin`, `multiJoin_isZpCombinatorialSphere`). |
| `DegreeTheorem.lean` | Combinatorial degree (`d4.6`), `R4.8`, uniqueness/weight of `0`-dimensional co-trajectories (`L4.9`, `C4.8`), odd-dimension lemma (`l4.9`), and Theorem `t1.7` (`combinatorialDegree_equivariant_modEq`). |
| `WitnessesAndErrata.lean` | Concrete `ℤ_p`-combinatorial spheres (`S^0`, `∂Δ^{d+1}`, `S^1 = ∂Δ^2`) and formal `d = 0` counterexamples on `S^0` for `A1`, `A3`–`A6`, `d4.6`, `L4.9`, and `C4.8`. |
| `GeneralizedTucker.lean` | Theorem `t1.9` (`multiJoin_combinatorialDegree_equivariant_modEq`), Theorem `t1.8` (`generalized_zp_tucker`, `generalized_zp_tucker_not_isEquivariant` for all `d, n`), and joint non-vacuity witnesses across `t1.7`, `l4.9`, `t1.9`, and `t1.8`. |
