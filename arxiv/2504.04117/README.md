# Extreme Non-Differentiability of Typical Lipschitz Mappings

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Michael Dymond** and **Olga Maleva**, *Extreme non-differentiability of typical Lipschitz mappings*, `arXiv:2504.04117v1` (`arXiv:2504.04117`, *Forum of Mathematics, Sigma* 14 (2026) e93, DOI: `10.1017/fms.2026.10236`).

## Formalization Notes

Source: Michael Dymond and Olga Maleva, *Extreme non-differentiability of typical Lipschitz mappings*, `arXiv:2504.04117v1` (`td25.tex`; published in *Forum of Mathematics, Sigma* 14 (2026) e93, DOI: `10.1017/fms.2026.10236`).

All main results of the paper (Theorem 1.1, Corollary 5, and Theorem 1.2) hold as stated and are proved under standard Lean axioms. Below we record two closely related statement discrepancies in the auxiliary infinite-dimensional $C^1$ smoothing statements of Section 5, together with their compiling counterexamples on $\ell^1$ and the proved formulations in `SmoothApprox.lean` and `LocalJohanis.lean`.

---

### 1. Uniform Gâteaux Differentiability vs. $C^1$ Smoothness (Lemma 19, `td25.tex`, lines 1669–1686)

- **Compiled statement**: Lemma 19 (`td25.tex`, lines 1669–1671) states that if $X$ and $Y$ are Banach spaces, $U \subseteq X$ is open, and $f : U \to Y$ is uniformly Gâteaux differentiable on $U$, then $f \in C^1(U, Y)$.
- **Mathematical note**: In the proof (`td25.tex`, lines 1673–1685), given a unit direction $\mathbf{u} \in \mathbb{S}_X$ and $\varepsilon \in (0, 1)$, the scale $\delta = \min(\delta(\mathbf{u}, \varepsilon / 4), r / 2)$ depends on $\mathbf{u}$ (and line 1683 also uses continuity / local Lipschitz continuity of $f$). Consequently, the neighborhood radius $\varepsilon \delta / (4 (\mathrm{Lip}(f) + 1))$ depends on $\mathbf{u}$, establishing continuity of $x \mapsto D_G f(x)(\mathbf{u})$ for each fixed $\mathbf{u}$ (strong-operator continuity) rather than operator-norm continuity of $x \mapsto D_G f(x)$ when $X$ is infinite-dimensional.
- **Compiling counterexample (`Papers/arxiv_2504_04117/SmoothApprox.lean`)**: On the real Banach spaces $X = \ell^1 = \mathrm{lp}(\mathbb{N}, 1)$ and $Y = \mathbb{R}$ with $U = \ell^1$, `uniformGateauxEllOneCounterexample` defines a globally $1$-Lipschitz functional (`lipschitzWith_one_uniformGateauxEllOneCounterexample`) that is uniformly Gâteaux differentiable on all of $\ell^1$ (`isUniformlyGateauxDiffOn_uniformGateauxEllOneCounterexample`), yet fails to be Fréchet differentiable at $0$ (`not_differentiableAt_uniformGateauxEllOneCounterexample_zero`) and is therefore not $C^1$ on $\ell^1$ (`not_contDiffOn_one_uniformGateauxEllOneCounterexample`).
- **Proved formulations (`Papers/arxiv_2504_04117/SmoothApprox.lean`)**:
  - `continuousOn_gateauxDeriv_apply_of_isUniformlyGateauxDiffOn` proves strong-operator continuity `ContinuousOn (fun x ↦ D x u) U` for arbitrary real normed spaces `X` and `Y` assuming `IsOpen U`, `ContinuousOn f U`, and `IsUniformlyGateauxDiffOn f D U`.
  - `contDiffOn_and_hasFDerivAt_of_isUniformlyGateauxDiffOn` proves operator-norm continuity and `ContDiffOn ℝ 1 f U ∧ ∀ x ∈ U, HasFDerivAt f (D x) x` from `IsOpen U` and `IsUniformlyGateauxDiffOn f D U` when `[FiniteDimensional ℝ X]`.

---

### 2. $C^1$ Regularity in Local Johanis Smoothing on Infinite-Dimensional Separable Banach Spaces (Theorem 5.3, `td25.tex`, lines 1692–1701; Lemma 20, `td25.tex`, lines 1862–1869)

- **Compiled statements**: Theorem 5.3 (`td25.tex`, lines 1692–1701) states that for any separable Banach space $X$, Banach space $Y$, $Q \subseteq X$, $\varepsilon > 0$ with $Q_\varepsilon \neq \emptyset$, and Lipschitz mapping $f : Q \to Y$, there exists $g \in \mathrm{Lip}(Q_\varepsilon, Y) \cap C^1(Q_\varepsilon, Y)$ that is uniformly Gâteaux differentiable on $Q_\varepsilon$ with $\mathrm{Lip}(g) \le \mathrm{Lip}(f)$ and $\|g(x) - f(x)\|_Y \le \varepsilon$ on $Q_\varepsilon$ (deducing $g \in C^1(Q_\varepsilon, Y)$ at `td25.tex`, line 1829 from Lemma 19). Lemma 20 (`td25.tex`, lines 1862–1864) similarly states $g \in \mathrm{Lip}(Q, Y) \cap C^1(H, Y)$ for a separable Banach space $X$ when $H = B_X(E, \rho)$ admits a locally finite $C^1$ partition of unity, invoking Theorem 5.3 at line 1868.
- **Mathematical note**: On separable Banach spaces without a Fréchet differentiable bump/norm (such as $\ell^1$), the norm $x \mapsto \|x\|$ cannot be uniformly approximated by any Fréchet differentiable or $C^1$ function, even though Johanis's integral convolution produces a Lipschitz uniformly Gâteaux differentiable approximation (`johanis2003approximation`, Proposition 3 and Theorem 5). In Section 4 of `td25.tex`, Lemma 20 is applied solely when $X$ is finite-dimensional (`td25.tex`, line 1526), where the $C^1$ conclusion holds unconditionally.
- **Compiling counterexample (`Papers/arxiv_2504_04117/LocalJohanis.lean`)**: On $X = \ell^1 = \mathrm{lp}(\mathbb{N}, 1)$ and $Y = \mathbb{R}$, `not_exists_differentiable_approx_norm_ellOne` proves via Ekeland's variational principle (`TauCeti.completeSpace_iff_ekeland`) that for every $\varepsilon \in \mathbb{R}$, no globally Fréchet differentiable functional $g : \ell^1 \to \mathbb{R}$ satisfies $\|g(x) - \|x\|\| \le \varepsilon$ for all $x \in \ell^1$. Specializing to $Q = E = \ell^1$, $r = 2$, $\rho = 1$, and $\varepsilon = 1 / 8$, `not_exists_contDiffOn_johanis_ellOne` verifies all standing and local hypotheses of both Theorem 5.3 and Lemma 20 ($\ell^1$ is a separable Banach space, $x \mapsto \|x\|$ is $1$-Lipschitz on $Q$, $Q_{1/8} = H = \ell^1$ is nonempty, and $H = \ell^1$ admits the smooth Lipschitz locally finite partition of unity $\varphi_0 = 1$, $\varphi_{k+1} = 0$) while giving a counterexample to the existence of any $C^1$ approximation within $1 / 8$.
- **Proved formulations (`Papers/arxiv_2504_04117/LocalJohanis.lean`)**:
  - `exists_uniformlyGateauxDiffOn_lipschitzOnWith_interiorShrink` proves Theorem 5.3 on arbitrary separable real Banach spaces `X` and real Banach spaces `Y` up to uniform Gâteaux differentiability (`IsUniformlyGateauxDiffOn g D (interiorShrink Q ε)`), Lipschitz constant preservation `LipschitzOnWith K g (interiorShrink Q ε)`, and uniform error `‖g x - f x‖ ≤ ε`.
  - `exists_contDiffOn_lipschitzOnWith_interiorShrink` (including both `ContDiffOn ℝ 1 g (interiorShrink Q ε)` and `IsUniformlyGateauxDiffOn g (fderiv ℝ g) (interiorShrink Q ε)`) and `exists_contDiffOn_around_set_of_lipschitzOnWith` prove the full $C^1$ conclusions of Theorem 5.3 and Lemma 20 when `[FiniteDimensional ℝ X]`.

## Source & Attribution

- **Title**: *Extreme non-differentiability of typical Lipschitz mappings*
- **Author(s)**: Michael Dymond, Olga Maleva
- **Copyright**: Copyright © 2025 Michael Dymond, Olga Maleva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.04117 (`arXiv:2504.04117`, version `arXiv:2504.04117v1`, submitted 2025-04-05); DOI: https://doi.org/10.1017/fms.2026.10236; *Forum of Mathematics, Sigma* 14 (2026) e93
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and mathematical remark in `td25.tex` (`arXiv:2504.04117v1`) is formalized inside `namespace Papers.arxiv_2504_04117` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero conditional conjecture hypotheses.

### Formalization Notes on Section 5 ($C^1$ Smoothing vs. Uniform Gâteaux Differentiability)

In Section 5 of `td25.tex`, Lemma 19, Theorem 5.3, and Lemma 20 state $C^1$ smoothness conclusions on general (separable) Banach spaces $X$. On $X = \ell^1$, uniform Gâteaux differentiability does not imply Fréchet differentiability or $C^1$ smoothness, and by Ekeland's variational principle no Fréchet differentiable functional uniformly approximates $x \mapsto \|x\|$. Both main theorems of the paper (Theorem 1.1 and Theorem 1.2) are unaffected, as Section 4 invokes Lemma 20 exclusively when $X$ is finite-dimensional (`td25.tex`, line 1526). In `SmoothApprox.lean` and `LocalJohanis.lean`, we prove:

1. Strong-operator continuity of the Gâteaux derivative for continuous uniformly Gâteaux differentiable mappings on general normed spaces (`continuousOn_gateauxDeriv_apply_of_isUniformlyGateauxDiffOn`) and uniform Gâteaux local Johanis smoothing on general separable Banach spaces (`exists_uniformlyGateauxDiffOn_lipschitzOnWith_interiorShrink`);
2. Full $C^1$ upgrades when `X` is finite-dimensional without assuming continuity of $f$ (`contDiffOn_and_hasFDerivAt_of_isUniformlyGateauxDiffOn`, `exists_contDiffOn_lipschitzOnWith_interiorShrink`, `exists_contDiffOn_around_set_of_lipschitzOnWith`);
3. Compiling genuine-carrier counterexamples on $\ell^1$ (`uniformGateauxEllOneCounterexample`, `not_contDiffOn_one_uniformGateauxEllOneCounterexample`, `not_exists_differentiable_approx_norm_ellOne`, `not_exists_contDiffOn_johanis_ellOne`).

Full details are recorded in `## Formalization Notes`.

## Main Results

- **Extreme non-differentiability at a typical point** (`mem_residual_typical_nonsep`, Theorem 1.1): for any real normed space `X`, real Banach space `Y`, separable subspace `W : Submodule ℝ (X →L[ℝ] Y)`, bounded `Q ⊆ X`, and `E ⊆ interior Q`, a comeagre set of `f : LipOneMap Q Y` has `{x : E | (W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x}` residual in `E`.
- **Euclidean unit-cube corollary** (`mem_residual_nondiff_unitCube`, Corollary 5): for `d ≥ 1` and arbitrary `S ⊆ (0, 1)^d`, a typical `f ∈ LipOneMap ([0, 1]^d) ℝ` fails to be differentiable at residually many points of `S`.
- **Everywhere extreme non-differentiability on $F_\sigma$ purely unrectifiable sets** (`mem_residual_typical_nondiff`, Theorem 1.2): for any finite-dimensional real normed Borel space `X`, real Banach space `Y`, separable subspace `W : Submodule ℝ (X →L[ℝ] Y)`, bounded `Q ⊆ X`, and $F_\sigma$ (`IsGδ Eᶜ`) purely `1`-unrectifiable set `E ⊆ interior Q`, a comeagre set of `f : LipOneMap Q Y` satisfies `(W : Set (X →L[ℝ] Y)) ∩ Metric.closedBall 0 1 ⊆ approxDerivSetOn Q f x` at every `x ∈ E`.
- **Planar-to-$\ell^2$ joint non-vacuity witness** (`exists_lipOneMap_planarEllTwo_extreme_nondiff`): instantiates `mem_residual_typical_nondiff` on `X = EuclideanSpace ℝ (Fin 2)`, `Y = lp (fun _ : ℕ ↦ ℝ) 2`, `W = ⊤`, `Q = Metric.closedBall 0 2`, and an infinite non-closed $F_\sigma$ purely `1`-unrectifiable set `planarEllTwoWitnessSet`, producing an explicit `f : LipOneMap Q (lp (fun _ : ℕ ↦ ℝ) 2)` whose approximate derivative set equals the full unit operator ball at every point of `planarEllTwoWitnessSet`.

## Module Map

| Module | Contents (`td25.tex` correspondence) |
|:--- |:--- |
| `Papers/arxiv_2504_04117/TypicalPoint.lean` | `LipOneMap`, `approxDerivSet` / `approxDerivSetOn` (equation (2.1)), Lemma 1, Lemma 2 + dual-sphere and $-\|x\|$ remarks, Lemma 7, Lemma 8, Lemma 9, Theorem 1.1, Corollary 5 |
| `Papers/arxiv_2504_04117/SteepAndCyl.lean` | Cylindrical projection constant `cylConstant` (Section 4 definition and remark, Lemma 25) and one-direction steep functions (Lemma 10) |
| `Papers/arxiv_2504_04117/CompactPurelyUnrectifiable.lean` | Uniform cone-curve length control around compact purely `1`-unrectifiable sets (Theorem C.1) |
| `Papers/arxiv_2504_04117/PrescribedDerivMap.lean` | Globally Lipschitz perturbations with prescribed approximate derivative (Lemma 12) |
| `Papers/arxiv_2504_04117/PrescribedDeriv.lean` | $C^1$ smoothing of prescribed-derivative maps (Lemma 13) and cutoff-weighted perturbations (Lemma 14) |
| `Papers/arxiv_2504_04117/PrescribedDerivSeq.lean` | Uniform derivative approximation (Lemma 15), iterative perturbation sequence (Lemma 16), and Banach–Mazur game step (Lemma 17) |
| `Papers/arxiv_2504_04117/PurelyUnrectifiableNondiff.lean` | Surjective isometry `LipOneMap.restrictClosureEquiv`, compact and $F_\sigma$ everywhere extreme non-differentiability (Theorem 1.2), and $\mathbb{R}^2 \to \ell^2$ witness |
| `Papers/arxiv_2504_04117/SmoothApprox.lean` | `smoothLipschitzApprox` (Section 5 smooth Lipschitz approximation class), `partitionOfUnityApprox` (Lemma 18), `IsUniformlyGateauxDiffOn` (Section 5 uniform Gâteaux differentiability definition, Lemma 19), and $\ell^1$ counterexample |
| `Papers/arxiv_2504_04117/LocalJohanisApprox.lean` | Interior $\varepsilon$-shrinking `interiorShrink` (Section 5 interior shrinking $Q_\varepsilon$) and finite-dimensional mollification helpers |
| `Papers/arxiv_2504_04117/LocalJohanis.lean` | Local Johanis theorem (Theorem 5.3), local smoothing around a set (Lemma 20), and Ekeland $\ell^1$ counterexample |
| `Papers/arxiv_2504_04117/Appendix.lean` | Appendices A, B, and C.3–C.5 (Lemma 21, Corollary 22, Lemma 23, Theorem B.1, Lemma 24, Theorem B.2, Lemma 26, open-neighborhood remark, Lemma 28) |

## Shared Upstream Foundations

- `PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable`: `MeasureTheory.PurelyUnrectifiable`
- `PaperLib.Topology.Baire.BanachMazurGame`: `TopologicalSpace.mem_residual_of_ball_strategy`, `Metric.exists_iInter_ball_eq_singleton_of_closedBall_subset`
- `PaperLib.Analysis.Calculus.Gateaux`: `HasGateauxDerivAt`, `GateauxDifferentiableAt`, `gateauxDeriv`
- `PaperLib.Analysis.Convex.LowerDiniSubgradient`: `lowerDiniDeriv`, `lowerDiniSubdiff`
- `PaperLib.Analysis.Normed.AnnulusInterpolation`: `annulusInterp`, `exists_annulusInterp`
- `PaperLib.Topology.MetricSpace.SeparatedSet`: `Metric.IsSeparatedBy`, `Metric.IsUniformlySeparated`
- `PaperLib.Analysis.Variational.Ekeland`: `TauCeti.completeSpace_iff_ekeland`
