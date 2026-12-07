# Integral Gains for Non-Autonomous Wazewski Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ivan Atamas, Sergey Dashkovskiy, and Vitalii Slynko, *"Integral gains for non-autonomous Wazewski systems"* (`arXiv:2503.09471v1`, `main.tex`).

## Source & Attribution

- **Title**: *Integral gains for non-autonomous Wazewski systems*
- **Author(s)**: Ivan Atamas, Sergey Dashkovskiy, Vitalii Slynko
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2503.09471 (`arXiv:2503.09471v1`); arXiv math.DS (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage & Repairs**: Every mathematical definition, characterization, theorem, corollary, and illustrative example in the compiled text (`main.tex`, lines 145–708) is formalized on canonical shared carriers (`ProperCone`, `ProperCone.innerDual`, `ProperCone.prodLp`, `ProperCone.secondOrderCone`, `ProperCone.positive`) over real Hilbert spaces (`WithLp 2 (H₁ × H₂)`, `EuclideanSpace ℝ (Fin 2)`, `lp (fun _ : ℕ ↦ ℝ) 2`) and `Matrix (Fin 2) (Fin 2) ℝ`, with all paper-specific declarations scoped inside `namespace Papers.arxiv_2503_09471`. Where the source text contains formula, index, quantifier, regularity, or weight-choice discrepancies (backward evolution operator composition order, pointwise vs. $L^1_{\mathrm{loc}}$ a.e. Wazewski block conditions, off-diagonal integral-gain index notation, adjugate cofactor indices and tail supremum in $h_{ii}$, Step 3 $\gamma_i/\delta_i$ swap, Definition 2 and Theorem 1 uniform asymptotic stability hypotheses, Corollary 1 integrand placement and running norm, Example 1 weights and matrix entries, and Example 2 strict inequality), the formalization proves explicit counterexamples or disproofs in `Counterexamples.lean`, `CounterexamplesExtended.lean`, `Example1.lean`, and `Example2.lean`, and formalizes the sharp repaired results in full; see [Formalization Notes](#formalization-notes).
- **Figure & Prose Notes**:
  - In Example 2 (`main.tex` line 648), the TikZ illustration draws an extra horizontal segment `(1,1)--(2,1)` not present in the defining formula for $\psi(t)$ on `main.tex` lines 624–628 (which gives $\psi(t) = 0$ on $[0, 2)$); `pulsePsi` follows the analytical definition in lines 624–628.
  - Section VI (`Conclusions`, `main.tex` line 704) notes that the results apply to infinite-dimensional systems. This is instantiated explicitly in `Example2.lean` via `LorentzL2 := WithLp 2 (ℝ × lp (fun _ : ℕ ↦ ℝ) 2)` and the solid self-dual cone `ProperCone.secondOrderCone (lp (fun _ : ℕ ↦ ℝ) 2)` (`not_finiteDimensional_lorentzL2`, `pulseLorentz_mainTheorem_estimate`, `pulseLorentz_isAsymptoticallyStable`). Future-research remarks (unbounded PDE operators, $r > 2$ subsystems, nonlinear extensions) are informal discussion without claims to formalize.

## Module Map

Root re-export: [../arxiv_2503_09471.lean](Papers/arxiv_2503_09471/).

| Module | Contents & Key Declarations |
| :--- | :--- |
| [ConePreliminaries.lean](Papers/arxiv_2503_09471/ConePreliminaries.lean) | Cone-theoretic preliminaries on canonical `ProperCone ℝ H` and `ProperCone.innerDual`: integral membership (`intervalIntegral_mem_properCone`, `setIntegral_Ioi_mem_properCone`), generating/nonflat/normal cones (`IsGeneratingProperCone`, `IsNonflatCone`, `IsNormalProperCone`), Moreau orthogonal decomposition (`moreau_decomp_of_isSelfDual`, `isNonflatCone_one_of_isSelfDual`), Andô–Krein–Šmulian nonflatness (`exists_isNonflatCone_of_isGenerating`), `ProperCone.prodLp` generation, and `ProperCone.positive ℝ ℝ` properties (`isSelfDual_positive_real`). |
| [LinearEvolution.lean](Papers/arxiv_2503_09471/LinearEvolution.lean) | Locally Bochner-integrable systems (`IsLocBochnerIntegrableFrom`), Carathéodory Cauchy solutions (`IsCauchySolutionFrom`, `trajFrom`), evolution operator (`evolutionOp`, `evolutionOp_comp`, `continuousOn_evolutionOp`), and a.e. forward/backward derivatives (`ae_hasDerivAt_evolutionOp_fst`, `ae_hasDerivAt_evolutionOp_snd`). |
| [EvolutionBounds.lean](Papers/arxiv_2503_09471/EvolutionBounds.lean) | Cone-positive operators (`IsConePositiveOp`), Wazewski systems (`IsWazewskiSystem`), cone & whole-space stability predicates (`IsStableInCone`, `IsAsymptoticallyStableSystem`, repaired `IsUniformlyAsymptoticallyStableInCone`/`System`, literal `main.tex:186` `IsWeaklyUniformlyAsymptoticallyStableInCone`/`System`), `blockOp`, decoupled bounds (`IsDecoupledEvolutionBound`, `isDecoupledEvolutionBound_of_evolutionOp_ref`), and weights (`phiWeight`, `gWeight`, `IsAdmissibleWeight`). |
| [BlockWazewski.lean](Papers/arxiv_2503_09471/BlockWazewski.lean) | Coupled `2 × 2` block Wazewski characterizations: Duhamel–Picard sufficiency (`isWazewskiSystem_blockOp_of_decoupled_and_offDiag`), full `L¹_loc` a.e. equivalence (`isWazewskiSystem_blockOp_ae_iff`), and `ContinuousOn` pointwise specialization (`isWazewskiSystem_blockOp_iff`) via `ProperCone.proj` and Grönwall. |
| [CollatzContraction.lean](Papers/arxiv_2503_09471/CollatzContraction.lean) | `2 × 2` nonnegative Perron root formulas (`perronRoot_fin_two_eq`, `perronRoot_fin_two_lt_one_iff`, `spectralRadius_fin_two_lt_one_iff`), adjugate inverse positivity (`inv_one_sub_fin_two`, `inv_one_sub_nonneg`), and Collatz's generalized Banach contraction theorem (`IsCollatzContraction`, `IsCollatzContraction.existsUnique_fixedPoint`, `IsCollatzContraction.norm_fixedPoint_le`). |
| [IntegralGains.lean](Papers/arxiv_2503_09471/IntegralGains.lean) | Weighted suprema (`weightedSup`), integral gains (`integralGainDiag`, `integralGainOff`, `integralGainMatrix`), and exact adjugate upper-bound functions (`hDiag₁`, `hDiag₂`, `hOff`, `hBound`). |
| [LyapunovAdmissible.lean](Papers/arxiv_2503_09471/LyapunovAdmissible.lean) | Integral-gain admissibility (`IsIntegralGainAdmissible`), domain restriction (`restrict_admissible_data`), operator-conjugation norm bounds (`norm_conj_op_le`), and continuity of conjugated evolution-operator Bochner integrals (`conjugate_setIntegral_Ioi_props`). |
| [LyapunovCouplingOps.lean](Papers/arxiv_2503_09471/LyapunovCouplingOps.lean) | Uncoupled diagonal and off-diagonal Lyapunov integral operators (`diagUncoupledInt`, `offDiagLyapunovInt`), shared coupling estimate (`diagCouplingInt_core`), continuity, norm bounds (`offDiagLyapunovInt_props_weighted`), and cone positivity (`isConePositiveOp_offDiagLyapunovInt`, `diagUncoupledInt_conePos`). |
| [LyapunovFixedPoint.lean](Papers/arxiv_2503_09471/LyapunovFixedPoint.lean) | Unscaled operator helpers (`unscaleOp`), coupled diagonal integral operators (`diagCouplingInt₁`, `diagCouplingInt₂`), Collatz contraction operator (`collatzLyapunovOp`, `isCollatzContraction_collatzLyapunovOp_loc`), and coupling cone positivity (`diagCouplingInt₁_conePos`, `diagCouplingInt₂_conePos`). |
| [LyapunovOperators.lean](Papers/arxiv_2503_09471/LyapunovOperators.lean) | Collatz fixed-point construction of `lyapunovOp11`, `lyapunovOp22`, `lyapunovOp12` solving (19) (`lyapunovOp11_eq_integral`, `lyapunovOp22_eq_integral`, `lyapunovOp12_eq_integral`), cone positivity (`isConePositiveOp_lyapunovOp11`, `isConePositiveOp_lyapunovOp22`, `isConePositiveOp_lyapunovOp12`), norm bounds (`norm_lyapunovOp11_le`, `norm_lyapunovOp22_le`, `norm_lyapunovOp12_le`), and quadratic coercivity (`lyapunovOp11_inner_ge`, `lyapunovOp22_inner_ge`). |
| [MainTheorem.lean](Papers/arxiv_2503_09471/MainTheorem.lean) | Quadratic Lyapunov functional (`lyapunovQuadForm`, `integralGainLyapunov`), two-sided estimates (`integralGainLyapunov_le`, `integralGainLyapunov_ge`), AC dissipation identity (`integralGainLyapunov_traj_ac_and_ae_hasDerivAt`), Grönwall decay (`integralGainLyapunov_traj_le_exp`), cone bound (`norm_trajFrom_cone_le`), and Theorem 1 quantitative whole-space estimate (`mainTheorem_estimate`, `mainTheorem_estimate_selfadjoint`). |
| [StabilityCriteria.lean](Papers/arxiv_2503_09471/StabilityCriteria.lean) | Theorem 1 stability (`mainTheorem_stable`), asymptotic stability (`mainTheorem_asymptoticallyStable`), repaired uniform asymptotic stability with uniform attractivity (`mainTheorem_uniformlyAsymptoticallyStable`), Corollary 1 criteria (`corollaryWeight`, `corollary_tail_asymptotic_stability`, `corollary_stable_of_tendsto`, `corollary_asymptotic_stability_of_tendsto`), and stability witness (`overshoot_gain_stability_witness`). |
| [Example1.lean](Papers/arxiv_2503_09471/Example1.lean) | Section IV Karafyllis–Tsinias system (`karafyllisBlockOp`), Wazewski comparison (`karafyllisComparisonBlockOp`, `karafyllis_comparison_abs_le`), compiled-source disproofs (`karafyllis_paper_weights_not_admissible`, `karafyllis_paper_matrix_discrepancy`), repaired asymptotic stability (`karafyllis_repaired_admissible`, `karafyllis_asymptoticallyStable`), and non-uniformity (`karafyllis_not_uniformlyStable`). |
| [Example2.lean](Papers/arxiv_2503_09471/Example2.lean) | Section V unbounded pulse system (`pulsePsi`, `pulseBlockOp`), strict upper bound (`integralGainMatrix_pulse_lt_pulseGainUpperMatrix`), gap constancy, limit matrix `pulseGainLimitMatrix`, stability threshold (`pulse_asymptoticallyStable`), and infinite-dimensional `LorentzL2` instantiation (`pulseLorentzBlockOp`, `pulseLorentz_mainTheorem_estimate`, `pulseLorentz_isAsymptoticallyStable`). |
| [Counterexamples.lean](Papers/arxiv_2503_09471/Counterexamples.lean) | Formal Counterexamples 1–3 on genuine Hilbert and matrix carriers (`backward_deriv_noncommuting_counterexample`, `adjugate_cofactor_swap_counterexample`, `finite_horizon_g_sup_counterexample`). |
| [CounterexamplesExtended.lean](Papers/arxiv_2503_09471/CounterexamplesExtended.lean) | Formal Counterexamples 4–6 covering uniform asymptotic stability (`uniform_asymptotic_stability_counterexample`), pointwise `L¹_loc` Wazewski conditions (`wazewski_pointwise_l1loc_counterexample`), and Corollary 1 integrand placement and finite-horizon norm (`corollary_integrand_placement_counterexample`). |

## Verification

From the repository root (covering `Papers.arxiv_2503_09471` and all 16 submodules: `ConePreliminaries`, `LinearEvolution`, `EvolutionBounds`, `BlockWazewski`, `CollatzContraction`, `IntegralGains`, `LyapunovAdmissible`, `LyapunovCouplingOps`, `LyapunovFixedPoint`, `LyapunovOperators`, `MainTheorem`, `StabilityCriteria`, `Example1`, `Example2`, `Counterexamples`, `CounterexamplesExtended`):

```bash
TARGETS=(
  'Papers.arxiv_2503_09471'
  'Papers.arxiv_2503_09471.ConePreliminaries'
  'Papers.arxiv_2503_09471.LinearEvolution'
  'Papers.arxiv_2503_09471.EvolutionBounds'
  'Papers.arxiv_2503_09471.BlockWazewski'
  'Papers.arxiv_2503_09471.CollatzContraction'
  'Papers.arxiv_2503_09471.IntegralGains'
  'Papers.arxiv_2503_09471.LyapunovAdmissible'
  'Papers.arxiv_2503_09471.LyapunovCouplingOps'
  'Papers.arxiv_2503_09471.LyapunovFixedPoint'
  'Papers.arxiv_2503_09471.LyapunovOperators'
  'Papers.arxiv_2503_09471.MainTheorem'
  'Papers.arxiv_2503_09471.StabilityCriteria'
  'Papers.arxiv_2503_09471.Example1'
  'Papers.arxiv_2503_09471.Example2'
  'Papers.arxiv_2503_09471.Counterexamples'
  'Papers.arxiv_2503_09471.CounterexamplesExtended'
)
lake build "${TARGETS[@]}"
lake exe runLinter --no-build "${TARGETS[@]}"
lake exe module-system "${TARGETS[@]}"
for m in "${TARGETS[@]}"; do lake exe axioms --module "$m"; done
```

## Formalization Notes

The following discrepancies between the compiled LaTeX source (`main.tex`, `arXiv:2503.09471v1`) and the rigorous mathematical statements were identified during formalization. Each discrepancy is witnessed by a compiling formal counterexample or disproof under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2503_09471`, together with the sharp repaired formulation used throughout the downstream proofs.

### 1. Operator Composition Order in Backward Evolution Derivative (`main.tex` line 166, equation (3))

- **Source statement**: Line 166 writes $\frac{\partial}{\partial s}\Omega(t, s) = -A(s)\Omega(t, s)$.
- **Discrepancy**: For non-commuting bounded operators $A(t)$ on a Hilbert space $\mathcal{H}$, differentiating the identity $\Omega(t, s)\Omega(s, t_0) = \Omega(t, t_0)$ with respect to $s$ yields $\frac{\partial}{\partial s}\Omega(t, s) = -\Omega(t, s)A(s)$.
- **Formal witness**: `Papers.arxiv_2503_09471.backward_deriv_noncommuting_counterexample` (`Counterexamples.lean`) exhibits a smooth `2 × 2` system on `EuclideanSpace ℝ (Fin 2)` with `HasDerivAt (fun s ↦ evolutionOp A 1 s) (-(evolutionOp A 1 0 ∘L A 0)) 0` and `-(evolutionOp A 1 0 ∘L A 0) ≠ -(A 0 ∘L evolutionOp A 1 0)`.
- **Repair**: `ae_hasDerivAt_evolutionOp_snd` (`LinearEvolution.lean`) proves `HasDerivAt (fun s ↦ evolutionOp A t s) (-(evolutionOp A t s ∘L A s)) s` for almost all $s \ge \tau$.

### 2. Pointwise vs. Almost-Everywhere Wazewski Conditions for $L^1_{\mathrm{loc}}$ Systems (`main.tex` lines 146, 204–208, equation (7))

- **Source statement**: Line 146 assumes $A$ is locally Bochner integrable, and lines 204–208 assert the pointwise equivalence that the coupled block system is Wazewski on $[\tau, \infty)$ if and only if each diagonal subsystem is Wazewski and $A_{ij}(t) K_j \subseteq K_i$ ($i \ne j$) for all $t \ge \tau$.
- **Discrepancy**: Because altering an $L^1_{\mathrm{loc}}$ operator on a Lebesgue-null set (such as $\{1\}$) does not change its evolution operator $\Omega(t, s)$, pointwise necessity $A_{ij}(t) K_j \subseteq K_i$ for all $t \ge \tau$ fails without additional continuity; the exact $L^1_{\mathrm{loc}}$ characterization holds almost everywhere.
- **Formal witness**: `Papers.arxiv_2503_09471.wazewski_pointwise_l1loc_counterexample` (`CounterexamplesExtended.lean`) constructs a locally Bochner-integrable `2 × 2` block operator on `WithLp 2 (ℝ × ℝ)` with $A_{12}(t) = -\mathrm{id}$ at $t = 1$ and $0$ elsewhere, whose evolution operator is `1` everywhere (hence `IsWazewskiSystem`), while `IsConePositiveOp` fails for $A_{12}(1)$.
- **Repair**: `isWazewskiSystem_blockOp_ae_iff` (`BlockWazewski.lean`) proves the full $L^1_{\mathrm{loc}}$ equivalence with `∀ᵐ t ∂volume.restrict (Ici τ), IsConePositiveOp ...`, and `isWazewskiSystem_blockOp_iff` (`BlockWazewski.lean`) specializes it to the pointwise equivalence when the blocks are `ContinuousOn` on $[\tau, \infty)$.

### 3. Off-Diagonal Integral-Gain Index Notation (`main.tex` lines 248, equation (11), and 367)

- **Source statement**: Line 248 (equation (11)) labels the expression with outer weight $\omega_i(t)\beta_i^2(t)$, middle factor $\alpha_i(s)\|A_{ji}(s)\|\beta_j(s)$, and inner integrand $\alpha_i(p)\alpha_j(p)\|A_{ji}(p)\|/\omega_j(p)$ as $\pi_{ji}(t_0)$, and line 367 writes $\pi_{12}(t_0)$ in the $(2, 1)$ entry of $\Pi(t_0)$ (whereas line 399 writes $\pi_{21}(t_0)$ and line 423 uses $\pi_{21}(t_0)$ in $h_{22}(t, t_0)$).
- **Discrepancy**: Because the outer weight $\omega_i(t)$ normalizes $P_{ii}$ and the inner weight $\omega_j(p)$ normalizes $P_{jj}$, the gain on line 248 is the $(i, j)$ entry $\pi_{ij}(t_0)$ (mapping the $j$-th component bound to the $i$-th component in $(I - \Pi(t_0))^{-1}$), and $\Pi(t_0)$ is not symmetric ($\pi_{12}(t_0) \neq \pi_{21}(t_0)$ in general).
- **Formal witness**: `Papers.arxiv_2503_09471.karafyllis_paper_matrix_discrepancy` (`Example1.lean`) verifies that for $\omega_1(t) = 1$, $\omega_2(t) = (1 + t)^2$, $A_{12}(t) = a_1 e^{-t}\mathrm{id}$, and $A_{21}(t) = a_2(1 + t)\mathrm{id}$ ($a_1, a_2 \neq 0$, $K > 0$), `integralGainOff ω₁ ω₂ ... A₂₁ t₀` (entry `(0, 1)`, $\pi_{12}(t_0)$) equals $a_2^2 / (K + 1)$, which is distinct from the `(1, 0)` entry (`integralGainOff ω₂ ω₁ ... A₁₂ t₀`, $\pi_{21}(t_0)$).
- **Repair**: `integralGainOff` and `integralGainMatrix` (`IntegralGains.lean`) place `integralGainOff ω₁ ω₂ ... A₂₁ t₀` ($\pi_{12}(t_0)$) at `(0, 1)` and `integralGainOff ω₂ ω₁ ... A₁₂ t₀` ($\pi_{21}(t_0)$) at `(1, 0)`.

### 4. Adjugate Cofactors, Finite-Horizon Supremum in $h_{ii}(t, t_0)$, and Step 3 Weight Swap (`main.tex` lines 271–273, 410–425, and 469)

- **Source statement**: Lines 272–273 and 410–425 write $(1 - \pi_{11}(t_0))$ in the first component $h_{11}(t, t_0)$ and $(1 - \pi_{22}(t_0))$ in $h_{22}(t, t_0)$ (and line 414 writes $\|g_2\|_{\omega_1,T}$ in place of $\|g_2\|_{\omega_2,T}$), and use the finite-horizon weighted norm $\|g_i\|_{\omega_i, t} = \max_{r \in [t_0, t]} \omega_i(r)g_i(r)$. Additionally, Step 3 (`main.tex` line 469) displays $\delta_i^2(t)\int_t^\infty q_i(s)\gamma_i^2(s)\,ds$ in place of $\varphi_i(t) = \gamma_i^2(t)\int_t^\infty q_i(s)\delta_i^2(s)\,ds$ from (9) (`main.tex` line 224).
- **Discrepancies**:
  1. Multiplying by $(I - \Pi(t_0))^{-1} = (1 - \operatorname{tr}\Pi(t_0) + \det\Pi(t_0))^{-1}\begin{pmatrix} 1 - \pi_{22}(t_0) & \pi_{12}(t_0) \\ \pi_{21}(t_0) & 1 - \pi_{11}(t_0) \end{pmatrix}$ (correctly written in lines 395–401) puts $(1 - \pi_{22}(t_0))$ in $h_{11}$ and $(1 - \pi_{11}(t_0))$ in $h_{22}$.
  2. Applying Collatz's contraction theorem on $C_b([t_0, \infty); \mathcal{L}(\mathcal{H}_i))$ bounds $\|P_{ii}\|_{\omega_i, \infty} = \sup_{r \ge t_0} \omega_i(r)\|P_{ii}(r)\|$ by the global tail supremum $\sup_{r \ge t_0} \omega_i(r)g_i(r)$, not the finite-horizon supremum on $[t_0, t]$, because the integral equations (19) couple $P_{ii}(t)$ to $g_i(s)$ at all future times $s > t$.
  3. Line 414 mis-subscripts the weight on $g_2$ as $\omega_1$, and line 469 swaps $\gamma_i$ with $\delta_i$ relative to (9) (`main.tex` line 224) and the backward evolution bound `IsDecoupledEvolutionBound.norm_apply_ge`.
- **Formal witnesses**: `Papers.arxiv_2503_09471.adjugate_cofactor_swap_counterexample` (`Counterexamples.lean`) exhibits `P = [[9/10, 0], [0, 0]]` where the true component bound is `10` versus `1` from the swapped formula; `Papers.arxiv_2503_09471.finite_horizon_g_sup_counterexample` (`Counterexamples.lean`) solves (19) explicitly with a pulse weight `q` supported on `[3, 4]` and proves that the paper's finite-horizon bound at `t = 1` is strictly smaller than `‖P₁₁(1)‖`.
- **Repair**: `inv_one_sub_fin_two` (`CollatzContraction.lean`), `hDiag₁`, `hDiag₂` (`IntegralGains.lean`), `norm_lyapunovOp11_le`, `norm_lyapunovOp22_le` (`LyapunovOperators.lean`), and `phiWeight` / `integralGainLyapunov_ge` (`EvolutionBounds.lean`, `MainTheorem.lean`) use the exact adjugate cofactors, `weightedSup ωᵢ (gWeight qᵢ αᵢ βᵢ) t₀`, and exact (9) factors.

### 5. Uniform Asymptotic Stability in Definition 2 and Theorem 1 (`main.tex` lines 186–188 for Definition 2, and lines 289–290 for Theorem 1)

- **Source statement**: Definition 2 (`main.tex` lines 186–188) defines uniform asymptotic stability as uniform stability together with a $t_0$-independent $\eta > 0$ and pointwise limit $\lim_{t \to \infty}\|x(t; t_0, x_0)\| = 0$ (omitting uniform convergence $T(\varepsilon)$ across $t_0 \ge \tau$ and $\|x_0\| < \eta$), and Theorem 1 (`main.tex` lines 289–290) concludes uniform asymptotic stability from fixed-$t_0$ hypotheses $\inf_{t \ge t_0} \phi(t) > 0$, $\int_{t_0}^t q(s)/h(s, t_0)\,ds \to \infty$ as $t \to \infty$, and $\sup_{t_0 \ge \tau} h(t_0, t_0) < \infty$.
- **Discrepancy**: Any linear system that is uniformly stable and asymptotically stable automatically satisfies the literal line 186 condition (by homogeneity in $x_0$), even when the convergence time $T(t_0, \varepsilon)$ grows unboundedly with $t_0$; moreover, pointwise-in-$t_0$ $\inf_{t \ge t_0}\phi(t) > 0$ and $\int_{t_0}^t q(s)/h(s, t_0)\,ds \to \infty$ do not imply standard uniform attractivity ($\forall \varepsilon > 0,\,\exists T > 0,\,\forall t_0 \ge \tau,\,\forall x_0,\,\|x_0\| < \eta \implies \forall t \ge t_0 + T,\,\|x(t; t_0, x_0)\| < \varepsilon$), which requires uniform coercivity $\inf_{t \ge \tau}\phi(t) > 0$ together with either $\phi(t) \to \infty$ or a uniform window divergence $\forall M,\,\exists T \ge 0,\,\forall t_0 \ge \tau,\,\int_{t_0}^{t_0+T} q(s)/(2h(s,t_0))\,ds \ge M$.
- **Formal witness**: `Papers.arxiv_2503_09471.uniform_asymptotic_stability_counterexample` (`CounterexamplesExtended.lean`) constructs a decoupled Wazewski system from $\dot{x} = -\frac{1}{2(1+t)}x$ with $\phi(t) = 1$, $h(t, t_0) = 1$, $\Pi(t_0) = 0$, and $\int_{t_0}^t q(s)/h(s, t_0)\,ds \to \infty$ that satisfies both literal line 186 predicates (`IsWeaklyUniformlyAsymptoticallyStableInCone`, `IsWeaklyUniformlyAsymptoticallyStableSystem`), yet directly refutes `IsUniformlyAsymptoticallyStableInCone 0 B K` and `IsUniformlyAsymptoticallyStableSystem 0 B` (since `‖trajFrom B t₀ (toLp 2 (1, 0)) (2 * t₀ + 1)‖ = 1 / √2` for all $t_0 \ge 0$).
- **Repair**: `IsUniformlyAsymptoticallyStableInCone` and `IsUniformlyAsymptoticallyStableSystem` (`EvolutionBounds.lean`) include uniform attractivity, and `mainTheorem_uniformlyAsymptoticallyStable` (`StabilityCriteria.lean`) proves this full uniform asymptotic stability under uniform coercivity on $[\tau, \infty)$ and `Tendsto phiMin atTop atTop ∨ hunif_decay`.

### 6. Corollary 1 Integrand Placement and Running Norm (`main.tex` lines 525–526, 530–532, 550–552, Corollary 1)

- **Source statement**: Display (28) (lines 525–526) places $w(t)$ outside the inner $\int_t^\infty \alpha_1(s)\alpha_2(s)(\|A_{12}(s)\| + \|A_{21}(s)\|)\,ds$ integral, and lines 530–532 write $w(t)$ using the finite-horizon norm $\|g_i\|_{\omega_i, t}$.
- **Discrepancy**: As seen in lines 550–552 of the proof (`h_{12}(t, t₀) ≤ C β₁(t)β₂(t) ∫_t^∞ α₁(s)α₂(s) w(s) (‖A₁₂(s)‖ + ‖A₂₁(s)‖) ds`), bounding $h_{12}(t, t_0)$ requires $w(s)$ inside the $s$-integral and the tail supremum $\sup_{r \ge t_0^*} \omega_i(r)g_i(r)$ in $w$. Moving $w(s)$ outside to $w(t)$ can falsely make the outer-$w(t)$ divergence integral tend to $+\infty$ even when the true inner-$w(s)$ integral stays uniformly bounded on $[0, \infty)$, and the finite-horizon norm $\|g_i\|_{\omega_i, t}$ can stay strictly below `weightedSup ω_i g_i t_0`.
- **Formal witness**: `Papers.arxiv_2503_09471.corollary_integrand_placement_counterexample` (`CounterexamplesExtended.lean`) constructs an admissible Wazewski system with $r_\sigma(\Pi(t_0)) = 0$ and $\Pi(t_0) \to 0$ satisfying all side hypotheses of Corollary 1, proving both that the outer-$w(t)$ integral diverges to $+\infty$ while the inner-$w(s)$ integral is bounded above on $[0, \infty)$, and that `sSup ((fun r ↦ ω r * gWeight q α β r) '' Icc 0 (1 / 4)) < weightedSup ω (gWeight q α β) 0`.
- **Repair**: `corollaryWeight`, `corollary_tail_asymptotic_stability`, and `corollary_asymptotic_stability_of_tendsto` (`StabilityCriteria.lean`) follow the proof's inside-$s$ integrand and `t₀*`-tail supremum.

### 7. Example 1 Weights and Integral Gain Matrix (`main.tex` lines 589–594, Section IV)

- **Source statement**: For the Karafyllis–Tsinias system with $q_1(s) = q_2(s) = 1 + s$ (`main.tex` line 601), line 589 chooses $\omega_1(t) = 1$ and $\omega_2(t) = (1 + t)^2$, and lines 591–594 display
  $$\Pi(t_0) = \begin{pmatrix} \frac{2|a_1 a_2|}{9(K+2)}e^{-t_0}(3t_0 + 4) & \frac{(1+t_0)^2 a_1^2}{(K+2)(K+1)}e^{-2t_0} \\ \frac{a_2^2}{2(K+1)} & \frac{2|a_1 a_2|}{(K+1)(2K+1)}e^{-t_0} \end{pmatrix}.$$
- **Discrepancies**:
  1. Since $g_1(t) = \frac{t}{2} + \frac{3}{4}$ and $g_2(t) = \frac{t}{2K} + \frac{2K+1}{4K^2}$, both $\omega_1(t)g_1(t)$ and $\omega_2(t)g_2(t)$ grow unboundedly as $t \to \infty$, failing admissibility (`IsIntegralGainAdmissible`).
  2. With $\omega_1(t) = 1$ and $\omega_2(t) = (1 + t)^2$, the `(0, 1)` entry is $\pi_{12}(t_0) = \frac{a_2^2}{K+1}$ (whereas line 593 places $\frac{a_2^2}{2(K+1)}$, half the true value, in the `(1, 0)` position), and the `(1, 1)` diagonal entry grows proportionally to $(1 + t_0)e^{-t_0}$, strictly exceeding $\frac{2|a_1 a_2|}{(K+1)(2K+1)}e^{-t_0}$ for large $t_0$.
- **Formal witnesses**: `Papers.arxiv_2503_09471.karafyllis_paper_weights_not_admissible` and `Papers.arxiv_2503_09471.karafyllis_paper_matrix_discrepancy` (`Example1.lean`).
- **Repair**: Taking $\omega_1(t) = (1 + t)^{-3}$ and $\omega_2(t) = (1 + t)^{-1}$ ensures boundedness of all weighted suprema (`karafyllis_repaired_admissible`), gives $\Pi(t_0) \to \begin{pmatrix} 0 & c_{01} \\ 0 & 0 \end{pmatrix}$ with spectral radius $0 < 1$, and establishes global non-uniform asymptotic stability for all $a_1, a_2 \in \mathbb{R}$ and $K > 0$ (`karafyllis_asymptoticallyStable`, `karafyllis_not_uniformlyStable`).

### 8. Example 2 Strict Inequality vs. Equality in $\pi_{ij}(t)$ (`main.tex` lines 661–670, Section V)

- **Source statement**: Lines 661–670 write `=` between $\pi_{ij}(t)$ and the entries of the upper-bound matrix $\Pi_1^*(t_0)$ in lines 680–685.
- **Discrepancy**: On each active pulse $[n, n + 1/n)$ ($n \ge 2$), the same-pulse contribution to the nested integral averages to at most $1/2$, creating a strict factor $\le (1 + e^{-(\nu_1+\nu_2)})/2 < 1$ relative to the geometric-series bound in $\Pi_1^*(t_0)$. Thus strict inequality $\Pi(t_0)_{ij} < (\Pi_1^*(t_0))_{ij}$ holds for all $\nu_1, \nu_2, a_1, a_2 > 0$ and $t_0 \ge 0$.
- **Formal witness**: `Papers.arxiv_2503_09471.integralGainMatrix_pulse_lt_pulseGainUpperMatrix` (`Example2.lean`).
- **Repair**: `integralGainMatrix_pulse_le_pulseGainUpperMatrix` and `integralGainMatrix_pulse_lt_pulseGainUpperMatrix` verify the entrywise upper bound, and Perron-root monotonicity (`perronRoot_fin_two_mono_of_nonneg` via `Matrix.perronRoot_le_of_entrywise_le`) shows the limit matrix $\overline{\Pi}_1$ and stability condition remain valid (`pulse_asymptoticallyStable`).
