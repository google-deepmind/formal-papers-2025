# Solving a Nonlinear Eigenvalue Equation in Quantum Information Theory: A Hybrid Approach to Entanglement Quantification (`arXiv:2511.11300v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 3.3, lines 348–358, Eq. (22) (`main.tex`) — Local phase equivariance in Banach contraction of $\mathcal{F}$**:
   - **Source statement**: Section 3.3 states that if the optimal factor tuple $\{\lvert\phi_i^*\rangle\}$ is an isolated fixed point and the normalized update map $\mathcal{F}$ (Eqs. (13) and (21)) satisfies
     $$\|\mathcal{F}(\{\lvert\phi_i\rangle\}) - \mathcal{F}(\{\lvert\phi_i^*\rangle\})\| \le \kappa\,\|\{\lvert\phi_i\rangle\} - \{\lvert\phi_i^*\rangle\}\|, \qquad 0 \le \kappa < 1,$$
     on a neighborhood of $\{\lvert\phi_i^*\rangle\}$, then Banach's fixed-point theorem yields local convergence of iterates to $\{\lvert\phi_i^*\rangle\}$.
   - **Note**: Over complex Hilbert spaces, each reduced operator $M_i(\{\lvert\phi_j\rangle\}_{j \neq i})$ is invariant under independent unit-modulus phase factors $u_j \in \mathbb{C}$ ($\lvert u_j\rvert = 1$) and $\mathbb{C}$-linear in $\lvert\phi_i\rangle$, so $\mathcal{F}$ is equivariant under the local $U(1)^N$ action $(u_1 \lvert\phi_1\rangle, \dots, u_N \lvert\phi_N\rangle)$ (`Papers.arxiv_2511_11300.reducedOp_unit_smul`, `Papers.arxiv_2511_11300.fixedPointMap_unit_smul`). Every fixed point with a nonzero slot therefore lies in a continuous $U(1)$ orbit of fixed points inside any ball of radius $r > 0$ (`Papers.arxiv_2511_11300.exists_unit_phase_fixedPoint_in_closedBall`), and raw-norm contractivity with $\kappa < 1$ is uninhabited for $r > 0$ whenever the index set is nonempty and at least one factor space is nontrivial — both on `Metric.closedBall φStar r` (`Papers.arxiv_2511_11300.not_fixedPointMap_contractive_closedBall`) and on the normalized product manifold `{φ | IsUnitFactorTuple φ} ∩ Metric.closedBall φStar r` (`Papers.arxiv_2511_11300.not_fixedPointMap_contractive_unitFactorTuple`).
   - **Counterexample on intended domain**: `Papers.arxiv_2511_11300.not_fixedPointMap_contractive_ghz3State` in `Papers/arxiv_2511_11300/Convergence.lean` instantiates this on the normalized three-qubit entangled benchmark state `ghz3State` and its closest product state `fun _ : Fin 3 ↦ qubitKet0`, proving that for every $r > 0$ and $\kappa < 1$, raw-norm $\kappa$-contractivity fails on both `{φ | IsUnitFactorTuple φ} ∩ Metric.closedBall (fun _ ↦ qubitKet0) r` and `Metric.closedBall (fun _ ↦ qubitKet0) r`.
   - **Formalization repair**: In `Papers/arxiv_2511_11300/Convergence.lean`, `fixedPointMap_mapsTo_closedBall`, `fixedPointMap_unique_in_closedBall`, `norm_iterate_fixedPointMap_sub_le`, and `tendsto_iterate_fixedPointMap` state local Banach contraction on an $\mathcal{F}$-invariant phase-gauge slice neighborhood `S ∩ Metric.closedBall φStar r` (`Set.MapsTo (fixedPointMap ψ) (S ∩ Metric.closedBall φStar r) S`), fixing the local $U(1)^N$ phase gauge. Non-vacuity on an entangled multipartite state is proved in `Papers.arxiv_2511_11300.tendsto_iterate_fixedPointMap_ghz3State_perturbed` for `ghz3State` around `fun _ ↦ qubitKet0` on `realQubitSlice` with radius $r = 1/3$, contraction factor $\kappa = 3/4$, and distinct unit-norm initial tuple `ghz3InitialPerturbed`.

2. **Section 3.4, lines 436 and 441, Fig. 1 (`main.tex`, `arXiv:2511.11300v1`) — Reduced-density expectation $\langle\phi_A\vert\rho_A\vert\phi_A\rangle$ equals $\lambda_1^2$ rather than $\lambda_1$**:
   - **Source statement**: Section 3.4 (line 436) states that Figure 1 (`bipartite_convergence.pdf`) plots the estimated overlap $\langle \phi_A^{(k)} \vert \rho_A \vert \phi_A^{(k)} \rangle$ for the bipartite Schmidt state with coefficients $(0.8, 0.6, 0)$ and states (lines 436, 441) that this estimate approaches the dominant (largest) Schmidt coefficient ($\lambda_1 = 0.8$).
   - **Note**: For a bipartite Schmidt state $\lvert\psi\rangle = \sum_k \lambda_k \lvert u_k\rangle \otimes \lvert v_k\rangle$, the reduced density operator $\rho_A = \mathrm{Tr}_B(\lvert\psi\rangle\langle\psi\rvert)$ has eigenvalues $\lambda_k^2$ (`Papers.arxiv_2511_11300.reducedDensityA_schmidtState_apply`), so the maximal unit-vector Rayleigh quotient $\max_{\|\phi_A\|=1} \langle\phi_A\vert\rho_A\vert\phi_A\rangle$ equals the *squared* dominant Schmidt coefficient $\lambda_1^2 = \Lambda_{\max}^2$ (`Papers.arxiv_2511_11300.re_inner_reducedDensityA_schmidtState_le`), matching the asymptote $0.64 = (0.8)^2$ actually plotted in Figure 1 rather than $\lambda_1 = 0.8$.
   - **Concrete witness**: `Papers.arxiv_2511_11300.qutritSchmidtState_reducedDensityA_benchmark` in `Papers/arxiv_2511_11300/Stationarity.lean` proves for `qutritSchmidtState (4 / 5) (3 / 5) 0` that $\langle\lvert 0\rangle, \rho_A\lvert 0\rangle\rangle = 16/25$, that $\mathrm{Re}\langle\phi_A, \rho_A\phi_A\rangle \le 16/25$ for every normalized $\phi_A$, and that $16/25 \neq \Lambda_{\max} = 4/5$.
   - **Formalization repair**: `Papers/arxiv_2511_11300/Stationarity.lean` proves both the exact maximum overlap $\Lambda_{\max} = \max_k \lambda_k$ (`bipartiteMaxOverlap_schmidtState_eq_sup`, `qutritSchmidtState_benchmark`, yielding $\Lambda_{\max} = 4/5$ and $E_G = 9/25$) and the exact reduced-density linear eigenvalue reduction $\rho_A u_k = \lambda_k^2 u_k$ with maximum Rayleigh quotient $\lambda_1^2 = 16/25$.

## Source & Attribution

- **Title**: *Solving a Nonlinear Eigenvalue Equation in Quantum Information Theory: A Hybrid Approach to Entanglement Quantification*
- **Author(s)**: Abrar Ahmed Naqash, Fardeen Ahmad Sofi, Mohammad Haris Khan, Sundus Abdi
- **Copyright**: Copyright © 2025 Abrar Ahmed Naqash, Fardeen Ahmad Sofi, Mohammad Haris Khan, Sundus Abdi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11300 (`arXiv:2511.11300v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, derivations, lemmas, analytical benchmark evaluations, and algorithmic
convergence guarantees in `arXiv:2511.11300v1` are formalized inside
`namespace Papers.arxiv_2511_11300` and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axiomatized theorems or open-conjecture
hypotheses.

Empirical floating-point trajectory plots and random-seed iteration counts reported in Figures 1--4
and Table 1 illustrate numerical runs of Algorithm 1; the formalization captures Algorithm 1 itself
(`hybridGMESolver`), its stopping and monotonicity guarantees, the monotone Gauss--Seidel block
ascent and limit-point stationarity theorem (Lemma 3.1, packaged in
`monotone_block_ascent_and_stationarity`), invariant phase-slice local Banach contraction
convergence (resolving the complex $U(1)^N$ phase-gauge symmetry in Eq. 22; see `## Formalization Notes`), exact
first-order operator derivatives and tangent-space linearization (Eqs. 15--20), and exact proofs of
all theoretical overlap, reduced-density Rayleigh quotient, and entanglement values
($\Lambda_{\max} = 4/5$, $\Lambda_{\max}^2 = 16/25$, and $E_G = 9/25$ for the $(0.8, 0.6, 0)$
Schmidt state; $\Lambda_{\max}^2 = 1/2$ and $E_G = 1/2$ for $\mathrm{GHZ}_N$ and $\mathrm{GHZ}_3$;
and $\Lambda_{\max}^2 = 4/9$ and $E_G = 5/9 > 1/2$ for $W_3$).

## Module Map

| Module | Source Coverage | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2511_11300/Defs.lean` | Sec. 2 (Eqs. 1--7, 10--11, 13), Sec. 3.2 (Eq. 21) | Unit-norm factor tuples, multipartite and bipartite overlaps, $\Lambda_{\max}$ and $E_G$, Lagrangians, partial contractions, positive semidefinite reduced operators $M_A, M_B, M_i$, stationarity predicates, and fixed-point map $\mathcal{F}$. |
| `Papers/arxiv_2511_11300/Stationarity.lean` | Abstract, Sec. 2 (Eqs. 3--14), Sec. 3.4 (Eq. 23, Fig. 1) | Basis-independent partial-trace operators and identities for $M_A, M_B, M_i$, real Fréchet variational equivalence of Lagrangians with coupled nonlinear eigenvalue equations, equal-multiplier identity $\lambda_i = \Lambda^2$, existence and fixed-point invariance of closest separable states, faithfulness $E_G(\psi) = 0 \iff \text{product state}$, ordered and unordered Schmidt overlap maxima ($\Lambda_{\max} = \max_k \lambda_k$), reduced-density operator $\rho_A = \mathrm{Tr}_B(\lvert\psi\rangle\langle\psi\rvert)$ linear eigenvalue reduction ($\rho_A u_k = \lambda_k^2 u_k$), and the two-qutrit $(4/5, 3/5, 0)$ benchmark. |
| `Papers/arxiv_2511_11300/Linearization.lean` | Sec. 3.1--3.2 (Eqs. 15--20) | Perturbative factor ansatz, $O(\varepsilon)$ normalization, parallel and tangent projectors $Q_i, P_i$, exact $\varepsilon = 0$ derivatives of perturbed partial contractions and reduced operators (`hasDerivAt_partialContraction_perturbed`, `hasDerivAt_reducedOpCLM_perturbed`, `perturbedEigenvalueResidual_zero_and_hasDerivAt`), equivalence of the full first-order eigenvalue equation with the tangent-space linear equation plus scalar shift $\Delta\lambda$, unique tangent solution for $\Lambda_0^2 > 0$, subsystem consistency of $\Delta\lambda$, and concrete `GHZ₃` non-vacuity witness (`ghz3State_firstOrder_witness`). |
| `Papers/arxiv_2511_11300/Convergence.lean` | Sec. 3.2--3.3 (Eqs. 21--22, Lemma 3.1), Sec. 3.6 (Algorithm 1) | Local $U(1)^N$ phase equivariance of $\mathcal{F}$, invariant phase-slice Banach contraction convergence (instantiated on $\mathrm{GHZ}_3$), single-block Cauchy--Schwarz optimality and unit-phase relation to Eq. 21, cyclic Gauss--Seidel monotone block ascent, objective convergence bounded by $1$, stationarity of every subsequential limit and cluster point (packaged in `monotone_block_ascent_and_stationarity` and witnessed on $\mathrm{GHZ}_3$), and `hybridGMESolver`. |
| `Papers/arxiv_2511_11300/Benchmarks.lean` | Sec. 3.5--3.6 (Eqs. 24--26, Table 1) | Exact GME, closest separable product states, nonlinear stationarity, and fixed-point invariance for $N$-qubit $\mathrm{GHZ}_N$ ($N \ge 2$), $\mathrm{GHZ}_3$, and $W_3$, plus $E_G(\mathrm{GHZ}_3) < E_G(W_3)$. |
| `Papers/arxiv_2511_11300.lean` | Full paper | Top-level umbrella re-exporting all modules. |

Shared mathematical prerequisites added in `PaperLib/`:
- `PaperLib/Analysis/InnerProductSpace/PiTensorProduct.lean`: canonical Hermitian/Euclidean inner
  product, pure-tensor norm multiplicativity, single-slot and binary isometric equivalences, partial
  slot contraction, and product orthonormal bases on finite indexed tensor products.
- `PaperLib/LinearAlgebra/TensorProduct/PartialTrace.lean`: coordinate-free right and left
  partial traces on module and Hilbert tensor products, universal trace duality, Kraus-sum
  expansions, positivity preservation, and rank-one pure-state contractions.
