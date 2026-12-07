# Exponential Convergence of Multiagent Systems with Lack of Connection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
`arXiv:2510.11334v1` (`arXiv:2510.11334`, 13 October 2025) by Fabio Ancona, Mohamed Bentaibi, and
Francesco Rossi.

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing
`PE1st2ndArxiv.tex` (*Exponential convergence of multiagent systems
with lack of connection*, by Fabio Ancona, Mohamed Bentaibi, and Francesco Rossi,
`arXiv:2510.11334v1` / `arXiv:2510.11334`, 13 October 2025). Each item cites the compiled source
location, explains the underlying scaling identity, points to a compiling counterexample satisfying
all standing hypotheses of the paper, and cites the amended statement proved in
`Papers.arxiv_2510_11334`.

---

### 1. Rescaled Period $\tau = d^* T$ in Corollary 2 (lines 213–219)

* **Source location**: `PE1st2ndArxiv.tex`, Section 1, Corollary 2 (lines 213–219) and
  Section 3.3 proof (line 620), in `arXiv:2510.11334v1`.
* **Mathematical note**: In the proof of Corollary 2 (line 620), Proposition 6 and Proposition 7
  rescale time via $s = \overline{m} t$, transforming the $(T, \mu)$-connectivity graph into a
  $(\hat{T}, \hat{\mu})$-connectivity graph with $\hat{T} = T \overline{m}$ and
  $\hat{\mu} = \underline{m} \mu / \overline{m}$. Applying Theorem 1 to the rescaled system gives
  rescaled period $\hat{\tau} = d^* \hat{T} = d^* T \overline{m}$, rescaled transition offset
  $\hat{\delta} = -\frac{N}{2(N - 1)} \log C$, and rescaled envelope
  $\hat{\phi}(s) = C \exp\big(2 \frac{N - 1}{N} (\hat{\tau} - s)\big)$ on
  $[\hat{\tau} - \hat{\delta}, \hat{\tau}]$. Translating back via $s = \overline{m} t$ gives
  $\tau = \hat{\tau} / \overline{m} = d^* T$, $\delta = \hat{\delta} / \overline{m} =
  -\frac{N}{2(N - 1)\overline{m}} \log C$, and $\phi(t) = \hat{\phi}(\overline{m} t) =
  C \exp\big(2 \frac{N - 1}{N} \overline{m} (\tau - t)\big)$ (continuous at $t = \tau - \delta$).
  Line 213 prints $\tau = d^* T / \overline{m}$ (dividing $d^* T$ rather than $\hat{\tau}$ by
  $\overline{m}$), and line 217 omits the factor $\overline{m}$ inside the exponential. When
  $\overline{m} > 1$, a $T$-periodic system whose connections are active only on
  $[T / \overline{m}, T]$ remains disconnected throughout $[0, d^* T / \overline{m}]$, so the
  diameter cannot contract at $t = d^* T / \overline{m}$.
* **Formalized counterexample**: `Papers.arxiv_2510_11334.corollary2_paper_tau_counterexample`
  (`Papers/arxiv_2510_11334/MainResult.lean`) constructs a genuine two-agent Carathéodory system on
  `Euc 1` ($N = 2, d = 1$) with $\lambda_i \equiv 2$, $\phi_{ij} \equiv 1$
  ($\underline{m} = \overline{m} = 2$), $T = 1$, $\mu = 1 / 2$, $1$-periodic connection weight
  $M_{01}$ active on $(k + 1/2, k + 1)$, and $x_0 = (0, 1)$, satisfying `(H1)`, `(H2)`, and
  $G^* \le G(kT)$ for all $k \in \mathbb{N}$ ($d^* = 1$), for which $\tau_{\mathrm{paper}} = 1 / 2$
  yields $\mathcal{D}(1 \cdot \tau_{\mathrm{paper}}) = 1 > C^1 \mathcal{D}(0)$.
* **Amended theorems**: `Papers.arxiv_2510_11334.corollary2_discrete_repaired`,
  `Papers.arxiv_2510_11334.corollary2_discrete_sharp`,
  `Papers.arxiv_2510_11334.corollary2_continuous_repaired`,
  `Papers.arxiv_2510_11334.corollary2_continuous_sharp`, and
  `Papers.arxiv_2510_11334.corollary2_reachesConsensus` (`Papers/arxiv_2510_11334/MainResult.lean`)
  establish the full discrete and continuous exponential convergence bounds with $\tau = d^* T$ and
  envelope $\phi(t) = C \exp\big(2 \frac{N - 1}{N} \overline{m} (\tau - t)\big)$ on
  $[\tau - \delta, \tau]$. (Note that Corollary 4 on Persistent Excitation in Section 4.1, lines
  639–641, already uses the unrescaled period $T = d^* T$ with $d^* = 1$ and holds verbatim.)

---

### 2. Rescaled Period $\tau = d^* T$ in Theorem 3 (Eq. (15), lines 250–255)

* **Source location**: `PE1st2ndArxiv.tex`, Section 1, Theorem 3 (Equation (15), lines 250–255) and
  Section 4.3 proof (lines 761–765), in `arXiv:2510.11334v1`.
* **Mathematical note**: Applying the single-period contraction bound of Corollary 2 to the velocity
  dynamics of Eq. (12) with upper interaction bound $\overline{m} = \phi(0)$ yields the
  multi-step velocity contraction Eq. (15) with period $\tau = d^* T$ rather than
  $\tau = d^* T / \phi(0)$ whenever $\phi(0) > 1$. Notably, both asymptotic conclusions in Theorem 3
  (the unconditional alignment criterion in line 260 and the unconditional flocking criteria in
  lines 261–265, even when evaluated with the printed step $\tau = d^* T / \phi(0)$ in line 262)
  remain valid as written via a time-shift bootstrap once $\mathcal{D}_V(t) \to 0$.
* **Formalized counterexample**: `Papers.arxiv_2510_11334.theorem3_paper_tau_counterexample`
  (`Papers/arxiv_2510_11334/Flocking.lean`) exhibits a genuine two-agent second-order Carathéodory
  solution ($N = 2, d = 1$) with $\phi \equiv 2$, $T = 1$, $\mu = 1 / 2$, $1$-periodic $M_{01}$
  active on $(k + 1/2, k + 1)$, $x(0) = (0, 0)$, and $v(0) = (0, 1)$, satisfying `(H1)`, `(H2')`,
  and $G^* \le G(kT)$ for all $k \in \mathbb{N}$ ($d^* = 1$), for which
  $\mathcal{D}_V(\tau_{\mathrm{paper}}) = 1 > C(0) \mathcal{D}_V(0)$ at $n = 0$ with
  $\tau_{\mathrm{paper}} = d^* T / \phi(0) = 1 / 2$.
* **Amended and unconditional theorems**:
  `Papers.arxiv_2510_11334.theorem3_velDiam_step_repaired` and
  `Papers.arxiv_2510_11334.theorem3_velDiam_prod_repaired` prove Eq. (15) with
  $\tau = d^* T$, while `Papers.arxiv_2510_11334.theorem3_alignment`,
  `Papers.arxiv_2510_11334.theorem3_flocking_of_seq_limit`, and
  `Papers.arxiv_2510_11334.theorem3_flocking_of_tendsto_atTop`
  (`Papers/arxiv_2510_11334/Flocking.lean`) establish the alignment and flocking bullets of
  Theorem 3 as stated in lines 260–265.

---

### 3. Active-Window Scaling, $1/N$ Normalization, and Chain Index in Section 5 (Examples 1 and 2)

* **Source location**: `PE1st2ndArxiv.tex`, Section 5, Example 1 (Equation (42) at line 965 and
  closed-form expressions at lines 978–1001) and Example 2 (lines 1040–1045), in
  `arXiv:2510.11334v1`.
* **Mathematical note**:
  1. Equations (42) (line 965) and (44) (line 1044) print the active window on
     $[0, T]$ as $[T - i\mu - 1, T - (i - 1)\mu]$, whereas the disjoint windows of duration $\mu T$
     inside $[0, T]$ depicted in Figure 1 with $(1 / T) \int_0^T M_{i, i-1}(s)\,ds = \mu$ are
     $[T - (i - 1)\mu T, T - (i - 2)\mu T]$ (in $1$-indexed notation $i \in \{2, \dots, N\}$).
  2. In Example 1 (lines 978–1001 and Table 1), the explicit exponential factors write $e^{-\mu}$
     (and $e^{-(\tau - T_{j-1})}$) corresponding to an unnormalized interaction prefactor, whereas
     under the $1/N$-normalized linear system Eq. (20) (Eq. (4) with
     $\lambda_i = \phi_{ij} \equiv 1$) a single active connection over an interval of length $\mu T$
     contracts at rate $1 / N$, yielding $e^{-\mu T / N}$ (and $e^{-(\tau - T_{j-1}) / N}$).
  3. In Example 2, line 1043 writes $M_{i, i+1}(t)$ (and line 1040 writes $j < i + 1$), whereas
     Figure 2, line 1049 ($N \to \dots \to 1$), and line 1113 ($M_{1j} \equiv 0$)
     specify the leftward chain $M_{i, i-1}(t)$ ($i \ge 2$) alongside the constant rightward couplings
     $M_{ij} \equiv 1$ ($2 \le i < j \le N$).
* **Formalized witnesses and repaired examples**:
  `Papers.arxiv_2510_11334.example1_paper_window_discrepancy` and
  `Papers.arxiv_2510_11334.example1_paper_unnormalized_rate_discrepancy`
  (`Papers/arxiv_2510_11334/Examples.lean`) verify the active-window integral and $1/N$-rate
  discrepancies on concrete instances; `Papers/arxiv_2510_11334/Examples.lean` and
  `Papers/arxiv_2510_11334/SecondOrderExample.lean` prove all structural, closed-form, delay,
  order-preservation, and Cucker–Smale threshold properties for Examples 1 and 2 on the normalized
  active windows and Figure 2 digraph.

## Source & Attribution

- **Title**: *Exponential convergence of multiagent systems with lack of connection*
- **Author(s)**: Fabio Ancona, Mohamed Bentaibi, Francesco Rossi
- **Copyright**: Copyright © 2025 Fabio Ancona, Mohamed Bentaibi, Francesco Rossi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.11334 (`arXiv:2510.11334v1` / `arXiv:2510.11334`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, theorems, propositions, lemmas, corollaries, and analytical examples in Sections
1–5 of `arXiv:2510.11334v1` are formalized inside `namespace Papers.arxiv_2510_11334` in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or
unproved assumptions.

Agent states are modeled on the Euclidean space `Euc d := EuclideanSpace ℝ (Fin d)`, directed
communication topologies on `Digraph (Fin N)`, and trajectories via Carathéodory ODE solutions
(absolutely continuous on every compact interval $[a, b] \subseteq [0, +\infty)$ and satisfying the
vector field almost everywhere with respect to Lebesgue measure on $[0, +\infty)$). Numerical
simulation plots and floating-point comparison tables (Table 1 and Figure 3) are accompanied by exact
symbolic trajectory formulas, delay bounds, order-preservation theorems, and asymptotic flocking
thresholds.

## Section-to-Module Mapping

| Paper Section | Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 1 (Definitions & Models) | `Papers/arxiv_2510_11334/Defs.lean` | `IsBoundedWeights`, `connGraph` (Definition 1), `IsGloballyReachable`, `nodeDist` and `graphLength` (Definition 2), `IsNonlinearWeights`, `IsFirstOrderSol`, `lowerInteractionBound`, `upperInteractionBound`, `supportHull`, `stateDiam`, `ReachesConsensus`, `IsCuckerSmaleKernel`, `IsSecondOrderSol`, `posDiam`, `velDiam`, `Aligns`, `Flocks` |
| Section 2.1 & Section 4.3 (Well-Posedness & Support Invariance) | `Papers/arxiv_2510_11334/WellPosedness.lean` | Global Carathéodory existence and uniqueness on $[0, +\infty)$ (`existsUnique_firstOrderSol`, `existsUnique_linear1DSol`, `existsUnique_secondOrderSol`), convex support-hull contractivity (`IsFirstOrderSol.supportHull_subset`, `IsSecondOrderSol.velSupportHull_subset`), and norm-box invariance (`IsFirstOrderSol.mem_initBallBox`) |
| Section 2.1–2.3 (Cooperative Reductions & Opinion Models) | `Papers/arxiv_2510_11334/Cooperative.lean` | Proposition 4 (`IsFirstOrderSol.antitoneOn_supportHull`, `IsFirstOrderSol.scalarMax_antitone`, `IsFirstOrderSol.scalarMin_monotone`, `IsFirstOrderSol.stateDiam_antitone`), Lemma 5 (`IsFirstOrderSol.not_mem_maxIndexSet_add`, `IsFirstOrderSol.not_mem_minIndexSet_add`), Proposition 6 (`IsFirstOrderSol.isLinearSol_linearizedWeights`, `IsFirstOrderSol.connGraph_le_linearizedWeights`, `exists_linearWeights_of_isFirstOrderSol`), Proposition 7 (`IsLinearSol.isLinear1DSol_projectedRescaledTraj`, `IsLinearSol.eqOn_projectedRescaledTraj_of_isLinear1DSol`, `connGraph_le_rescaledWeights`), symmetric mean preservation (`empiricalMean_eq_init_of_symmetric`), and Motsch–Tadmor mean non-preservation (`exists_noncollinear_motschTadmor_breaks_mean`) |
| Section 3.1–3.2 (Barrier Functions & Path Propagation) | `Papers/arxiv_2510_11334/Barrier.lean` | Proposition 8 (`leftBarrier`, `leftBarrier_le_of_le`), Proposition 9 (`stepEta`, `one_step_barrier_bound`), Proposition 10 (`path_sequence_barrier_bound`, `path_sequence_barrier_bound_of_le_length`), and reverse-time oscillation Grönwall bound (`scalar_abs_sub_le_mul_exp_of_le`) |
| Section 1 & Section 3.3 (Theorem 1 & Corollary 2) | `Papers/arxiv_2510_11334/MainResult.lean` | Theorem 1 (`main_linear_discrete`, `main_linear_discrete_sharp`, `main_linear_continuous`, `main_linear_reachesConsensus`), amended Corollary 2 with $\tau = d^* T$ (`corollary2_discrete_repaired`, `corollary2_continuous_repaired`, `corollary2_reachesConsensus`), single-period local-bound contraction (`firstOrder_period_contraction_of_bounds`), and standing-assumption counterexample for $\tau = d^* T / \overline{m}$ (`corollary2_paper_tau_counterexample`) |
| Section 4.1–4.2 (Persistent Excitation & Integral Scrambling) | `Papers/arxiv_2510_11334/Consequences.lean` | Corollary 4 (Persistent Excitation: `persistentExcitation_discrete_est`, `persistentExcitation_reachesConsensus`), $\Gamma$ tuple-shrinking reachability (`scramblingTupleStep`, `exists_globallyReachable_connGraph_of_isIntegralScrambling`), sharp one-period scrambling contraction (`isc_one_period_discrete_est`), Corollary 5 (Integral Scrambling Coefficients: `isc_discrete_est`, `isc_reachesConsensus`), and switching-leader separation witness (`exists_isc_without_constant_moreau_graph`) |
| Section 1 & Section 4.3 (Flocking & Cucker–Smale Model) | `Papers/arxiv_2510_11334/Flocking.lean` | Proposition 13 (`IsSecondOrderSol.posDiam_add_le`), Theorem 3 repaired velocity contraction (`theorem3_velDiam_step_repaired`) and $\tau = d^* T / \phi(0)$ counterexample (`theorem3_paper_tau_counterexample`), unconditional velocity alignment (`theorem3_alignment`), unconditional flocking (`theorem3_flocking_of_seq_limit`, `theorem3_flocking_of_tendsto_atTop`), and Remark 3 Cucker–Smale thresholds (`cuckerSmale_alignment`, `cuckerSmale_flocking`) |
| Section 5 (Examples 1 & 2) | `Papers/arxiv_2510_11334/Examples.lean`, `Papers/arxiv_2510_11334/SecondOrderExample.lean` | Example 1 closed-form Carathéodory trajectory (`example1Traj`, `example1Traj_isScalarUnitLinearSol`), period recurrence (`example1Traj_succ_period`), zero diameter contraction over $[0, (N - 2)T]$ (`example1Traj_diam_before_delay`), exact contraction at $(N - 1)T$ (`example1Traj_one_sub_at_delay`); Example 2 graph length $d^* = N - 1$ (`example2_graphLength`), stationarity (`example2_agent_zero_stationary`), index-order preservation (`example2_order_preserved`), and Cucker–Smale alignment/flocking (`example2_cuckerSmale_alignment`, `example2_cuckerSmale_flocking`) |
