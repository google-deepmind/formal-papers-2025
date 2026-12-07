# Pulsation of Quantum Walk Between Two Arbitrary Graphs with Weakly Connected Bridge (`arXiv:2511.12872v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Taisuke Hosaka and Etsuo Segawa**, *"Pulsation of quantum walk between
two arbitrary graphs with weakly connected bridge"*, `arXiv:2511.12872v2`.

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing
Taisuke Hosaka and Etsuo Segawa, *"Pulsation of quantum walk between two arbitrary graphs with
weakly connected bridge"*, `arXiv:2511.12872v2` (`main-revise-v1-2.tex`).
Every item below cites the compiled `arXiv:2511.12872v2` source, explains the mathematical
mechanism, and points to both the compiling Lean counterexample on finite simple connected graphs
and the corresponding amended theorem proved under standard Lean axioms.

---

### 1. Theorem 2 (Section 4, `main-revise-v1-2.tex`): Exact Floor Formula vs. `O(1)` Peak Window

#### Compiled statement in `arXiv:2511.12872v2`
Theorem 2 defines $\tau(\epsilon)$ as *"the time step when $\mu_t(H_2)$ is maximized for the
first time"* and states that for sufficiently small $\epsilon > 0$,
$$\tau(\epsilon) = \left\lfloor \frac{\pi}{\sqrt{2}} \sqrt{R_{\mathrm{eff}}(|A_1|, |A_2|)} \times \epsilon^{-1/2} \right\rfloor, \qquad R_{\mathrm{eff}}^{-1}(|A_1|, |A_2|) = \frac{1}{|A_1|} + \frac{1}{|A_2|}.$$

#### Note
From Theorem 1, $\mu_t(H_2)$ equals the smooth envelope
$\frac{4 |A_1| |A_2|}{(|A_1| + |A_2|)^2} \sin^4\!\bigl(\frac{t \theta(\epsilon)}{2}\bigr)$ up to an
additive remainder $O(\epsilon)$. Near the first envelope peak $t_*(\epsilon) = \pi / \theta(\epsilon)$,
the envelope has nondegenerate second derivative $\asymp -\theta(\epsilon)^2 \asymp -\epsilon$, so
an $O(\epsilon)$ perturbation in $\mu_t(H_2)$ can shift the discrete maximizer by $O(1)$ integer
time steps ($\Delta(t\theta) = O(\sqrt{\epsilon})$, hence $\Delta t = O(\sqrt{\epsilon})/\theta(\epsilon) = O(1)$).

On the bridge-joined graph $K_2 \bowtie K_2$ (`H₁ = H₂ = ⊤ : SimpleGraph (Fin 2)`, $|A_1| = |A_2| = 2$,
$R_{\mathrm{eff}}(2, 2) = 1$), the exact six-arc Grover evolution satisfies the midpoint identity
$$\mu_{2k}(H_2) = \frac{\mu_{2k-1}(H_2) + \mu_{2k+1}(H_2)}{2} \qquad (\forall \epsilon \ge 0,\ \forall k \ge 1)$$
and the closed form
$$\mu_{2m+1}(H_2) = 4\left(\frac{1+\epsilon}{2+\epsilon}\right)^2 \sin^2(m\vartheta_\epsilon)\sin^2((m+1)\vartheta_\epsilon), \qquad \vartheta_\epsilon = \arccos\!\left(\frac{1}{1+\epsilon}\right) < \sqrt{2\epsilon}.$$
Whenever $\tau_{\mathrm{floor}}(\epsilon) := \lfloor \pi / \sqrt{2\epsilon} \rfloor = 2k \ge 2$ is
positive and even (which occurs on infinitely many open intervals accumulating at $\epsilon = 0$),
$2k \le \pi/\sqrt{2\epsilon} < \pi/\vartheta_\epsilon$ forces
$\mu_{2k-1}(H_2) < \mu_{2k}(H_2) < \mu_{2k+1}(H_2)$, so $\tau_{\mathrm{floor}}(\epsilon)$ is neither
a global maximizer nor a local maximum of $t \mapsto \mu_t(H_2)$. For instance, at the rational
parameter $\epsilon = 400 / 9801$ ($\sqrt{\epsilon} = 20 / 99$), $\tau_{\mathrm{floor}}(400/9801) = 10$,
whereas $\mu_{10}(H_2) < \mu_{11}(H_2)$.

#### Lean counterexamples and amended theorem
- **Exact midpoint identity & odd-step closed form**:
  `Papers.arxiv_2511_12872.findingProb_k2_even_eq_avg`,
  `Papers.arxiv_2511_12872.findingProb_k2_odd_eq`, and
  `Papers.arxiv_2511_12872.findingProb_k2_strict_lt_of_even_asympPeakTime`
  (`Papers/arxiv_2511_12872/Counterexamples.lean`).
- **Infinitesimal-regime & concrete rational counterexamples**:
  `Papers.arxiv_2511_12872.exists_lt_asympPeakTime_not_local_max` (for every $\delta > 0$,
  exhibits $0 < \epsilon < \delta$ on $K_2 \bowtie K_2$ with
  $\mu_{\tau_{\mathrm{floor}}(\epsilon)}(H_2) < \mu_{\tau_{\mathrm{floor}}(\epsilon)+1}(H_2)$) and
  `Papers.arxiv_2511_12872.asympPeakTime_k2_rational_counterexample` ($\epsilon = 400/9801$,
  $\tau_{\mathrm{floor}} = 10$, $\mu_{10}(H_2) < \mu_{11}(H_2)$).
- **Formalized statement**: `Papers.arxiv_2511_12872.pulsation_periodicity_window`
  (`Papers/arxiv_2511_12872/Pulsation.lean`) proves that for arbitrary finite connected simple
  graphs $H_1, H_2$ ($|V_j| \ge 2$):
  1. $\bigl|\pi/\theta(\epsilon) - (\pi/\sqrt{2})\sqrt{R_{\mathrm{eff}}(|A_1|,|A_2|)}\,\epsilon^{-1/2}\bigr| \le C\sqrt{\epsilon}$,
  2. $\mu_t(H_2) \le \frac{4|A_1||A_2|}{(|A_1|+|A_2|)^2} + C\epsilon$ for all $t \in \mathbb{N}$ and
     $\bigl|\mu_{\tau_{\mathrm{floor}}(\epsilon)}(H_2) - \frac{4|A_1||A_2|}{(|A_1|+|A_2|)^2}\bigr| \le C\epsilon$,
  3. Every time step $t$ in the first pulsation period $[0, \lfloor 3\pi/(2\theta(\epsilon))\rfloor]$
     with $\mu_t(H_2) \ge \mu_{\tau_{\mathrm{floor}}(\epsilon)}(H_2)$ — and in particular the first
     maximizer $\tau(\epsilon)$ on that period — satisfies the uniform $O(1)$ step bound
     $|t - \tau_{\mathrm{floor}}(\epsilon)| \le C$.

---

### 2. Proposition 5.1, Lemma 5.2, and Lemma 5.3 (Section 5, `main-revise-v1-2.tex`): Bridge-Arc Weight Factor $\sqrt{w_\epsilon(a)}$ and Normalization

#### Compiled statements in `arXiv:2511.12872v2`
- Lemma 5.2 (Section 5) writes the $1$-eigenvector and $e^{\pm i\theta(\epsilon)}$-eigenvectors of
  $U(\epsilon)$ as
  $$\psi_1(a) = \frac{1}{\sqrt{|A_1| + |A_2|}}, \qquad \psi_{\pm\theta}(a) = \frac{1 - e^{\pm i\theta(\epsilon)}}{\sqrt{2|A_1||A_2|(|A_1|+|A_2|)}\,|\sin\theta(\epsilon)|}\begin{cases}-|A_2| &: t(a) \in V_1,\\ |A_1| &: t(a) \in V_2,\end{cases}$$
  following Proposition 5.1 (Section 5), which writes the spectral lift using the unweighted degree
  measure $\pi_G(x) = \deg(x)/(|A_1|+|A_2|)$ without the bridge weight factor $\sqrt{w_\epsilon(a)}$.
- Lemma 5.3 (Section 5) writes the exact equality
  $|\langle \psi_1 | \psi_0 \rangle| = \sqrt{|A_1| / (|A_1| + |A_2|)}$ without $+ O(\epsilon)$.

#### Note
For the weighted Grover walk $U(\epsilon) = S(2 d_\epsilon^* d_\epsilon - I)$ with $w_\epsilon(a) = 1$
on $A_1 \cup A_2$ and $w_\epsilon(a) = \epsilon$ on the two bridge arcs $\mathbf{e}_*$:
1. The exact unit-norm $1$-eigenvector of $U(\epsilon)$ is
   $\varphi_1(a) = \sqrt{w_\epsilon(a)} / \sqrt{|A_1| + |A_2| + 2\epsilon}$: a nonzero constant
   vector on $A$ is not fixed by $U(\epsilon)$ for any $\epsilon \in (0, \infty) \setminus \{1\}$,
   and every unit-norm $1$-eigenvector satisfies
   $|\langle \varphi_1 | \psi_0 \rangle| = \sqrt{|A_1| / (|A_1| + |A_2| + 2\epsilon)} = \sqrt{|A_1|/(|A_1|+|A_2|)} + O(\epsilon)$
   (strictly smaller than $\sqrt{|A_1|/(|A_1|+|A_2|)}$ for all $\epsilon > 0$).
2. The exact unit-norm lifted eigenvectors are
   $\varphi_{\pm\theta}(a) = \frac{\sqrt{w_\epsilon(a)}}{\sqrt{2}\sin\theta}(f(t(a)) - e^{\pm i\theta}f(o(a)))$
   with $\sum_{x \in V} m_\epsilon(x) f(x)^2 = 1$. On $a \in A_1 \cup A_2$ ($w_\epsilon(a) = 1$,
   where $o(a)$ and $t(a)$ lie in the same subgraph $V_j$), substituting $f = f_0 + O(\epsilon)$
   before dividing by $\sin\theta(\epsilon) = \Theta(\sqrt{\epsilon})$ yields an entrywise
   approximation error of order $O(\sqrt{\epsilon})$ relative to Lemma 5.2's formula (which
   accounts for total $\ell^2$ norm squared $1/2 + O(\epsilon)$). On the two bridge arcs
   $a \in \mathbf{e}_*$ ($w_\epsilon(a) = \epsilon$, where $o(a)$ and $t(a)$ lie in opposite
   subgraphs), $f(t(a)) - e^{\pm i\theta}f(o(a)) = \Theta(1)$ cancels $\sqrt{\epsilon}/\sin\theta(\epsilon) = \Theta(1)$
   to give $|\varphi_{\pm\theta}(a)| = 1/2 + O(\sqrt{\epsilon})$ (carrying the remaining
   $1/2 + O(\epsilon)$ of unit $\ell^2$ mass, which produces the
   $\mu_t(H_0) = \frac{|A_2|}{|A_1|+|A_2|}\sin^2(t\theta(\epsilon)) + O(\epsilon)$ bridge
   occupation probability). Because $\psi_0$ is supported solely on $A_1$ and $\mu_t(H_1), \mu_t(H_2)$
   sum only over $A_1$ and $A_2$ (with dart-reversal cancellation controlling both the $O(\sqrt{\epsilon})$
   entrywise fluctuations and the orthogonal complement), Theorem 1 and Corollary 1 remain
   unaffected at $O(\epsilon)$.

#### Lean counterexamples and amended statements
- **Compiling witnesses on $K_2 \bowtie K_2$** (`Papers/arxiv_2511_12872/Pulsation.lean`):
  - `Papers.arxiv_2511_12872.const_vec_not_bridgeEvolution_one_eigenvector_k2`: for every
    $\epsilon > 0$ with $\epsilon \ne 1$ and $c \ne 0$, the constant vector $a \mapsto c$ is not a
    $1$-eigenvector of $U(\epsilon)$.
  - `Papers.arxiv_2511_12872.unit_one_eigenvector_overlap_ne_k2`: for every $\epsilon > 0$, every
    unit-norm $1$-eigenvector $\psi$ of $U(\epsilon)$ on $K_2 \bowtie K_2$ has
    $|\langle \psi | \psi_0 \rangle| = \sqrt{2 / (4 + 2\epsilon)} < \sqrt{2 / (2 + 2)}$.
  - `Papers.arxiv_2511_12872.unweighted_eigenpairU_normSq_lt_one_k2`: for $0 < \theta < \pi/3$,
    the unweighted piecewise formula of Lemma 5.2 on $K_2 \bowtie K_2$ has squared $\ell^2$ norm
    $\frac{3}{2(1 + \cos\theta)} < 1$.
- **Exact spectral lift & asymptotic approximations**:
  - `SimpleGraph.weightedGroverMatrix_mulVec_lift_exp_I`, `SimpleGraph.normSq_lift_exp_I`
    (`PaperLib/Combinatorics/SpectralGraph/WeightedGroverWalk.lean`),
  - `Papers.arxiv_2511_12872.stationaryEvolutionVec`, `Papers.arxiv_2511_12872.liftedEvolutionVec`,
    `Papers.arxiv_2511_12872.inner_stationaryEvolutionVec_initialState`,
    `Papers.arxiv_2511_12872.norm_inner_liftedEvolutionVec_sub_le`
    (`Papers/arxiv_2511_12872/SpectralMapping.lean`), and
  - `Papers.arxiv_2511_12872.exists_bridgeEvolution_perturbed_eigenpairs`
    (`Papers/arxiv_2511_12872/Pulsation.lean`).

*Note on the Section 5 proof of Theorem 1*: In the intermediate calculation of Theorem 1 in
Section 5 (`main-revise-v1-2.tex`), complex conjugation on $\langle \psi_{\pm\theta} | \psi_0 \rangle$
is omitted, writing $(1 - e^{\pm i\theta})^2$ in place of $|1 - e^{\pm i\theta}|^2 = 4\sin^2(\theta/2)$,
before recovering the sign and magnitude on the following lines. Our proof in
`Papers.arxiv_2511_12872.findingProb_sub_approx_le` tracks exact sesquilinear conjugates
throughout.

## Source & Attribution

- **Title**: *Pulsation of quantum walk between two arbitrary graphs with weakly connected bridge*
- **Author(s)**: Taisuke Hosaka, Etsuo Segawa
- **Copyright**: Copyright © 2025 Taisuke Hosaka, Etsuo Segawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12872 (`arXiv:2511.12872v2`); arXiv quant-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, main theorems, corollaries, and concrete graph
instantiations are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with **zero megatheorems** and **zero unproven conjecture or preprint hypotheses**.

- **Canonical carriers**: Finite connected simple graphs `H₁ : SimpleGraph V₁` and
  `H₂ : SimpleGraph V₂` (`2 ≤ Fintype.card V₁`, `2 ≤ Fintype.card V₂`, encoding non-empty arc sets
  `A₁, A₂ ≠ ∅`), joined across boundary vertices `ξ₁ : V₁`, `ξ₂ : V₂` via
  `SimpleGraph.bridgeJoin H₁ H₂ ξ₁ ξ₂` (`PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum`)
  and evolved by the edge-weighted discrete-time Grover operator `SimpleGraph.weightedGroverMatrix`
  (`PaperLib.Combinatorics.SpectralGraph.WeightedGroverWalk`).
- **Statement discrepancies**: Two statement discrepancies in `arXiv:2511.12872v2` — the literal
  floor formula in Theorem 2, which can shift by $O(1)$ discrete time steps under an $O(\epsilon)$
  probability remainder, and omitted bridge-weight factors $\sqrt{w_\epsilon(a)}$ / $+2\epsilon$
  normalizations in Proposition 5.1, Lemma 5.2, and Lemma 5.3 — are documented in
  `## Formalization Notes` alongside compiling counterexamples on $K_2 \bowtie K_2$ and repaired
  general theorems.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `PaperLib/Combinatorics/SpectralGraph/WeightedGroverWalk.lean` | Reusable edge-weighted discrete-time Grover walk infrastructure on `SimpleGraph V`: `weightedMeasure`, `weightedTransProb`, `weightedDartIncidence`, `weightedBoundaryMatrix`, `weightedGroverMatrix` unitarity, `weightedWalkMatrix`, `weightedSymWalkMatrix` Dirichlet forms, and exact eigenvector lifts. |
| `Papers/arxiv_2511_12872/Model.lean` | Section 2 model on `bridgeGraph H₁ H₂ ξ₁ ξ₂`: `bridgeDartEquiv`, `bridgeWeight`, `bridgeMeasure`, `bridgeTransProb`, `bridgeBoundary`, `bridgeShift`, `bridgeEvolution`, Remark 2.1 (`ε = 0` decoupling and `ε = 1` standard Grover walk), `initialState`, `findingProb`, and probability conservation. |
| `Papers/arxiv_2511_12872/RandomWalkPerturbation.lean` | Section 5 transition matrix `bridgeWalkMatrix`, expansion `W(ε) = W^{(0)} + ε W^{(1)} + O(ε²)`, stationary projection `bridgeProj`, rank-one factorization of `reducedWalkOne = Π W^{(1)} Π`, and unique nonzero eigenpair `(unperturbedDiffVec, -(1/|A₁| + 1/|A₂|))`. |
| `Papers/arxiv_2511_12872/WalkSpectrumGap.lean` | Section 5 symmetric walk operator `bridgeSymWalkMatrix`, unperturbed spectral gap `exists_bridgeSymWalkMatrix_zero_gap`, and finite-dimensional variational perturbation proof of Lemma 5.1 (`exists_perturbed_walk_eigenpair`). |
| `Papers/arxiv_2511_12872/SpectralMapping.lean` | Section 5 forward and converse spectral mapping for `bridgeEvolution` (`bridgeEvolution_eigenvalue_spec`), unit eigenvectors `stationaryEvolutionVec` and `liftedEvolutionVec`, dart-reversal cancellation, initial-state overlaps, and uniform-in-$t$ $O(\epsilon)$ transfer (`findingProb_sub_approx_le`). |
| `Papers/arxiv_2511_12872/Counterexamples.lean` | Effective resistance `parallelResistance`, floor formula `asympPeakTime`, exact closed-form Grover amplitudes and midpoint identity $\mu_{2k}(H_2) = (\mu_{2k-1}(H_2) + \mu_{2k+1}(H_2))/2$ on $K_2 \bowtie K_2$, and counterexamples to literal floor equality in Theorem 2. |
| `Papers/arxiv_2511_12872/Pulsation.lean` | Section 5 perturbed evolution eigenpairs (`exists_bridgeEvolution_perturbed_eigenpairs`) and Section 4 main results: Theorem 1 (`pulsation_findingProb_asymptotics`), amended Theorem 2 (`pulsation_periodicity_window`), Corollary 1 (`pulsation_same_arc_card`), Section 5 formalization notes witnesses, and concrete graph witnesses ($C_4 \bowtie C_5$ and Figure 3's $K_6 \bowtie C_{15}$). |
| `Papers/arxiv_2511_12872.lean` | Top-level paper export re-exporting all modules in `namespace Papers.arxiv_2511_12872`. |

## Source-to-Lean Correspondence

| Paper Item (`main-revise-v1-2.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2511_12872`) | Status |
|:--- |:--- |:--- |
| Section 2 model (Eqs. (2.1)–(2.2), $m$, $p_\epsilon$, $d_\epsilon$, $S$, $U(\epsilon)$) | `bridgeGraph`, `bridgeDartEquiv`, `bridgeWeight`, `bridgeMeasure`, `bridgeTransProb`, `bridgeBoundary`, `bridgeShift`, `bridgeEvolution`, `bridgeEvolution_eq_shift_mul_coin`, `bridgeEvolution_mem_unitaryGroup` | Exact |
| Remark 2.1 (Section 2, $\epsilon = 0$ and $\epsilon = 1$) | `bridgeEvolution_zero_inl`, `bridgeEvolution_zero_inr_inl`, `bridgeEvolution_zero_inr_inr`, `bridgeEvolution_one` | Exact |
| Initial state & finding probabilities (Eqs. (2.3)–(2.4), $\mu_t(H_j)$) | `initialState`, `normSq_initialState`, `findingProb`, `findingProb_zero_eq_one_sub` | Exact |
| Theorem 1 (Section 4) | `pulsation_findingProb_asymptotics` (uniform in $t \in \mathbb{N}$, including spectral maximality of $\cos\theta(\epsilon)$ on $\mathrm{Spec}(U(\epsilon))\setminus\{1\}$ and bridge occupation $\mu_t(H_0)$) | Proved |
| Theorem 2 (Section 4) | `parallelResistance`, `asympPeakTime`, `pulsation_periodicity_window` ($O(1)$ peak window & near-maximality at `asympPeakTime`), plus $K_2 \bowtie K_2$ counterexamples `exists_lt_asympPeakTime_not_local_max` and `asympPeakTime_k2_rational_counterexample` | Repaired (see `## Formalization Notes`) |
| Corollary 1 (Section 4) | `pulsation_same_arc_card`, `k6_c15_same_arc_witness` (Figure 3: $K_6 \bowtie C_{15}$) | Proved |
| Section 5 Taylor & Kato reduction (Eqs. (5.1)–(5.2)) | `bridgeWalkMatrix_sub_linear_le`, `bridgeProj_mul_self`, `reducedWalkOne_eq_rankOne`, `reducedWalkOne_mulVec_unperturbedDiffVec`, `reducedWalkOne_eigenvalue_eq_of_ne_zero` | Exact |
| Lemma 5.1 (Section 5) | `bridgeWalkMatrix_mulVec_one`, `exists_perturbed_walk_eigenpair` | Proved |
| Proposition 5.1 (Section 5) | `bridgeEvolution_lift_exp_I`, `bridgeEvolution_lift_neg_exp_I`, `liftedEvolutionVec`, `sum_normSq_liftedEvolutionVec`, `bridgeEvolution_mulVec_liftedEvolutionVec`, `bridgeEvolution_eigenvalue_spec` | Exact weighted lift + converse (see `## Formalization Notes`) |
| Lemma 5.2 (Section 5) | `stationaryEvolutionVec`, `exists_bridgeEvolution_perturbed_eigenpairs`, plus witnesses `const_vec_not_bridgeEvolution_one_eigenvector_k2`, `unweighted_eigenpairU_normSq_lt_one_k2` | Exact + $O(\epsilon)$ on $A_1 \cup A_2$ & bridge localization (see `## Formalization Notes`) |
| Lemma 5.3 (Section 5) | `inner_stationaryEvolutionVec_initialState`, `norm_inner_liftedEvolutionVec_sub_le`, `exists_bridgeEvolution_perturbed_eigenpairs`, plus witness `unit_one_eigenvector_overlap_ne_k2` | Exact + $O(\epsilon)$ asymptotic (see `## Formalization Notes`) |
