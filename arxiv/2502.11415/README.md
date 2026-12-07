# Weak Closed-Loop Solvability for Discrete-Time Linear-Quadratic Optimal Control

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yue Sun, Xianping Wu, and Xun Li, *"Weak Closed-loop Solvability for
Discrete-time Linear-Quadratic Optimal Control"* (`arXiv:2502.11415v1`), carried out under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of
Yue Sun, Xianping Wu, and Xun Li, *"Weak Closed-loop Solvability for Discrete-time Linear-Quadratic
Optimal Control"*, `arXiv:2502.11415v1`, using its compiled theorem, lemma, corollary, equation,
and section counters. Every note below is accompanied by a compiling Lean 4 witness in
`Papers/arxiv_2502_11415/Examples.lean` on an instance of `LQSystem` satisfying all standing
assumptions of Section II (`IsUniformlyBounded`), together with the corresponding adjusted or
extended theorems.

---

### 1. Scalar Illustrative Example (Example 1, Section I `main.tex:99-182` & Section V `main.tex:1098-1210`)

- **Source statement**: In Example 1 ($N = 2$, $n = m = 1$, $A_t = B_t = 1$,
  $Q_t = S_t = 0$, $R_t = -1$, $H = 1$; Eqs. `(1)`–`(2)`, `main.tex:101-111`, and Eqs. `(44)`–`(45)`,
  `main.tex:1100-1104`), the source evaluates the Riccati recursion $P_2 = 1, P_1 = 1, P_0 = 1$,
  notes that the regularity condition fails at $t = 1$ because $R_1 + B_1^\top P_2 B_1 = 0$ while
  $B_1^\top P_2 A_1 + S_1 = 1$, and writes that a linear feedback control $\bar{u}_t = M x_t$ with
  $M \approx -0.3522$ achieves $J(x_0, \bar{u}) = 0 < J(x_0, u^*) = x_0^2$ (Eq. `(4)`,
  `main.tex:159-181`), concluding that the cost functional is nonnegative and that the system
  admits an open-loop / weak closed-loop optimal solution (`main.tex:181, 1117, 1196`).
- **Note**: On `example1Sys`, the exact cost functional for an arbitrary open-loop control
  sequence $(u_0, u_1)$ is
  $$J(x_0, u) = (x_0 + u_0 + u_1)^2 - u_0^2 - u_1^2 = x_0^2 + 2 x_0 (u_0 + u_1) + 2 u_0 u_1.$$
  Choosing $u_0 = c$ and $u_1 = -c$ yields $J(x_0, u) = x_0^2 - 2 c^2 \to -\infty$ as $c \to \infty$
  for every $x_0 \in \mathbb{R}$. Consequently, `example1Sys` is **not open-loop solvable at any
  initial state $x_0$** (nor weakly closed-loop solvable, by Theorem 4). Moreover, for any linear
  feedback $u_t = M x_t$, the cost is $J(x_0, u) = (2 M^3 + 4 M^2 + 4 M + 1) x_0^2$, which equals
  $0$ when $M \approx -0.352201$ only because the infimum over unrestricted controls is $-\infty$.
- **Lean witness**: `Papers.arxiv_2502_11415.example1Sys` (`Examples.lean`), with
  - `example1Sys_isUniformlyBounded` (Assumptions 1–2),
  - `example1Sys_riccatiBackwardSeq` ($P_2 = 1, P_1 = 1, P_0 = 1$),
  - `example1Sys_not_regular` (failure of `IsRegularRiccatiSol`),
  - `example1Sys_cost_eq` and `example1Sys_linear_feedback_cost` (Eq. `(4)`),
  - `example1Sys_not_openLoopSolvable` ($\forall x_0,\ \neg\,\mathrm{IsOpenLoopSolvableAt}\ x_0$),
  - `example1Sys_perturbedRiccati_formula` (Section V formulas).

---

### 2. Necessity in Theorem 1 (Section II, `main.tex:386-416`)

- **Source statement**: Theorem 1 (`main.tex:386-416`, Eqs. `(12)`–`(18)`) asserts unconditionally
  that if Problem `(LQ)` is closed-loop solvable with optimal strategy $(K^*, v^*)$, then the
  generalized backward Riccati equation (Eq. `(12)`, `main.tex:389-393`) admits a regular solution
  $P$ satisfying the range inclusion
  $$\mathrm{Range}(B_t^\top P_{t+1} A_t + S_t) \subseteq \mathrm{Range}(R_t + B_t^\top P_{t+1} B_t)$$
  (Eq. `(15)`, `main.tex:399`) and the stationarity equation $\hat{R}_t K^*_t + B_t^\top P_{t+1} A_t + S_t = 0$
  (Eq. `(23)`, `main.tex:452-455`) at every $t \in \{0, \dots, N - 1\}$.
- **Note**: In the proof of Theorem 1 (`main.tex:448-455`), the forward-backward difference
  equation necessary condition (Lemma 2, `main.tex:354-367`) yields
  $$(\hat{R}_t K^*_t + B_t^\top P_{t+1} A_t + S_t)\,\Phi_{t,0}\,x_0 = 0 \quad \forall x_0 \in \mathbb{R}^n,$$
  where $\Phi_{t,0} = \prod_{i=0}^{t-1} (A_i + B_i K^*_i)$ is the closed-loop state transition
  matrix. Canceling $\Phi_{t,0}$ to deduce $\hat{R}_t K^*_t + B_t^\top P_{t+1} A_t + S_t = 0$ (and
  hence the range inclusion) requires $\Phi_{t,0}$ to be surjective (equivalently invertible on
  $\mathbb{R}^n$). Without surjectivity of $\Phi_{t,0}$—for instance when $A_0 + B_0 K^*_0 = 0$,
  driving the state into a proper subspace at $t = 1$—closed-loop solvability does not force
  regularity of $P$ at $t \ge 1$.
- **Lean witness & adjustment**:
  - Counterexample `Papers.arxiv_2502_11415.thm1CounterSys` (`Examples.lean`): $N = 2$,
    $n = m = 1$, $A_t = B_t = Q_t = H = 0$, $R_0 = 1$, $R_1 = 0$, $S_0 = 0$, $S_1 = 1$
    (`thm1CounterSys_isUniformlyBounded`). Here $J(x_0, u) = u_0^2$, so $(K^*, v^*) = (0, 0)$ is
    closed-loop optimal (`thm1CounterSys_isClosedLoopOptimal`), whereas $P_2 = 0$, $\hat{R}_1 = 0$,
    and $B_1^\top P_2 A_1 + S_1 = 1$, violating both `IsRegularRiccatiSol` (for every sequence
    `P`, `thm1CounterSys_no_regularRiccatiSol`) and the stationarity equation
    (`thm1CounterSys_not_regular_and_no_kkt`).
  - Adjusted theorems (`Riccati.lean`): `riccati_of_closedLoopSolvable` and
    `closedLoopSolvable_iff_riccati_of_surjective`, establishing the full equivalence under
    surjectivity of $\Phi_{t,0}$ at every $t < N$.

---

### 3. Non-Uniqueness of Closed-Loop Optimal Gains in Lemma 3 (3) (`main.tex:585-609`) & Theorem 2 (`main.tex:703-730`)

- **Source statement**: Lemma 3 (3) (`main.tex:591-609`) asserts that under uniform coercivity
  $J(0, u) \ge \alpha \sum_{t=0}^{N-1} |u_t|^2$ ($\alpha > 0$), Problem `(LQ)` is *uniquely*
  closed-loop solvable with unique closed-loop optimal strategy $(K^*, 0)$. Theorem 2
  (`main.tex:703-730`) similarly asserts that for every $\varepsilon > 0$, Problem `(LQ)_ε` is
  *uniquely* closed-loop solvable with unique closed-loop optimal strategy $(K^\varepsilon, 0)$.
- **Note**: In discrete time, the regular Riccati solution $P_t$ and the open-loop optimal
  control $u^*(\cdot; x_0)$ are indeed unique, and the canonical feedback pair $(K^*, 0)$ is
  closed-loop optimal. However, the closed-loop optimal gain matrix $K^*$ itself need not be
  unique: whenever the closed-loop transition collapses the state space (for example $A_0 = B_0 = 0$,
  so $x_1 = 0$ for every initial state $x_0$), the value of $K_1$ has no effect on the realized
  control $u_1 = K_1 x_1 = 0$ or on the cost. The formalization therefore establishes uniqueness of
  the regular Riccati solution, existence of the canonical closed-loop optimal pair $(K^*, 0)$
  (resp. $(K^\varepsilon, 0)$), and unique open-loop solvability, dropping the false uniqueness
  claim for the closed-loop gain.
- **Lean witness & adjustment**:
  - Counterexample `Papers.arxiv_2502_11415.coercNonUniqueSys` (`Examples.lean`): $N = 2$,
    $n = m = 1$, $A_t = B_t = Q_t = S_t = H = 0$, $R_t = I$ (`coercNonUniqueSys_isUniformlyBounded`),
    which is uniformly coercive with $\alpha = 1$ (`coercNonUniqueSys_coercive`). Both $(0, 0)$ and
    $(K^{(1)}, 0)$ (with $K^{(1)}_0 = 0, K^{(1)}_1 = I$) are closed-loop optimal for both
    `coercNonUniqueSys` (`coercNonUniqueSys_nonunique_closedLoopOptimal`) and
    `coercNonUniqueSys.perturbedSys ε` for every $\varepsilon > 0$
    (`coercNonUniqueSys_perturbed_nonunique_closedLoopOptimal`).
  - Adjusted theorems: `LQSystem.coercive_riccati_unique_solvable` (`Coercivity.lean`) and
    `LQSystem.perturbed_unique_closedLoop_solvable` (`Perturbation.lean`).

---

### 4. Standing Non-Negativity Hypothesis & Positivity Bound in Theorem 2 (`main.tex:703-730`) & Theorem 3 (`main.tex:780-794`)

- **Source statement**: Theorem 2 (`main.tex:703-730`, Eqs. `(31)`–`(35)`) states without
  qualification that for every $\varepsilon > 0$, the perturbed problem `(LQ)_ε` (Eq. `(30)`,
  `main.tex:682-688`) is closed-loop solvable with Riccati solution $P^\varepsilon_t$ satisfying
  $R_t + B_t^\top P^\varepsilon_{t+1} B_t \ge \varepsilon I$ (`main.tex:729`). Theorem 3
  (`main.tex:780-794`) states without qualification that open-loop solvability at $x_0$,
  $L^2$-boundedness of $\{u^\varepsilon\}$, and strong $L^2$-convergence of $\{u^\varepsilon\}$
  as $\varepsilon \to 0^+$ are equivalent.
- **Note**:
  1. **Standing non-negativity hypothesis in Theorem 2 and Theorem 3**: Solvability of `(LQ)_ε` for
     all $\varepsilon > 0$ requires $J(0, u) \ge 0$ for all controls $u$ (established when `(LQ)`
     is open-loop solvable at $0$ by Lemma 3 (1), `main.tex:587`, `zeroInit_cost_nonneg_of_openLoopSolvable`).
     Without $J(0, u) \ge 0$, `thm3CounterSys` ($N = 1, A_0 = B_0 = Q_0 = S_0 = H = 0, R_0 = -1$)
     has $J_{1/2}(0, u) = -\frac{1}{2} u_0^2 \to -\infty$, so `(LQ)_{1/2}` is not solvable;
     moreover, at $x_0 = 0$ the formal Riccati-generated controls $u^\varepsilon \equiv 0$ are
     bounded and converge to $0$ as $\varepsilon \to 0^+$, even though `thm3CounterSys` is not
     open-loop solvable at $0$ (`thm3CounterSys_formal_controls_vanish`), so implications
     `(2) ⇒ (1)` and `(3) ⇒ (1)` of Theorem 3 fail without `∀ u, 0 ≤ sys.cost 0 u`.
  2. **Strict lower bound in Theorem 2**: The control weight of `(LQ)_ε` is
     $R^\varepsilon_t = R_t + \varepsilon I$, so the effective Riccati Hessian is
     $$\hat{R}^\varepsilon_t = R^\varepsilon_t + B_t^\top P^\varepsilon_{t+1} B_t =
     (R_t + B_t^\top P^\varepsilon_{t+1} B_t) + \varepsilon I \ge \varepsilon I > 0.$$
     The unshifted matrix $R_t + B_t^\top P^\varepsilon_{t+1} B_t$ is only positive semidefinite
     ($\ge 0$), not $\ge \varepsilon I$: on `zeroSys` ($N = 1, R_0 = H = 0$),
     $R_0 + B_0^\top P^\varepsilon_1 B_0 = 0$ is singular for every $\varepsilon > 0$.
- **Lean witnesses & adjustments**:
  - Counterexamples `Papers.arxiv_2502_11415.thm3CounterSys` (`thm3CounterSys_isUniformlyBounded`,
    `thm3CounterSys_not_openLoopSolvable`, `thm3CounterSys_formal_controls_vanish`) and
    `Papers.arxiv_2502_11415.zeroSys` (`zeroSys_isUniformlyBounded`,
    `zeroSys_perturbedRhat_not_posDef`) in `Examples.lean`.
  - Adjusted theorems (`Perturbation.lean`): `perturbed_unique_closedLoop_solvable` (Theorem 2,
    assuming `∀ u, 0 ≤ sys.cost 0 u` and proving both
    `(sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t).PosSemidef` and
    `(sys.riccatiRhat (sys.perturbedRiccatiSeq ε) t + ε • 1).PosDef`) and
    `openLoopSolvable_tfae_perturbed` (Theorem 3, assuming `∀ u, 0 ≤ sys.cost 0 u` and matching
    `main.tex:785` with global $\varepsilon > 0$ boundedness
    `∃ M : ℝ, ∀ ε : ℝ, 0 < ε → ... ≤ M`).

---

### 5. Gain Convergence Domain in Lemma 5 (`main.tex:928-1017`) & Moore–Penrose Realization in Theorem 4 (`main.tex:1021-1092`)

- **Source statement**: In Section I (`main.tex:191`) and Section IV (`main.tex:927-935`),
  $\tilde{\mathbb{N}}$ is taken to be a subset $\{0, 1, \dots, m\} \subseteq \mathbb{N}$
  ($m \le N - 2$). Lemma 5 (`main.tex:928-935`, Eq. `(39)`) claims that whenever Problem `(LQ)`
  is open-loop solvable, the perturbed feedback gain $K^\varepsilon_t$ converges in
  $L^2(\tilde{\mathbb{N}}; \mathbb{R}^{m \times n})$ as $\varepsilon \to 0^+$, arguing from
  $H_\varepsilon(-1, 0) = I$ (`main.tex:970-971`) that on local blocks covering
  $\tilde{\mathbb{N}}$ the transition matrix $H_\varepsilon(t - 1, 0)$ remains invertible with
  $|H_\varepsilon(t - 1, 0)|^2 \ge 1/3$ and hence satisfies a Cauchy estimate (Eq. `(41)`,
  `main.tex:973-996`) via $\Lambda^\varepsilon_t \to \Lambda^*_t$ (Eq. `(40)`, `main.tex:956-959`).
  Theorem 4 (`main.tex:1021-1024`) then uses the limit
  $K^*_t = \lim_{\varepsilon \to 0^+} K^\varepsilon_t$ from Lemma 5 to construct a weak
  closed-loop optimal strategy $(K^*, 0)$ on $\mathbb{N}$.
- **Note**: In continuous time, continuity of the fundamental matrix near $t = 0$ yields a
  positive-measure interval around $0$ where $|H_\varepsilon(t, 0)|$ stays bounded away from $0$;
  in discrete time, $H_\varepsilon(0, 0) = A_0 + B_0 K^\varepsilon_0$ can already be singular at
  $t = 1$. Whenever the limiting transition matrix $H^*(t - 1, 0) = \lim_{\varepsilon \to 0^+}
  H_\varepsilon(t - 1, 0)$ is invertible (which always holds at $t = 0$, where $H^*(-1, 0) = I$),
  $K^\varepsilon_t = \Lambda^\varepsilon_t (H_\varepsilon(t - 1, 0))^{-1}$ converges to
  $\Lambda^*_t (H^*(t - 1, 0))^{-1}$. When $H^*(t - 1, 0)$ is singular at some $t \ge 1$,
  $K^\varepsilon_t$ can diverge to $-\infty$ even for an open-loop solvable system.
- **Lean witness & adjustments**:
  - Counterexample `Papers.arxiv_2502_11415.lemma4CounterSys` (`Examples.lean`): $N = 3$,
    $n = m = 1$, $A_0 = B_0 = 0$, $A_1 = B_1 = 1$, $R_1 = -1$, $A_2 = 1$, $B_2 = 0$, $H = 1$ (all
    other weights $0$, `lemma4CounterSys_isUniformlyBounded`). Here $J(x_0, u) = 0$ identically
    (`lemma4CounterSys_cost_zero`), so Problem `(LQ)` is open-loop solvable
    (`lemma4CounterSys_isOpenLoopSolvable`), yet $H^*(0, 0) = 0$ and
    $K^\varepsilon_1 = -1/\varepsilon \to -\infty$ as $\varepsilon \to 0^+$
    (`lemma4CounterSys_perturbedGain_one`, `lemma4CounterSys_perturbedGain_diverges`, and
    `lemma4CounterSys_not_tendsto_perturbedGain` on $\tilde{\mathbb{N}} = \{0, 1\}$, $m = 1 \le 3 - 2$).
  - Adjusted theorems (`WeakClosedLoop.lean`):
    1. `tendsto_perturbedGain_on_invertible` (Lemma 5) proves $\lim_{\varepsilon \to 0^+}
       K^\varepsilon_t = \Lambda^*_t (H^*(t - 1, 0))^{-1}$ in $L^2(\tilde{\mathbb{N}})$ for every
       finite subset $\tilde{\mathbb{N}} \subseteq \{0, \dots, N - 1\}$ on which $H^*(t - 1, 0)$
       is invertible (automatic at $t = 0$).
    2. Defining the weak closed-loop optimal gain via the Moore–Penrose pseudoinverse
       $K^*_t = \Lambda^*_t (H^*(t - 1, 0))^+$ (`weakClosedLoopOptimalGain`),
       `weakClosedLoopOptimal_of_openLoopSolvable`, `openLoopSolvable_iff_weakClosedLoopSolvable`,
       `openLoopSolvable_iff_weakClosedLoopSolvable_fullHorizon` (for $\{t \mid t < N\}$), and
       `openLoopSolvable_iff_weakClosedLoopSolvable_prefix` (for $\{0, \dots, m_0\}$, $m_0 \le N - 2$)
       establish Theorem 4 unconditionally across all subsets $\tilde{\mathbb{N}} \subseteq \mathbb{N}$.

---

### 6. Totalization Guard in Lemma 4 (`main.tex:742-749`) & Horizon Set Parameterization in Definition 3 (`main.tex:301-325`)

- **Lemma 4 (`tendsto_perturbedValueFn` & `tendsto_perturbedValueFnEReal`, `Perturbation.lean`)**:
  In `main.tex:742-749`, Lemma 4 states $\lim_{\varepsilon \to 0^+} V_\varepsilon(x_0) = V(x_0)$
  without assuming $V(x_0) > -\infty$. Because `Real.sInf` totalizes unbounded-below sets to `0`
  in `ℝ` (witnessed by `lemma4ValueFnCounterSys_real_sInf_divergence` in `Examples.lean`, where
  $J(1, u) = 2 u_0$, `valueFn 1 = 0`, and `perturbedValueFn ε 1 = -1/ε → -∞`), the real-valued
  theorem `tendsto_perturbedValueFn` explicitly guards `Real.sInf` with
  `BddBelow (Set.range (sys.cost x₀))` (i.e. finite $V(x_0) > -\infty$), while the extended-real
  theorem `tendsto_perturbedValueFnEReal` establishes $\lim_{\varepsilon \to 0^+} V_\varepsilon(x_0)
  = V(x_0)$ unconditionally in `EReal` (including when $V(x_0) = -\infty$).
- **Definition 3 (`IsWeakClosedLoopOptimal`, `Basic.lean`)**:
  In `main.tex:301-325`, Definition 3 quantifies over $\tilde{\mathbb{N}} \subseteq \mathbb{N}$
  (taken in `main.tex:191` as $\{0, \dots, m\}$ with $m \le N - 2$, and in Theorem 4
  `main.tex:1022` as the full horizon $\mathbb{N} = \{0, \dots, N - 1\}$). In Lean,
  `IsWeakClosedLoopOptimal` takes an arbitrary `Ntilde : Set ℕ`: at the degenerate boundary
  `Ntilde = ∅` (or `Ntilde ∩ {t | t < N} = ∅`), the feedback constraint on `(Kstar, vstar)` is
  vacuously unconstrained (while `IsOpenLoopOptimal x₀ ustar` still holds), whereas on nonempty
  subsets of `{t | t < N}` (such as `{t | t < N}` itself; see `weakWitnessSys_isWeakClosedLoopOptimal`
  in `Examples.lean`) genuine linear feedback is enforced. Theorem 4 holds for all `Ntilde : Set ℕ`,
  with explicit specializations `openLoopSolvable_iff_weakClosedLoopSolvable_fullHorizon` and
  `openLoopSolvable_iff_weakClosedLoopSolvable_prefix`.

## Source & Attribution

- **Title**: *Weak Closed-loop Solvability for Discrete-time Linear-Quadratic Optimal Control*
- **Author(s)**: Yue Sun, Xianping Wu, Xun Li
- **Copyright**: Copyright © 2025 Yue Sun, Xianping Wu, Xun Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11415 (`arXiv:2502.11415`, version `arXiv:2502.11415v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Summary

The formalization covers all compiled sections (Sections I–VI) of `main.tex`
(`arXiv:2502.11415v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Problem Formulation, FBDEs, Generalized Riccati Equations & Coercivity (Section II, `main.tex:197-679`)**:
  Finite-horizon discrete-time indefinite LQ control systems `LQSystem n m N` on finite index types
  `n`, `m` with symmetric weights $(Q_t, R_t, H)$, uniform boundedness (`IsUniformlyBounded`),
  open-loop solvability (`IsOpenLoopSolvable`), closed-loop solvability (`IsClosedLoopSolvable`),
  weak closed-loop solvability on subsets $\tilde{\mathbb{N}} \subseteq \mathbb{N}$
  (`IsWeakClosedLoopSolvable`), quadratic cost expansion (`cost_add_eq`), forward-backward
  difference equation necessary conditions (Lemmas 1–2: `openLoop_fbde_necessary`,
  `closedLoop_fbde_necessary`), completion of squares (`riccati_completion_of_squares`), Theorem 1
  sufficiency (`closedLoopSolvable_of_riccati`) and necessity/equivalence under surjectivity of the
  closed-loop transition matrix $\Phi_{t,0}$ (`riccati_of_closedLoopSolvable`,
  `closedLoopSolvable_iff_riccati_of_surjective`), and Lemma 3 covering zero-initial-state cost
  non-negativity (`zeroInit_cost_nonneg_of_openLoopSolvable`), cost convexity
  (`convexOn_cost_of_zeroInit_nonneg`), and unique regular Riccati solvability, canonical
  closed-loop optimal strategy existence, and unique open-loop solvability under uniform coercivity
  (`coercive_riccati_unique_solvable`).
- **$\varepsilon$-Perturbation Method for Open-Loop Solvability (Section III, `main.tex:681-917`)**: Theorem 2 on
  regular Riccati solvability, canonical closed-loop optimal strategy existence, and unique
  open-loop solvability of `(LQ)_ε` for $\varepsilon > 0$ under $J(0, u) \ge 0$
  (`perturbed_unique_closedLoop_solvable`), Lemma 4 on value-function convergence
  (`tendsto_perturbedValueFn` on finite $V(x_0)$ and unconditional `tendsto_perturbedValueFnEReal`
  in `EReal`), Theorem 3 giving the TFAE characterization of open-loop solvability via global
  $\varepsilon > 0$ $L^2$-boundedness and strong $L^2$-convergence of $u^\varepsilon(\cdot; x_0)$
  under $J(0, u) \ge 0$ (`openLoopSolvable_tfae_perturbed`), and Corollary 1 on strong convergence of
  $u^\varepsilon$ to an open-loop optimal control
  (`tendsto_perturbedControl_of_openLoopSolvable`).
- **Weak Closed-Loop Solvability (Section IV, `main.tex:919-1092`)**: Strong Frobenius $L^2$-convergence of the
  composite feedback operators $\Lambda^\varepsilon_t = K^\varepsilon_t H_\varepsilon(t - 1, 0)$
  (`tendsto_perturbedLambda_frobenius`), Lemma 5 on convergence of $K^\varepsilon_t$ at steps where
  $H^*(t - 1, 0)$ is invertible (`tendsto_perturbedGain_on_invertible`), state trajectory energy
  bounds and uniform convergence (`stateTraj_norm_sq_bound`, `stateTraj_diff_norm_sq_bound`,
  `tendsto_perturbedState_sup`), and Theorem 4 establishing equivalence between open-loop
  solvability and weak closed-loop solvability via the Moore–Penrose pseudoinverse feedback gain
  $K^*_t = \Lambda^*_t (H^*(t - 1, 0))^+$ (`weakClosedLoopOptimalGain`,
  `weakClosedLoopOptimal_of_openLoopSolvable`, `openLoopSolvable_iff_weakClosedLoopSolvable`,
  `openLoopSolvable_iff_weakClosedLoopSolvable_fullHorizon`,
  `openLoopSolvable_iff_weakClosedLoopSolvable_prefix`).
- **Examples & Witnesses (Sections I–V, `main.tex:99-182, 1098-1210`)**: Formalization of Example 1
  (`example1Sys`) together with concrete counterexamples and non-vacuity witnesses for all points
  documented in `## Formalization Notes`.

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Problem `(LQ)`, Lemma 3 (1)) | [`Basic.lean`](Papers/arxiv_2502_11415/Basic.lean) | `LQSystem`, `IsUniformlyBounded`, `stateTraj`, `cost`, `valueFn`, `cost_add_eq`, `zeroInit_cost_nonneg_of_openLoopSolvable`, `IsOpenLoopSolvable`, `IsClosedLoopSolvable`, `IsWeakClosedLoopSolvable` |
| Section II (Lemmas 1–2) | [`FBDE.lean`](Papers/arxiv_2502_11415/FBDE.lean) | `costateTraj`, `costBilinear_eq_sum_costateTraj`, `openLoop_fbde_necessary`, `closedLoop_fbde_necessary` |
| Section II (Generalized Riccati & Completion of Squares) | [`RiccatiBase.lean`](Papers/arxiv_2502_11415/RiccatiBase.lean) | `riccatiRhat`, `riccatiCross`, `riccatiKhat`, `riccatiOp`, `IsRegularRiccatiSol`, `riccati_completion_of_squares` |
| Section II (Theorem 1) | [`Riccati.lean`](Papers/arxiv_2502_11415/Riccati.lean) | `riccatiBackwardSeq`, `closedLoopSolvable_of_riccati`, `riccati_of_closedLoopSolvable`, `closedLoopSolvable_iff_riccati_of_surjective` |
| Section II (Lemma 3 (2)–(3) / Coercivity) | [`Coercivity.lean`](Papers/arxiv_2502_11415/Coercivity.lean) | `convexOn_cost_of_zeroInit_nonneg`, `coercive_riccati_unique_solvable` |
| Section III (Theorem 2, Lemma 4, Theorem 3, Corollary 1) | [`Perturbation.lean`](Papers/arxiv_2502_11415/Perturbation.lean) | `perturbedSys`, `perturbedRiccatiSeq`, `perturbedGain`, `perturbed_unique_closedLoop_solvable`, `tendsto_perturbedValueFn`, `valueFnEReal`, `perturbedValueFnEReal`, `tendsto_perturbedValueFnEReal`, `openLoopSolvable_tfae_perturbed`, `tendsto_perturbedControl_of_openLoopSolvable` |
| Section IV (Lemma 5, Theorem 4) | [`WeakClosedLoop.lean`](Papers/arxiv_2502_11415/WeakClosedLoop.lean) | `stateProdMat`, `perturbedLambda`, `perturbedLambdaLimit`, `perturbedTransitionLimit`, `tendsto_perturbedLambda_frobenius`, `tendsto_perturbedGain_on_invertible`, `tendsto_perturbedState_sup`, `weakClosedLoopOptimalGain`, `openLoopSolvable_iff_weakClosedLoopSolvable`, `openLoopSolvable_iff_weakClosedLoopSolvable_fullHorizon`, `openLoopSolvable_iff_weakClosedLoopSolvable_prefix` |
| Sections I–V (Example 1 & Formalization-Note Witnesses) | [`Examples.lean`](Papers/arxiv_2502_11415/Examples.lean) | `example1Sys`, `thm1CounterSys`, `coercNonUniqueSys`, `thm3CounterSys`, `zeroSys`, `lemma4CounterSys`, `lemma4ValueFnCounterSys`, `weakWitnessSys` |
