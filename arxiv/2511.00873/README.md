# Tightness and Exponential Tightness in Generalised Jackson Networks (`arXiv:2511.00873`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of A. Puhalskii, *"On tightness and exponential tightness in
generalised Jackson networks"* (`arXiv:2511.00873`, compiled source
`arxiv.tex`).

## Source & Attribution

- **Title**: *On tightness and exponential tightness in generalised Jackson networks*
- **Author(s)**: A. Puhalskii
- **Copyright**: Copyright © 2026 A. Puhalskii (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00873 (`arXiv:2511.00873v5`, staged source dated 2026-04-08); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Main results (Theorem 2.1)**: All three parts of Theorem 2.1
  (large-deviation exponential tightness eq. (26), normal-deviation tightness
  eq. (27), and moderate-deviation exponential tightness eq. (28) under both the
  $L^{2+\varepsilon}$ moment branch 3(a) and the stretched-exponential branch 3(b)) are proved on
  canonical stationary subcritical generalised Jackson networks (`GeneralizedJacksonNetwork`,
  `IsStationarySubcriticalGJN`).
- **Auxiliary identities & direct proof path**: Rather than routing the main proofs through the
  five Section 3 auxiliary derivations (eq. (17), eq. (15), eq. (23),
  eq. (4), and the $B_l(-s) \ge -s$-relaxed step in eq. (10)) documented under
  [`## Formalization Notes`](#formalization-notes), the proofs of Theorem 2.1
  proceed directly via the $w$-weighted Lyapunov contraction
  (`IsStationarySubcriticalGJN.lyapWeight_le_of_horizon`) and primitive oscillation decomposition
  (`IsStationarySubcriticalGJN.measureReal_oscillation_ge_le`). `ReflectionErrata.lean` and
  `HatBoundErrata.lean` formalize eq. (25), eq. (11) verbatim, counterexamples to
  eq. (17), eq. (15), eq. (23), eq. (4), and the $B_l(-s) \ge -s$-relaxed
  step in the proof of eq. (10), together with repaired bounds.
  `TightnessWitnesses.lean` constructs concrete, non-degenerate stationary subcritical $2$-station
  tandem networks inhabiting every branch of Theorem 2.1 simultaneously.
- **Completeness**: Every mathematical definition, model equation (eq. (2), eq. (1),
  eq. (5)), auxiliary lemma (Lemma 3.1), Section 3 identity/bound
  (eq. (8), eq. (9), eq. (16), eq. (25), eq. (11), plus
  counterexamples and repairs for eq. (17), eq. (15), eq. (23), eq. (4),
  and eq. (10)), and main theorem (Theorem 2.1, Parts 1, 2, 3(a), 3(b), and 3)
  in `arxiv.tex` is formalized in full.

## Formalization Notes

During formalization of `arXiv:2511.00873` (`arxiv.tex`, staged
2026-04-08), five intermediate bounds in Section 3 were found to
require adjustments as stated; none affect the validity of the main tightness and exponential
tightness theorems (Theorem 2.1, Parts 1, 2, and 3), which are proved directly via
`IsStationarySubcriticalGJN.lyapWeight_le_of_horizon` and
`IsStationarySubcriticalGJN.measureReal_oscillation_ge_le`.

1. **Reflection bound eq. (17) (`arxiv.tex:577–584`, `arXiv:2511.00873`)**: Moving the
   nonnegative resolvent $\hat{P} = (I - P^\top)^{-1}$ inside the pathwise infimum/supremum in
   $\varphi(t) \le -\inf_{s \le t}(\hat{P}\overline{Q}(s) - \hat{\nu} s) \wedge 0 = \max(\sup_{s \le t}(\hat{\nu} s - \hat{P}\overline{Q}(s)), 0)$
   does not hold when different coordinates attain their extrema at distinct times $s \le t$. On
   the concrete stationary subcritical $2$-station tandem network `tandemNet` under `tandemMeasure`
   (equilibrium arrivals of periods $(1, 30)$, deterministic service times $(3/4, 3/8)$, routing
   $0 \to 1 \to \text{exit}$, $\hat{\nu}_1 = 49/30$; `isStationarySubcriticalGJN_tandem`,
   `tandem_nondegenerate`), `Papers.arxiv_2511_00873.counterexample_eq17` (over $[0, 1]$) and
   `Papers.arxiv_2511_00873.counterexample_eq17_twoSided` (over $(-\infty, 1]$ via
   `tandemCenteredQTwoSided`) establish strict violation on $(0, 1) \times (1, 28)$ (probability
   $9/10$) at $t = 1$. Keeping $\hat{P}$ outside the coordinatewise supremum yields the universally
   valid repair `Papers.arxiv_2511_00873.idleness_le_resolvent_sup_repaired`:
   $$\varphi_k(t) \le \Bigl(\hat{P}\,\max\Bigl(\sup_{0 \le s \le t}
     (\nu_j s - \overline{Q}_j(s)),\, 0\Bigr)_{j \in \mathcal{K}}\Bigr)_k.$$
2. **Stationary-supremum queue bound eq. (15) (`arxiv.tex:608–617`, `arXiv:2511.00873`)**:
   Since $\hat{Q}(t) = \hat{P}\overline{Q}(t) - \hat{\nu} t + \varphi(t)$ (`hatQ_eq`), the
   inside-supremum bound eq. (15) likewise fails strictly at $t = 1$ on $(0, 1) \times (1, 28)$
   for `tandemNet` (`Papers.arxiv_2511_00873.counterexample_eq15` and
   `Papers.arxiv_2511_00873.counterexample_eq15_twoSided`), and is repaired for every stationary
   subcritical GJN by `Papers.arxiv_2511_00873.hatQ_le_resolvent_sup_repaired`:
   $$\hat{Q}_k(t) \le (\hat{P}\overline{Q}(t))_k - \hat{\nu}_k t +
     \Bigl(\hat{P}\,\max\Bigl(\sup_{0 \le s \le t}
       (\nu_j s - \overline{Q}_j(s)),\, 0\Bigr)_{j \in \mathcal{K}}\Bigr)_k.$$
3. **Infinite-horizon tail bound eq. (23) (`arxiv.tex:626–631`, `arXiv:2511.00873`)**:
   Inherited from eq. (15), the inside-supremum infinite-horizon tail bound fails at
   general multivariate thresholds $u \in \mathbb{R}_+^K$; at $u = (1, 3/2)$ on `tandemNet` and
   `tandemCenteredQTwoSided` (`Papers.arxiv_2511_00873.counterexample_eq23`), the right-hand
   side has probability at most $1/15$ while $\mathbf{P}(\hat{Q}(0) \ge u) \ge 1/8$.
4. **Arrival maximal union bound eq. (4) in Lemma 3.1 (`arxiv.tex:660–668`, `arXiv:2511.00873`)**:
   Passing from the $K$-station sum (`arxiv.tex:695–697`) to a coordinatewise union bound omits a
   factor $1/K$ on the threshold $\frac{\breve{v}\hat{u}}{\hat{v}\hat{r}}$.
   `Papers.arxiv_2511_00873.counterexample_eq4` exhibits $(P, A)$ arrival-routing primitives with
   $K = 2$, $P = \bigl(\begin{smallmatrix} 0 & 1/2 \\ 0 & 1/2 \end{smallmatrix}\bigr)$ ($\hat{r} = 2$,
   $v = (1, 1)$), $\xi_k \equiv 1$ in equilibrium (realizable as the $(P, A)$ marginal of any
   stationary subcritical GJN with $\mu > \hat{P}\lambda = (1, 3)$), $\alpha = (1/10, 1/10)$, and
   $u = (1/2, 5/2)$ where the unscaled right-hand side vanishes while the left-hand side has
   probability at least $1/400$. Dividing the threshold by $K$ ($\frac{\breve{v}\hat{u}}{K\hat{v}\hat{r}}$)
   gives the valid bound `Papers.arxiv_2511_00873.hatArr_sup_bound_repaired` for all $K \ge 1$.
5. **Routed-departure maximal union bound eq. (10) in Lemma 3.1 (`arxiv.tex:669–674, 708–732`, `arXiv:2511.00873`)**:
   (a) After applying $0 \ge B_l(-s) \ge -s$ to replace $D_l(-s) = S_l(B_l(-s))$ with $S_l(-s)$,
   passing from the $K$-station sum (`arxiv.tex:720–725`) to the coordinatewise union bound omits
   the factor $1/K$ on $\frac{\breve{v}\hat{u}}{\hat{v}\hat{r}}$.
   `Papers.arxiv_2511_00873.counterexample_eq10` sets $B_0(s) = s$ (testing the intermediate
   $B_l(-s) \ge -s$-relaxed proof step at `arxiv.tex:718–731` and the unscaled $B_l(s) \le s$ union
   bound; note $B_0(s) \equiv s$ has full utilization rather than strict subcriticality $\rho_0 < 1$)
   with $K = 2$, $P = \bigl(\begin{smallmatrix} 1/4 & 1/4 \\ 0 & 1/2 \end{smallmatrix}\bigr)$
   ($\hat{r} = 2$, $v = (1, 1)$), $l = 0$, $\eta_0 \equiv 1$, independent i.i.d. routing with
   probabilities $(1/2, 1/4, 1/4)$, $\alpha = (1/2, 1/2)$, and $u = (3/10, 3/5)$ so the unscaled
   right-hand side vanishes while the relaxed left-hand side has probability $\ge 1/40$. Dividing
   the threshold by $K$ ($\frac{\breve{v}\hat{u}}{K\hat{v}\hat{r}}$) yields
   `Papers.arxiv_2511_00873.hatRoute_sup_bound_repaired` for every nonexplosive service process
   and every $B_l(s) \le s$. (b) In addition, eq. (25) (`arxiv.tex:641`) contains
   $-\hat{\Phi}_l(D_l(-s))$ (where $D_l(-s) \le 0$), whereas eq. (10) (`arxiv.tex:670`) writes
   $-\hat{\Phi}_l(-D_l(-s))$ (reversing the argument sign inside $\overline{\Phi}_l$, which flips
   the sign of the centered routing vector when translating $D_l(-s)$ to $m = -D_l(-s) \ge 0$).

## Module Architecture

| Module | Contents |
| :--- | :--- |
| [`Model.lean`](Papers/arxiv_2511_00873/Model.lean) | Canonical carrier `GeneralizedJacksonNetwork`, `IsStationarySubcriticalGJN`, conservation and resolvent identities eq. (8), eq. (9) (`QVec_eq`, `QVec_sub_QVec_eq`), and eq. (16) (`Q_le_hatQ`) |
| [`PathBounds.lean`](Papers/arxiv_2511_00873/PathBounds.lean) | $w$-weighted Lyapunov horizon contraction, stationary geometric telescoping, busy-time equilibrium excess bound, centered increment i.i.d. properties, and oscillation decomposition |
| [`TightnessLD.lean`](Papers/arxiv_2511_00873/TightnessLD.lean) | Exponential tail bound (`exponential_tail_Q`) and Theorem 2.1 Part 1 (`theorem_tight_part1`, eq. (26)) |
| [`TightnessND.lean`](Papers/arxiv_2511_00873/TightnessND.lean) | Uniform $L^2$ Kolmogorov tail bound and Theorem 2.1 Part 2 (`theorem_tight_part2`, eq. (27)) |
| [`TightnessMD.lean`](Papers/arxiv_2511_00873/TightnessMD.lean) | Truncated Fuk–Nagaev and stretched-exponential Nagaev tail bounds, and Theorem 2.1 Parts 3(a), 3(b), and 3 (`theorem_tight_part3a`, `theorem_tight_part3b`, `theorem_tight_part3`, eq. (28)) |
| [`PhaseShift.lean`](Papers/arxiv_2511_00873/PhaseShift.lean) | Product equilibrium excess measure `prodEqMeasure`, circular phase-shift invariance, and periodic lattice counting functions |
| [`TandemWorkload.lean`](Papers/arxiv_2511_00873/TandemWorkload.lean) | Deterministic tandem busy-time antiderivative (`prim0`) and finite-lookback Reich workload (`reichWorkload1`) with Skorohod reflection identity |
| [`TandemNetwork.lean`](Papers/arxiv_2511_00873/TandemNetwork.lean) | Parameterized $2$-station stationary subcritical deterministic tandem GJN `genTandemNet` and specialization `tandemNet` |
| [`ReflectionErrata.lean`](Papers/arxiv_2511_00873/ReflectionErrata.lean) | Counterexamples to eq. (17), eq. (15), and eq. (23), two-sided stationary extension `tandemCenteredQTwoSided`, and repaired resolvent-supremum bounds |
| [`HatBoundErrata.lean`](Papers/arxiv_2511_00873/HatBoundErrata.lean) | Resolvent net-input identity eq. (25), $1/K$ repairs for eq. (4) and eq. (10), counterexamples to eq. (4) (on `(P, A)` arrival-routing primitives) and the $B_l(-s) \ge -s$-relaxed step in eq. (10), and verbatim proof of eq. (11) |
| [`TightnessWitnesses.lean`](Papers/arxiv_2511_00873/TightnessWitnesses.lean) | Joint non-degenerate tandem witnesses for `theorem_tight_part1`, `theorem_tight_part2`, `theorem_tight_part3a`, `theorem_tight_part3b`, and `theorem_tight_part3` |

### Shared Library Dependencies

* `PaperLib/Probability/Queueing/SubstochasticRouting.lean` (spectral stability, Neumann
  resolvent, $w$-weights, contraction slack, heavy-traffic drift asymptotics, Perron–Frobenius
  left eigenvector)
* `PaperLib/Probability/Renewal/DelayedEquilibrium.lean` (Tonelli moments/exponential moments of
  `equilibriumExcessLaw`, delayed renewal nonexplosion, finite-horizon counting supremum reductions)
* `PaperLib/Probability/Concentration/ProhorovPeeling.lean` (Prohorov dyadic peeling and
  exponential, Kolmogorov, Fuk–Nagaev, and stretched-exponential maximal inequalities)

## Source Correspondence

| Source Label (`arxiv.tex`) | Lean Declaration(s) | Status |
| :--- | :--- | :--- |
| eq. (2), eq. (1), eq. (5) (`L306–320`) | `GeneralizedJacksonNetwork.{A,S,busyTime,D,Phi}`, `IsStationarySubcriticalGJN.conservation` | Faithful |
| eq. (8), eq. (9), eq. (16) (`L537–602`) | `centeredQ_def`, `QVec_eq`, `QVec_sub_QVec_eq`, `hatQ_eq`, `hatQ_sub_hatQ_eq`, `Q_le_hatQ` | Faithful |
| eq. (17), eq. (15), eq. (23) (`L577–631`) | `counterexample_eq17*`, `counterexample_eq15*`, `counterexample_eq23`, `idleness_le_resolvent_sup_repaired`, `hatQ_le_resolvent_sup_repaired` | Discrepancies documented and repaired (`## Formalization Notes`) |
| eq. (25) (`L639–643`) | `hatP_mulVec_centeredQ_sub_eq` | Faithful |
| Lemma 3.1 (eq. (4), eq. (10), `L656–674, 708–732`) | `counterexample_eq4`, `counterexample_eq10`, `hatArr_sup_bound_repaired`, `hatRoute_sup_bound_repaired` | $1/K$ discrepancy in eq. (4) and relaxed step of eq. (10) documented and repaired (`## Formalization Notes`) |
| Lemma 3.1 (eq. (11), `L675–681`) | `centeredDep_sup_bound_eq11` | Faithful |
| Theorem 2.1 Part 1 (eq. (26), `L468–472`) | `theorem_tight_part1`, `witness_theorem_tight_part1` | Faithful |
| Theorem 2.1 Part 2 (eq. (27), `L473–483`) | `theorem_tight_part2`, `witness_theorem_tight_part2` | Faithful |
| Theorem 2.1 Part 3(a) (eq. (28), `L484–496, 503`) | `theorem_tight_part3a`, `witness_theorem_tight_part3a` | Faithful |
| Theorem 2.1 Part 3(b) (eq. (28), `L484–492, 497–503`) | `theorem_tight_part3b`, `witness_theorem_tight_part3b` | Faithful |
| Theorem 2.1 Part 3 (eq. (28), `L484–503`) | `theorem_tight_part3`, `witness_theorem_tight_part3` | Faithful |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2511_00873'
```
