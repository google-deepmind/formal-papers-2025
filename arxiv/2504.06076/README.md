# Mubayi–Spanier (2025): $K_4^-$-Free Triple Systems Without Large Stars in the Complement

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, standard Lean axioms) of Dhruv Mubayi and Nicholas Spanier, *"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`).

## Formalization Notes

Comparison between our Lean 4 formalization in `Papers/arxiv_2504_06076/` and the compiled LaTeX source of Dhruv Mubayi and Nicholas Spanier, *"$K_4^-$-free triple systems without large stars in the complement"* (`arXiv:2504.06076v1`, `2025-04-08`, compiled `main.tex` as distributed in the source archive).

### 1. Theorem 6 (`\label{standard chernoff}`, `main.tex` lines 574–578): Missing `+ t` in Upper-Tail Chernoff Denominator

- **Compiled claim**: Theorem 6 writes the upper-tail Chernoff bound for a finite sum $X = \sum_{\alpha \in J} X_\alpha$ of independent $\{0,1\}$-valued random variables with $\lambda = \mathbb{E}(X)$ and $t \ge 0$ as
  $$\mathbb{P}(X \ge \lambda + t) \le \exp\left(-\frac{t^2}{2\lambda}\right)$$
  (while writing $2(\lambda + t)$ in the lower-tail bound on the next line).
- **Mathematical status**: Does not hold as written for $t > \lambda$ in the upper tail (only the lower tail has denominator $2\lambda$, whereas the standard McDiarmid/Warnke upper-tail bound has denominator $2(\lambda + t)$ or $2(\lambda + t/3)$).
- **Lean counterexample**: `not_verbatim_standard_chernoff_upper` (`Papers/arxiv_2504_06076/Concentration.lean`) exhibits a single Bernoulli random variable $X_0 \sim \mathrm{Ber}(1/10)$ with $\lambda = 1/10$ and $t = 9/10$, giving
  $$\exp\left(-\frac{t^2}{2\lambda}\right) = \exp(-81/20) < \frac{1}{10} = \mathbb{P}(X_0 \ge \lambda + t).$$
- **Formalization**: `chernoff_bernoulli_upper_div_three` proves the sharp Bernstein denominator $2(\lambda + t/3)$ and `chernoff_bernoulli_upper` / `chernoff_bernoulli_upper_of_mean_le` prove the standard $2(\lambda + t)$ denominator used throughout Sections 7.1–7.7.

### 2. Unrestricted Subset Event $\mathcal{N}_i^+$ (`\label{eqn: event N^+ def}`, `main.tex` lines 515, 1055–1074, 1097–1102, 1218–1230, 1437–1450)

- **Compiled claim**: Section 5 (`main.tex` line 515) defines $\mathcal{N}_i^+$ as requiring
  $$|N_{\Gamma_i}(vx) \cap A| \le p |A| (1 + N^{1/4 + \beta})$$
  for **every** vertex pair $vx$, **every** subset $A \subseteq [N]$ (without a minimum size $|A|$), and Section 7.4 proves $\mathcal{N}_{i+1}^+$ while Sections 7.5 and 7.7.1–7.7.2 condition on $\mathcal{N}_i^+$ or $\mathcal{N}_{i+1}^+$.
- **Mathematical status**: Fails at step $i = 1$ as soon as $p(1 + N^{1/4 + \beta}) < 1$ (which holds for all $N \ge 32$ and $\beta \in [0, \beta_0]$): taking a singleton $A = \{w\}$ for any edge $vxw \in \Gamma_1$ gives $|N_{\Gamma_1}(vx) \cap \{w\}| = 1 > p(1 + N^{1/4 + \beta})$, forcing $\Gamma_1 = \emptyset$ on $\mathcal{N}_1^+$.
- **Lean counterexample**: `prob_eventNPlusOrig_step_one_eq` and `tendsto_prob_eventNPlusOrig_step_one_zero` (`Papers/arxiv_2504_06076/Process.lean`) prove that for all $\beta \in [0, \beta_0]$ and $N \ge 32$,
  $$\mathbb{P}(\mathcal{N}_1^+) = (1 - p)^{\binom{N}{3}} \le \exp(-N / 96) \xrightarrow[N \to \infty]{} 0.$$
  (In particular, Section 7.4 in `main.tex` lines 1065–1072 applies Theorem 6's `2\lambda` denominator `2p|A|` without `+ t`, masking the small-mean Poisson regime when $|A|$ is small, and writes $N^{2+A}$ in the union bound; later sections apply $\mathcal{N}_i^+$ / $\mathcal{N}_{i+1}^+$ to subsets $A$ that are not uniformly large without a lower bound on $|A|$.)
- **Formalization**: Without weakening any of the main results (`main_theorem`, `mainSn`, `ramsey3Graph_k4Minus_star3Graph_lower`, `ramsey3Graph_k4Minus_star3Graph_theta`), we replace $\mathcal{N}_i^+$ in `eventG` (`\mathcal{G}_i`) by three mutually consistent mechanisms:
  1. Unrooted distinct-pair codegree event `eventPPair` ($\widetilde{\mathcal{P}}_i$: $|N_{E_i}(ab) \cap N_{E_i}(cd)| \le i \log^9 N$ for all distinct pairs $\{a, b\} \ne \{c, d\}$), proved with failure probability $\le N^{-K}$ (`StepPPairPlus.lean`), which handles Section 7.2 ($\mathcal{P}_{i+1}$), Section 7.3 ($\mathcal{P}_{i+1}^+$), and Section 7.4 ($\mathcal{N}_{i+1}$).
  2. Heavy-pair filtration `heavyPairsPicked` (`LightClosure.lean`, `StepQPlus.lean`, `StepX1.lean`), separating open triggers $e$ containing $x$ with a heavy witness pair $g \cap e$ (threshold `zHeavy N i m` $= \sigma^4 q_i^2 m \le |N_{E_i}(P) \cap (A \cup B)|$, with $m = |B| \ge s$ in Section 7.5 and $m = n$ in Section 7.7.1) from light closures `sHatLight` / `xLight` controlled via McDiarmid–Warnke bounded differences on $\widetilde{\mathcal{P}}_i$.
  3. Warnke's bounded-overlap inequality (Theorem 8) for $\widehat{X}_2$, subset-split conditioning on $O_x = \{e \in O_i : x \in e\}$ together with `heavyPairsGamma` and Lemma 13 (`Intersecting Sets Lemma`) on $\widetilde{\mathcal{P}}_{i+1}$ for $X_2^A$ and $X_2^B$, and deterministic Lemma 13 bounds for $X_2^{AB}$ and $X_2^{\mathrm{nr}}$ (`StepQ23.lean`, `StepQ2Hat.lean`) in Section 7.7.2 ($X_2$).

### 3. Lemma 12 (`\label{Q event lemma}`, `main.tex` lines 1151–1160): Heavy-Pair Allowance in $X_1$

- **Compiled claim**: Lemma 12 (`main.tex` lines 1151–1160) states $X_1 \ge |O_i(A,B,x)| (q_{i+1}/q_i - 8 \sigma^{3/2} q_i)$ with failure probability bounded on $\neg \mathcal{Q}_{A,B,x} \cap \mathcal{N}_{i+1} \cap \mathcal{P}_{i+1}$, relying on $\mathcal{N}_i^+$ in Section 7.7.1 (`main.tex` lines 1218–1230) and $\mathcal{N}_{i+1}^+$ in Section 7.7.2 (`main.tex` lines 1437–1450).
- **Statement note & formalized repair**: Because $\mathcal{N}_i^+$ fails at step $1$ (`tendsto_prob_eventNPlusOrig_step_one_zero`), the proof replaces $\mathcal{N}_i^+$ and $\mathcal{N}_{i+1}^+$ by the heavy-pair filtration on $\widetilde{\mathcal{P}}_i$ and $\mathcal{Q}_i^+$. Under this filtration, the omitted heavy-pair closures $X_{\mathrm{light}} - X_1$ are bounded deterministically on $\mathcal{N}_{i+1}$ (`xLight_sub_x1Count_le_of_eventN` in `StepX1.lean`) by $55 \sigma q_i^2 \sqrt{N} n + 8 \sigma^4 q_i^2 n^2$, where $8 \sigma^4 q_i^2 n^2$ is absorbed into the $\frac{1}{2} \sigma^{3/2} q_i |O_i(A,B,x)|$ slack of Lemma 12. The single-triple event `eventQABx` (`StepQ.lean`) therefore includes the additive heavy-pair allowance $-55 \sigma q_i^2 \sqrt{N} n$ in the $X_1$ lower bound and `stepCoin_not_eventQABx_inter_le` pairs $\neg \mathcal{Q}_{A,B,x}$ with $\mathcal{N}_{i+1} \cap \widetilde{\mathcal{P}}_{i+1}$ (without requiring $\mathcal{P}_{i+1}$). Together with the $X_2$ constant $100$, this changes the intermediate constant $100$ in `main.tex` lines 1179–1182 to $55 + 100 = 155$ (and $400/C$ in line 1196 to $320/C$), leaving $\mathcal{Q}_{i+1}$, `secondary_lemma`, `main_lemma` (for the repaired good event `eventG`), and all downstream bounds (`main_theorem`, `mainSn`, `ramsey3Graph_k4Minus_star3Graph_lower`, `ramsey3Graph_k4Minus_star3Graph_theta`) intact for $C > 550 / (\delta^2 \sqrt{\beta})$.

### Minor Non-Falsifying Indexing & Calculation Slips (Handled Quietly)

Several local slips in `main.tex` do not invalidate any exported lemma or theorem when proof steps are written carefully in Lean:
- `main.tex` line 358: writes $w \in [N] \setminus \{u, v, w\}$ instead of $[N] \setminus \{u, v, x\}$ (`setS` in `Process.lean` excludes $\{u, v, x\}$, matching Figure 1).
- `main.tex` lines 377 and 422 (Figure 1): repeats label $T_i(x, uv)$ beneath the right-hand dashed subfigure depicting $R_i(x, uv)$ (correctly described in the caption at line 444 and defined at line 353).
- `main.tex` line 653 (proof of Lemma 11): writes $|J|(2 q_i)\pi_i\sqrt{N}$ instead of $|J|(6 q_i)\pi_i\sqrt{N}$ (omitting the 3-root factor when bounding $|\hat{S}_i(f)|$; the statement of Lemma 11 at line 647 already has $6$, matching `sum_card_sHat_inter_le` in `Process.lean`).
- `main.tex` line 774 (proof of $\neg \mathcal{P}$, bound on $\mathbb{E}(X)$ for $|R_{i+1}(x, uv)|$): omits the factor $2$ on the cross term when expanding $(q_{i+1}/q_i - 5\sigma^{3/2} q_i)^2$, writing $-5 q_{i+1} q_i^2 \sigma^{3/2} N$ instead of $-10 q_{i+1} q_i^2 \sigma^{3/2} N$, and replaces $(1 - p)^{-i \log^9 N}$ by $1 + p I \log^9 N$ (`StepPR.lean`, `StepNP.lean`).
- `main.tex` line 794 (proof of $\neg \mathcal{P}$, bound on $|R_{i+1}(x, uv)|$): simplifies $16/200$ as $4/25$ instead of $2/25$ in the exponential tail (`stepCoin_setR_gt_le` in `StepPR.lean` proves the exact $2/25$ exponent).
- `main.tex` line 844 (Subcase 1b of $\neg \mathcal{P}$): places $z \in U_i(x, u, v, w_3)$ using $xuv \in O_i$ whereas $\mathcal{P}_i$ quantifies over all triples $(x, u, v)$; `StepP.lean` bounds all distinct-pair intersections uniformly via `eventPPair` without requiring $xuv \in O_i$.
- `main.tex` line 1758 (Appendix proof of Lemma 3): writes $\Psi'''(i\sigma) = -6(\Psi'(i\sigma))^3(1 + 2\Psi^2(i\sigma))$ instead of $6(\Psi'(i\sigma))^3(12\Psi^2(i\sigma) - 1)$; `Trajectory.lean` (`abs_deriv_psiDeriv2_le`) proves the exact third-derivative bound cleanly.

## Source & Attribution

- **Title**: *$K_4^-$-free triple systems without large stars in the complement*
- **Author(s)**: Dhruv Mubayi, Nicholas Spanier
- **Copyright**: Copyright © 2025 Dhruv Mubayi, Nicholas Spanier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.06076 (`arXiv:2504.06076v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results Formalized

All declarations in `Papers/arxiv_2504_06076/` live in `namespace Papers.arxiv_2504_06076` and are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `TauCeti.UniformHypergraph 3 (Fin N)`, `SimpleGraph`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.cond`, `PMF`, and `Finset.exists_isHypergraphRamsey₂`:

- **Theorem 2 (`main_theorem`)**: For all $\delta \in (0, 1]$, $\beta \in (0, \beta_0)$ (`betaZero`), $C > D_0 / (\delta^2 \sqrt{\beta})$ (`D₀ = 550`), and sufficiently large $N$, with $n = \lfloor C \sqrt{N \log N} \rfloor$, there exists a $K_4^-$-free $3$-uniform hypergraph $H$ on `Fin N` whose bipartite link counts satisfy $(1 - \delta)\rho n^2 \le e_{H,x}(A, B) \le (1 + \delta)\rho n^2$ for all disjoint $n$-subsets $A, B$ and $x \notin A \cup B$. Verified jointly non-vacuous in `main_theorem_joint_witness_nonvacuous`.
- **Theorem 1 (`mainSn` and `ramsey3Graph_k4Minus_star3Graph_lower`)**: There exists $c > 0$ such that for large $N$, a $K_4^-$-free $3$-graph on $N$ vertices contains no $3$-star `star3Graph n` of size $n = \lfloor c \sqrt{N \log N} \rfloor$ in its complement; equivalently $r(K_4^-, S_n) \ge c_0 n^2 / \log n$ for all $n \ge 2$.
- **Tight Asymptotic Order (`ramsey3Graph_k4Minus_star3Graph_theta`)**: $r(K_4^-, S_n) = \Theta(n^2 / \log n)$ for all $n \ge 2$ (combining Theorem 1 with the `Ramsey` upper bound).
- **Lemmas 4–5 and All Concentration/Nibble Steps**: Deterministic ODE trajectory approximations (Lemma 3), repaired standard Chernoff / McDiarmid–Warnke / bounded-overlap / Krivelevich concentration inequalities (Theorems 6–9), Markovian Rödl nibble Markov chain, one-step conditional survival bounds for $\mathcal{N}_i$, $\widetilde{\mathcal{P}}_i$, $\mathcal{P}_i$, $\mathcal{P}_i^+$, $\mathcal{Q}_i^+$, $\mathcal{Q}_i$ (including Lemma 12 and Lemma 13), and terminal $K_4^-$-destruction analysis ($\mathcal{T}$).

## Scope Notes & Formalization Notes

- Every theorem and proof is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no external `megatheorem`s or conjecture hypotheses are used.
- Theorem 6's upper-tail Bernstein/Chernoff denominator is formalized with the standard repaired denominator $2(\lambda + t)$ rather than $2\lambda$, and the paper's unrestricted subset codegree event $\mathcal{N}_i^+$ is replaced by the unrooted pair-codegree bound `eventPPair` ($\widetilde{\mathcal{P}}_i$), heavy-pair filtration (`LightClosure.lean`, `StepX1.lean`), and subset-split conditioning (`StepQ2Hat.lean`) so that `eventQ`, `eventT`, and Theorems 1–2 hold cleanly (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2504_06076.lean`: Root export module importing all 17 paper modules.
- `Papers/arxiv_2504_06076/Defs.lean`: Hypergraph $K_4^-$-freeness, $3$-stars, Ramsey numbers, link counts, intersecting sets (Lemma 13), and upper bound `ramsey3Graph_k4Minus_star3Graph_upper`.
- `Papers/arxiv_2504_06076/Trajectory.lean`: Continuous ODE trajectory $\Psi$, parameters $\beta_0, \sigma, p, I, q_i, \pi_i, \hat{p}_{e,i}, \rho, s, \tau_i$, Lemma 3 (`eqn:sigmaqN`), and asymptotic estimates.
- `Papers/arxiv_2504_06076/Concentration.lean`: Bernoulli product measures, Theorems 6–9 (repaired Chernoff, McDiarmid–Warnke, limited-overlap Chernoff, Krivelevich maximal disjoint family bound), and Theorem 6 counterexample `not_verbatim_standard_chernoff_upper`.
- `Papers/arxiv_2504_06076/ProcessBase.lean`: Nibble states `NibbleState`, deterministic transition operators, closed/removed sets $Y_{i+1}, C_{i+1}^1, C_{i+1}^2$, single-step coin product space `StepCoin`, and subset-split conditioning.
- `Papers/arxiv_2504_06076/Process.lean`: Nibble Markov measure `nibbleMeasure`, pseudorandomness events $\mathcal{N}_i, \mathcal{P}_i, \widetilde{\mathcal{P}}_i, \mathcal{P}_i^+, \mathcal{Q}_i^+, \mathcal{Q}_i, \mathcal{G}_i, \mathcal{T}$, Lemma 10 (`probability C^1 or Y`), Lemma 11 (`S_e intersection J`), and counterexample `tendsto_prob_eventNPlusOrig_step_one_zero` for $\mathcal{N}_1^+$.
- `Papers/arxiv_2504_06076/StepNP.lean`: Conditional trajectory-step reduction, disjoint-block independence, and Section 7.1 ($\neg \mathcal{N}_{i+1}$).
- `Papers/arxiv_2504_06076/StepPPairPlus.lean`: Unrooted pair-codegree event $\widetilde{\mathcal{P}}_{i+1}$ and Section 7.3 ($\neg \mathcal{P}_{i+1}^+$).
- `Papers/arxiv_2504_06076/StepPR.lean`: Section 7.2 bounds on $T_{i+1}$ and $R_{i+1}$.
- `Papers/arxiv_2504_06076/StepP.lean`: Section 7.2 decomposition for $S_{i+1}$ and conditional bound for $\neg \mathcal{P}_{i+1}$.
- `Papers/arxiv_2504_06076/LightClosure.lean`: Heavy-pair filtration and expected value of light closures `xLight`.
- `Papers/arxiv_2504_06076/StepQPlus.lean`: Exponential concentration of `xLight` and Section 7.5 ($\neg \mathcal{Q}_{i+1}^+$).
- `Papers/arxiv_2504_06076/StepX1.lean`: Heavy-pair gap bound on $\mathcal{N}_{i+1}$ and Section 7.7.1 exponential concentration for $X_1$.
- `Papers/arxiv_2504_06076/StepQ23.lean`: Section 7.7.3 concentration for $X_3$, structural split of $X_2$ across heavy pairs, and deterministic Lemma 13 bounds for $X_2^{AB}$ and $X_2^{\mathrm{nr}}$.
- `Papers/arxiv_2504_06076/StepQ2Hat.lean`: Bounded-overlap concentration for $\widehat{X}_2$, subset-split conditioning for $X_2^A, X_2^B$, and combined Section 7.7.2 concentration for $(X_2, X_3)$.
- `Papers/arxiv_2504_06076/StepQ.lean`: Section 7.6 Lemma 12 (`eventQABx`), deterministic deduction of $\mathcal{Q}_{i+1}$, and conditional bound on $\neg \mathcal{Q}_{i+1}$.
- `Papers/arxiv_2504_06076/Terminal.lean`: Section 8 terminal $K_4^-$-destruction analysis and second half of Lemma 5 (`measureReal_not_eventT_and_goodUpTo_le_rpow`).
- `Papers/arxiv_2504_06076/MainTheorem.lean`: Lemma 5 (`secondary_lemma`), Lemma 4 (`main_lemma`), Theorem 2 (`main_theorem`), `main_theorem_joint_witness_nonvacuous`, Theorem 1 (`mainSn`, `ramsey3Graph_k4Minus_star3Graph_lower`), and Eq. (2) (`ramsey3Graph_k4Minus_star3Graph_theta`).
