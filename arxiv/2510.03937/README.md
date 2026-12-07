# Formalization of *A Transience Criterion for Uniformly Bounded Markov Chains with Asymptotically Zero Mean Drift* (`arXiv:2510.03937v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Transience Criterion For Uniformly Bounded Markov Chains With Asymptotically Zero Mean Drift*
- **Author(s)**: Dan Andrei Tudor
- **Source**: https://arxiv.org/abs/2510.03937 (`arXiv:2510.03937v1`, submitted October 4, 2025)
- **Copyright**: Copyright © 2025 Dan Andrei Tudor, retained under CC BY 4.0.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed on an "as-is" basis without warranties or conditions of any kind (see Section 5 of the CC BY 4.0 legal code at https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_03937.lean` and `Papers/arxiv_2510_03937/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from `arXiv:2510.03937v1`. No endorsement by, or affiliation with, the original author is implied.

---

## Mathematical Scope

This directory contains a complete formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of `arXiv:2510.03937v1`. Every definition, theorem, lemma,
corollary, and concrete Markov chain example in Sections 1–4 of the preprint is formalized and
proved on canonical discrete-time Markov kernels (`ProbabilityTheory.Kernel ℕ ℕ` with
`IsMarkovKernel` and `Kernel.IsIrreducible Measure.count`) inside `namespace Papers.arxiv_2510_03937`,
including full proofs of the classical Foster–Lyapunov criteria cited in Section 2, Kaplan's
non-ergodicity criterion in Section 3, and the Karlin–McGregor birth–death classification used in
Section 4.

Reusable general-state-space Foster–Lyapunov transience criteria (the exterior supermartingale
transience theorem of Mertens, Samuel-Cahn, and Zamir and the bounded-jump positive-drift
transience theorem of Fayolle, Malyshev, and Menshikov) are proved in
`PaperLib/Probability/MarkovChain/LyapunovTransience.lean`.

The paper's main results in Section 4 (`Theorem 4.3` and `Corollary 4.4`) hold verbatim without
modification.

---

## Formalization Notes

Three minor typographical/boundary discrepancies in `arXiv:2510.03937v1` (`mean_drift_conditions.tex`)
are documented below together with standing-assumption-compliant counterexamples and repaired
theorems/constructions:

1. **Sign in Foster's Criterion (`Theorem 2.1`, `mean_drift_conditions.tex:78-84`, `arXiv:2510.03937v1`)**:
   Equation `(2.1)` prints $\sum_{j \in \mathbb{N}_0} p_{ij}(f(j) - f(i)) \le \epsilon$
   for some $\epsilon > 0$, rather than $\le -\epsilon$ as in Foster (1953) and as used in the
   paper's own proofs of `Corollary 2.2` (`mean_drift_conditions.tex:95`) and `Lemma 3.2`
   (`mean_drift_conditions.tex:149`, which explicitly writes $\sum_{j \in \mathbb{N}_0} p_{ij}(j - i) \le -\epsilon$).
   Under the literal $\le \epsilon$ hypothesis, the reflected nearest-neighbor Markov chain on
   $\mathbb{N}$ with $p_{0,1} = 1$ and $p_{i,i+1} = 2/3$, $p_{i,i-1} = 1/3$ for $i \ge 1$ (taking
   $N = 1$, $\epsilon = 1 > 0$, and $f(i) = i$) is irreducible and satisfies all stated hypotheses
   yet every state is transient (`Papers.arxiv_2510_03937.exists_counterexample_foster_pos_eps`).
   Replacing $\le \epsilon$ with $\le -\epsilon$ yields Foster's positive recurrence theorem
   (`Papers.arxiv_2510_03937.isPositiveRecurrent_of_foster_nat`), from which all downstream
   results are proved.
2. **Boundary Dominance in the Fayolle–Malyshev–Menshikov Criterion (`Theorem 2.3`, `mean_drift_conditions.tex:102-108`, `arXiv:2510.03937v1`)**:
   The statement omits the condition from Fayolle, Malyshev, and Menshikov (1995, Theorem 2.2.7)
   that $f$ attains a value outside $\{0, \dots, N-1\}$ strictly exceeding $\max_{0 \le i < N} f(i)$.
   Without this boundary-dominance condition, the irreducible positive-recurrent Markov chain on
   $\mathbb{N}$ with $p_{0,j} = 2^{-j}$ for $j \ge 1$ ($p_{0,0} = 0$) and $p_{i,0} = p_{i,i+1} = 1/2$
   for $i \ge 1$, together with $N = 1$, $\epsilon = 1$, $d = 3$, $f(0) = 2$, and $f(i) = 0$ for
   $i \ge 1$, satisfies all stated hypotheses while remaining positive recurrent
   (`Papers.arxiv_2510_03937.exists_counterexample_fayolle_without_boundary_dominance`).
   Including $\exists k \ge N,\ \forall i < N,\ f(i) < f(k)$ yields
   `Papers.arxiv_2510_03937.isTransient_of_fayolle_nat` (and holds automatically for $f(i) = i$
   with $k = N$ in `Lemma 3.13`, `Papers.arxiv_2510_03937.isTransient_of_isUniformlyBounded_liminf_pos`).
3. **Small-State Transition Weights in `Example 4.1` (`mean_drift_conditions.tex:310-315`, `arXiv:2510.03937v1`)**:
   The transition formula $p_{i,i-1} = \frac{1}{8} - \frac{1}{i}$ for $i \ge 2$ is strictly negative
   for $2 \le i \le 7$ (for instance $p_{2,1} = -3/8 < 0$), so no Markov kernel on $\mathbb{N}$
   satisfies it on $2 \le i \le 7$ (`Papers.arxiv_2510_03937.neg_prob_example_vanishingDrift_of_Icc`,
   `Papers.arxiv_2510_03937.not_exists_markovKernel_vanishingDrift_at_two`). Setting
   $p_{i,0} = p_{i,i+1} = 1/2$ on $1 \le i \le 7$ and applying the four-point transition rule
   $p_{i,0} = 1/2$, $p_{i,3i} = 1/4$, $p_{i,i+1} = \frac{1}{8} + \frac{1}{i}$,
   $p_{i,i-1} = \frac{1}{8} - \frac{1}{i}$ for $i \ge 8$ yields a valid irreducible Markov kernel
   (`Papers.arxiv_2510_03937.vanishingDriftErgodicChain`) satisfying $\inf_{i \ge 1} p_{i,0} = 1/2 > 0$
   (hence positive recurrent, `Papers.arxiv_2510_03937.isPositiveRecurrent_vanishingDriftErgodicChain`)
   and $\gamma_i = 2/i \to 0$ (`Papers.arxiv_2510_03937.meanDrift_vanishingDriftErgodicChain`,
   `Papers.arxiv_2510_03937.tendsto_meanDrift_vanishingDriftErgodicChain`).

---

## Section-to-Module Mapping

| Paper Section | Contents | Lean Module |
| :--- | :--- | :--- |
| Section 1 (`lines 69–74`) & Section 3–4 Definitions | Irreducible recurrence/transience solidarity on `ℕ` (`trichotomy_all_of_isIrreducible`), extended (`EReal`) and real mean drifts $\gamma_i$ (`extMeanDrift`, `meanDrift`), downward and two-sided uniform jump bounds (`IsDownwardUniformlyBounded*`, `IsUniformlyBounded*`), second-moment drift $\sigma_i$ (`secondMomentDrift`), and local oscillation moduli (`driftSqOscillation`, `localMaxAbs`) | [`Papers/arxiv_2510_03937/Defs.lean`](Papers/arxiv_2510_03937/Defs.lean) |
| Section 2 (`lines 75–134`) | Foster's positive recurrence criterion (`Theorem 2.1`, `isPositiveRecurrent_of_foster_nat` + $+\varepsilon$ counterexample), uniformly positive transition-to-target corollary (`Corollary 2.2`, `isPositiveRecurrent_of_iInf_pos`), Fayolle–Malyshev–Menshikov transience criterion (`Theorem 2.3`, `isTransient_of_fayolle_nat` + boundary-dominance counterexample), Mertens–Samuel-Cahn–Zamir bounded transience (`Theorem 2.5`, `isTransient_of_mertens_nat`) and coercive recurrence (`Theorem 2.6`, `isRecurrent_of_mertens_nat`) criteria | [`Papers/arxiv_2510_03937/FosterLyapunov.lean`](Papers/arxiv_2510_03937/FosterLyapunov.lean) |
| Section 3 (`lines 180–206`) | Kaplan's generating-function ratio $K_i(z)$ (`kaplanFun`), uniform lower-boundedness (`IsKaplanBoundedBelow`), downward-boundedness lower bound $-k(k+1)/2$ (`Lemma 3.8`, `IsDownwardUniformlyBounded.isKaplanBoundedBelow`), and Kaplan's non-ergodicity criterion (`Theorem 3.6`, `not_isPositiveRecurrent_of_kaplan`, `not_exists_invariant_probabilityMeasure_of_kaplan`) | [`Papers/arxiv_2510_03937/Kaplan.lean`](Papers/arxiv_2510_03937/Kaplan.lean) |
| Section 3 (`lines 135–179`, `208–217`, `290–303`) | Pakes' lemma (`Lemma 3.2`, `isPositiveRecurrent_of_pakes`), eventually nonpositive drift recurrence (`isRecurrent_of_eventually_extMeanDrift_nonpos`), Sennott's positive-recurrent chain with $\gamma_i = i/2 \to \infty$ (`Example 3.4`, `sennottChain`), eventually-zero drift null recurrence (`Lemma 3.9`, `isNullRecurrent_of_eventually_meanDrift_zero`), and positive-liminf transience (`Lemma 3.13`, `isTransient_of_isUniformlyBounded_liminf_meanDrift_pos`) | [`Papers/arxiv_2510_03937/MeanDrifts.lean`](Papers/arxiv_2510_03937/MeanDrifts.lean) |
| Section 3 (`lines 218–288`) | Stay-still random walk (`Example 3.10`, `stayStillWalk`, `isNullRecurrent_stayStillWalk`, Figure 1) and lopsided coprime random walk (`Example 3.11`, `lopsidedWalk`, `isNullRecurrent_lopsidedWalk`, Figure 2) | [`Papers/arxiv_2510_03937/NullRecurrenceExamples.lean`](Papers/arxiv_2510_03937/NullRecurrenceExamples.lean) |
| Section 4 (`lines 304–316`) | Vanishing-drift positive-recurrent chain with $\gamma_i = 2/i \to 0$ (`Example 4.1`, `vanishingDriftErgodicChain`, `isPositiveRecurrent_vanishingDriftErgodicChain` + small-state negative-weight counterexamples) | [`Papers/arxiv_2510_03937/VanishingDriftExamples.lean`](Papers/arxiv_2510_03937/VanishingDriftExamples.lean) |
| Section 4 (`lines 317–335`) | General discrete birth–death chains (`natBirthDeathChain`), Karlin–McGregor product ratio (`birthDeathRho`) and recurrence/transience classification (`isRecurrent_natBirthDeathChain_of_not_summable`, `isTransient_natBirthDeathChain_of_summable`), and contrasting $1/(i+1)$ vs. $1/(2(i+1))$ drift examples (`Example 4.2`, `fastDecayBirthDeathChain`, `slowDecayBirthDeathChain`) | [`Papers/arxiv_2510_03937/BirthDeathExamples.lean`](Papers/arxiv_2510_03937/BirthDeathExamples.lean) |
| Section 4 (`lines 336–490`) | Main transience criterion for locally regular monotone drifts (`Theorem 4.3`, `isTransient_of_locallyRegular_monotone_drift`), power-law drift family $\gamma_i = C i^{-\alpha}(1+\varepsilon_i)$ for $\alpha \in (1/2, 1)$ (`Corollary 4.4`, `isTransient_of_asymptotic_rpow_drift`), and concrete transient chain with $\gamma_i = \frac{1}{36} i^{-\alpha}$ and vanishing second-moment drift $\sigma_i = \frac{43}{36} i^{-\alpha} \to 0$ (`Example 4.5`, `tudorExampleChain`) | [`Papers/arxiv_2510_03937/AsymptoticZeroDrift.lean`](Papers/arxiv_2510_03937/AsymptoticZeroDrift.lean) |
| Umbrella | Public re-export of all eight submodules | [`Papers/arxiv_2510_03937.lean`](Papers/arxiv_2510_03937/) |
