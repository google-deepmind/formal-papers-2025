# Maximal Operators of $T$ Means with Respect to the Vilenkin System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giorgi Tutberidze,
*Maximal operators of $T$ means with respect to the Vilenkin system* (`arXiv:2509.19321v1`).

## Source & Attribution

- **Title**: *Maximal operators of $T$ means with respect to the Vilenkin system*
- **Author(s)**: G. Tutberidze
- **Copyright**: Copyright © 2025 G. Tutberidze (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.19321 (`arXiv:2509.19321v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled theorems, propositions, corollaries, and supporting constructions in
`G.Tuttberidze.tex` (`arXiv:2509.19321v1`) are formalized and proved
solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms. Four minor local discrepancies in the compiled preprint are
resolved via verified counterexamples and sharp repairs documented under
[Formalization Notes](#formalization-notes) below, together with proofs of all downstream results.

## Formalization Notes

1. **Proposition 2 (`G.Tuttberidze.tex:259-269`, `arXiv:2509.19321v1`) — Missing $(L_\infty, L_\infty)$ boundedness hypothesis**
   - *Compiled statement*: Suppose that $T$ is $\sigma$-linear and for some $0 < p < 1$,
     $\|Tf\|_{\mathrm{weak}\text{-}L_p} \le c_p \|f\|_{H_p}$; then $T$ is of weak type $(1, 1)$,
     i.e. $\|Tf\|_{\mathrm{weak}\text{-}L_1} \le c \|f\|_1$.
   - *Counterexample*: Without the $(L_\infty, L_\infty)$ boundedness hypothesis from Weisz's
     Marcinkiewicz interpolation theorem, the implication fails on every Vilenkin group $G_m$ and
     for every $0 < p < 1$. `Papers.arxiv_2509_19321.proposition2_unlocalized_counterexample`
     (`Interpolation.lean`) constructs the $\mathbb{C}$-linear, $\sigma$-linear rank-one operator
     $Tf(x) := f^{(0)}(0)\, g(x)$, where $g(0) = 0$ and
     $g(x) = M_{\min\{j : x_j \ne 0\}}^{1/p}$ for $x \ne 0$. It satisfies
     $\|Tf\|_{\mathrm{weak}\text{-}L_p} \le \|f\|_{H_p}$ for all $f \in H_p(G_m)$, while
     $f \equiv 1 \in L^1(G_m)$ has $\|f\|_1 = 1$ and
     $\|T(S_{M_\bullet} f)\|_{\mathrm{weak}\text{-}L_1} = \infty$.
   - *Sharp repair*: `Papers.arxiv_2509_19321.proposition2_weisz` (`Interpolation.lean`) proves
     the weak-type $(1, 1)$ bound under the additional $(L_\infty, L_\infty)$ hypothesis (which
     holds for every maximal $T$-mean operator dominated by a constant multiple of $\sigma^*$ via
     Pál–Simon's uniform $L^1$ bound on the Vilenkin Fejér kernels).

2. **Abel summation identity Eq. (4) (`G.Tuttberidze.tex:298`, `arXiv:2509.19321v1`) — Off-by-one weight factor**
   - *Compiled statement*: $Q_n := \sum_{j=0}^{n-1} q_j = \sum_{j=0}^{n-2} (q_j - q_{j+1}) j + q_{n-1}(n-1)$.
   - *Counterexample*: Because the $j = 0$ summand carries factor $0$, the right-hand side equals
     $Q_n - q_0$ rather than $Q_n$ whenever $q_0 \ne 0$.
     `Papers.arxiv_2509_19321.eq_2b_literal_counterexample` (`MonotoneBounds.lean`) verifies that
     for $q_k \equiv 1$ and $n = 2$, the right-hand side is $1$ whereas $Q_2 = 2$.
   - *Sharp repair*: `Papers.arxiv_2509_19321.sumWeight_sub_zero_abel` proves the literal
     right-hand side equals $Q_n - q_0$, and `Papers.arxiv_2509_19321.sumWeight_abel` proves the
     exact identity $Q_n = \sum_{j=0}^{n-2} (q_j - q_{j+1})(j + 1) + q_{n-1} n$ for all $n \ge 1$
     (together with `tKernel_abel`, `martingaleTMean_abel`, and `tMean_abel`).

3. **Theorem 1 b), Eq. (7) (`G.Tuttberidze.tex:395-399`, `arXiv:2509.19321v1`) — Vacuous constant constraint $c \ge 1$**
   - *Compiled statement*: Let $0 < p < 1/2$ and $\{q_k : k \ge 0\}$ be a non-increasing sequence
     satisfying $q_{n+1} / Q_{n+2} \ge c / n$ with $c \ge 1$.
   - *Vacuity proof*: For any non-increasing non-negative sequence $\{q_k\}$ with $q_0 > 0$ and
     any $n \ge 1$, monotonicity gives $Q_{n+2} \ge (n + 2) q_{n+1}$, hence
     $q_{n+1} / Q_{n+2} \le 1 / (n + 2) < c / n$ for every $c \ge 1$.
     `Papers.arxiv_2509_19321.theorem1b_cond1_vacuous_of_one_le` (`Divergence.lean`) proves this
     strict inequality.
   - *Sharp repair*: `Papers.arxiv_2509_19321.theorem1_part_b` (`Divergence.lean`) proves the
     divergence conclusion for any $c > 0$ (covering $U_n^\alpha$ with $c = \alpha / 3$ and
     $V_n^\alpha$ with $c = \alpha / 8$), and
     `Papers.arxiv_2509_19321.divergence_of_radix_ratio_lower` covers the radix-scale
     $c / ((N + 1) M_N)$ bound used for Riesz logarithmic means $R_n$ in Corollary 1.

4. **Corollary 2 (`G.Tuttberidze.tex:414-417`, `arXiv:2509.19321v1`) — Omitted regularity hypothesis $\lim_{n \to \infty} Q_n = \infty$**
   - *Compiled statement*: Let $f \in L_1$ and $T_n$ be the $T$ means with non-increasing sequence
     $\{q_k : k \ge 0\}$. Then $T_n f \to f$ a.e. as $n \to \infty$.
   - *Counterexample*: Without the regularity condition $\lim_{n \to \infty} Q_n = \infty$
     recalled in Section 2 (`G.Tuttberidze.tex:294`), $T_n f$ need not converge to $f$.
     `Papers.arxiv_2509_19321.corollary2_counterexample_summable` (`MonotoneBounds.lean`) shows
     that for $q_k = (1 / 2)^k$ (positive, non-increasing, with $Q_n \to 2$) and
     $f = \psi_1 \in L^1(G_m)$, one has $T_n f(x) \to \frac{1}{4} f(x) \ne f(x)$ for every
     $x \in G_m$.
   - *Sharp repair*: `Papers.arxiv_2509_19321.corollary2` (`MonotoneBounds.lean`) proves
     $T_n f \to f$ a.e. for all $f \in L^1(G_m)$ under the regularity hypothesis
     $\lim_{n \to \infty} Q_n = \infty$, from which Corollary 3 (`corollary1`) follows for $R_n$,
     $U_n^\alpha$, and $V_n^\alpha$.

### Modeling Notes

- **Canonical Vilenkin carriers**: All statements are formulated on the shared Vilenkin group
  `Vilenkin.Group m` with normalized Haar measure `Vilenkin.haarMeasure m hm`, Vilenkin characters
  `Vilenkin.vilenkinFun`, Dirichlet and Fejér kernels/means (`Vilenkin.dirichletKernel`,
  `Vilenkin.fejerKernel`, `Vilenkin.fejerMean`, `Vilenkin.fejerMaximal`), extended weak-$L_p$
  quasinorms (`Vilenkin.eWeakLpNorm`), and martingale Hardy spaces (`Vilenkin.MemMartingaleHardy`,
  `Vilenkin.eMartingaleHardyNorm`, `Vilenkin.IsPAtom`).
- **Weisz's Fejér maximal theorem (`Theorem W1`)**: Proved directly under standard Lean axioms in
  `PaperLib.Analysis.Vilenkin.MartingaleHardy.FejerMaximal` (`Vilenkin.fejerMaximal_weakLp_half_le`),
  built on off-origin shell estimates (`FejerShells`) and a dyadic stopping-time decomposition
  (`StoppingMartingale`).
- **Uniform Proposition 1**: `proposition1_weisz` and `proposition1_weisz_real` (`HardyAtomic.lean`)
  establish Weisz's atomic characterization with a uniform norm-equivalence constant $C < \infty$
  independent of $f$, via completeness and Baire Category / open-mapping iteration on zero-initial
  $H_p(G_m)$.
- **Asymptotic Big-O hypothesis**: `theorem2_part_a`, `theorem2`, and `corollary5` use
  `Asymptotics.IsBigO atTop (fun n ↦ q (n - 1) / sumWeight q n) (fun n ↦ (1 : ℝ) / n)` directly,
  matching Eq. (8) (`G.Tuttberidze.tex:436`).
- **Concrete $T$-mean families**:
  - `invCesaroMean` ($U_n^\alpha$, $T$-mean normalization $Q_n = A_{n-1}^\alpha$) and
    `invCesaroMeanPaper` (literal $1 / A_n^\alpha$ normalization of line 318) are both covered in
    Corollaries 1 and 3.
  - `powerTMean` ($V_n^\alpha$) uses $\{q_0 = 1, q_k = k^{\alpha - 1} : k \ge 1\}$.
  - `rieszLogMean` ($R_n$) uses $\{q_0 = 0, q_k = 1 / k : k \ge 1\}$ so
    $Q_n = l_n = \sum_{k=1}^{n-1} 1 / k$ matches the paper's formula verbatim.
  - `clampedIterLogTMean` (clamped natural logarithm $\log^+ x = \log(\max(1, x))$, proved in
    `eventually_clampedIterLogTWeight_eq_iter_log` to agree literally with
    $(\log)^{[\beta]}(k^\alpha)$ for all sufficiently large $k$) and `iterLogTMean` (shifted
    positive logarithm $\log(1 + \max(0, x))$) are both covered in Corollaries 4 and 6.

## Module Map

- `PaperLib/Analysis/Vilenkin/MartingaleHardy/FejerShells.lean`: Off-origin Dirichlet/Fejér
  kernel bounds, coordinate shells `Vilenkin.fejerShell`, extended weak-$L_p$ quasinorm
  `Vilenkin.eWeakLpNorm`, and $L_{3/4}$ off-cylinder tail estimates.
- `PaperLib/Analysis/Vilenkin/MartingaleHardy/StoppingMartingale.lean`: Dyadic stopping-time
  martingale decomposition for zero-initial martingales (`Vilenkin.fejerMaximal_weakLp_half_of_zero`).
- `PaperLib/Analysis/Vilenkin/MartingaleHardy/FejerMaximal.lean`: Weisz's
  $(H_{1/2}, \mathrm{weak}\text{-}L_{1/2})$ theorem (`Vilenkin.fejerMaximal_weakLp_half_le`).
- `Papers/arxiv_2509_19321/Defs.lean`: Extended $\mathrm{weak}\text{-}L_p$ quasinorms for
  complex-valued functions, general $T$ means, kernels, and maximal operators, and the four
  concrete families $U_n^\alpha$, $V_n^\alpha$, $R_n$, and $B_n^{\alpha, \beta}$.
- `Papers/arxiv_2509_19321/Prelims.lean`: Abel summation identities, Big-O equivalence for
  Eq. (8), and monotonicity and growth rate estimates (Eq. (6)) for concrete weight sequences.
- `Papers/arxiv_2509_19321/HardyAtomic.lean`: Weisz's atomic characterization of $H_p(G_m)$
  with uniform norm-equivalence constant (`proposition1_weisz`, `proposition1_weisz_real`).
- `Papers/arxiv_2509_19321/Interpolation.lean`: Theorem W1 (`theoremW1_weisz`), counterexample to
  literal Proposition 2 (`proposition2_unlocalized_counterexample`), repaired Marcinkiewicz
  interpolation (`proposition2_weisz`), and the Marcinkiewicz–Zygmund density argument for
  almost-everywhere convergence (`ae_tendsto_of_weakTypeOneOne`).
- `Papers/arxiv_2509_19321/Divergence.lean`: Vacuity proof for literal Eq. (7) with
  $c \ge 1$ (`theorem1b_cond1_vacuous_of_one_le`), lacunary atomic martingale construction,
  Theorem 1 b) (`theorem1_part_b`), Theorem 2 b) (`theorem2_part_b`), and the unboundedness halves
  of Corollaries 1 and 4.
- `Papers/arxiv_2509_19321/MonotoneBounds.lean`: Counterexample to literal Eq. (4)
  (`eq_2b_literal_counterexample`), pointwise Fejér majorizations $T^* f \le \sigma^* f$ (Eq. (9))
  and $T^* f \le c \sigma^* f$ (Eq. (22)), Theorems 1 and 2 (`theorem1`, `theorem2`),
  Corollaries 1 and 4 (`corollary0`, `corollary0_invCesaroPaper`, `corollary4`,
  `corollary4_clamped`), counterexample to literal Corollary 2
  (`corollary2_counterexample_summable`), repaired Corollary 2 (`corollary2`), Corollaries 3, 5,
  and 6 (`corollary1`, `corollary1_invCesaroPaper`, `corollary5`, `corollary6`,
  `corollary6_clamped`), and non-vacuity witness (`standing_hypotheses_nonvacuous`).
- `Papers/arxiv_2509_19321.lean`: Umbrella entry point re-exporting all paper modules.

## Formalized Results

| Paper item (`G.Tuttberidze.tex`) | Lean declaration (`Papers.arxiv_2509_19321.*`) |
| --- | --- |
| Theorem W1 (L64–65) | `theoremW1_weisz` |
| Proposition 1 (L246–257) | `proposition1_weisz`, `proposition1_weisz_real` |
| Proposition 2 (L259–269) | `proposition2_unlocalized_counterexample` (disproof), `proposition2_weisz` (repair) |
| Abel identities, Eqs. (4)–(5) (L298–303) | `eq_2b_literal_counterexample` (disproof), `sumWeight_sub_zero_abel`, `sumWeight_abel`, `tKernel_abel`, `tKernel_sub_zero_abel`, `martingaleTMean_abel`, `tMean_abel` |
| Rate estimate, Eq. (6) (L360–363) | `sumWeight_iterLogTWeight_bounds`, `iterLogTWeight_div_sumWeight_le`, `isBigO_iterLogTWeight_div_sumWeight`, `tendsto_iterLogTWeight_div_sumWeight`, `eventually_clampedIterLogTWeight_eq_iter_log`, `clampedIterLogTWeight_growth` |
| Theorem 1 a) (L388–391) | `tMaximal_le_fejerMaximal`, `theorem1_part_a`, `theorem1` |
| Theorem 1 b), Eq. (7) (L395–403) | `theorem1b_cond1_vacuous_of_one_le` (vacuity), `theorem1_part_b` (repair), `theorem1` |
| Corollary 1 (L408–412) | `corollary0_bounded`, `corollary0_unbounded`, `corollary0`, `corollary0_invCesaroPaper` |
| Corollary 2 (L414–417) | `corollary2_counterexample_summable` (disproof), `corollary2` (repair) |
| Corollary 3 (L419–428) | `corollary1`, `corollary1_invCesaroPaper` |
| Theorem 2 a), Eq. (8) (L432–439) | `tMaximal_le_const_mul_fejerMaximal`, `theorem2_part_a`, `theorem2` |
| Theorem 2 b) (L440–445) | `theorem2_part_b`, `theorem2` |
| Corollary 4 (L455–459) | `corollary4_bounded`, `corollary4_unbounded`, `corollary4`, `corollary4_clamped` |
| Corollary 5 (L463–468) | `corollary5` |
| Corollary 6 (L472–474) | `corollary6`, `corollary6_clamped` |
| Standing-hypotheses non-vacuity | `standing_hypotheses_nonvacuous` |
