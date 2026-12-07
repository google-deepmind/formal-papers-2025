# Formalization of *On raw moments of the binomial distribution*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of:

- **Paper**: Kalle Leppälä, *On raw moments of the binomial distribution* (`arXiv:2504.05766`)
- **Umbrella module**: `Papers.arxiv_2504_05766` (`Papers/arxiv_2504_05766.lean`)
- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Context

This formalization covers all compiled definitions, identities, lemmas, and theorems of
`moments.tex` (including the geometric ziggurat argument of
Figure 1, `ziggurat.pdf`):

- **Section 1 identities and elementary bounds**: the binomial sum representation `(LHS)`,
  Knoblauch's Stirling-number formula `(RHS)`, the trivial bounds $(np)^k \le \mathbb{E}(R^k) \le n^k$,
  the improved upper bound $\mathbb{E}(R^k) \le n^k p$, the expected sample size
  $\mathbb{E}(S) = n(1 - (1 - 1/n)^k)$, the sample-size Jensen lower bound and its comparison with
  $(np)^k$, and the asymptotic lower bound with $(e + \varepsilon)^{-k/n}$.
- **Lemma 2 (Klaner's inequality)**: induction proof of
  $(j+1) S(k, j+1) / S(k, j) \le j S(k, j) / S(k, j-1)$ and
  deduced log-concavity and unimodality of $S(k, j)$, $S(k, j)(n)_j$, and
  $S(k, j)(n)_j p^j$ on $1 \le j \le \min\{k, n\}$.
- **Uniform log-asymptotics**: Knuth's effective Stirling bounds, analytic properties of the
  saddle point $\chi(\tau) = W_0(-e^{-1/\tau}/\tau) + 1/\tau$ and Temme's square-root factor, and
  uniform log-asymptotics for $S(k, j)$ (proved directly via the exponential generating
  series and zero-truncated Poisson log-concavity and fourth-moment anticoncentration), falling
  factorials $(n)_j$, and Stirling weights $S(k, j)(n)_j p^j$.
- **Optimization and Theorem 1 (repaired)**: strict concavity and unique global maximization of
  $\psi(\tau)$ at $(\chi_0, \tau_0)$, the unimodality upper bound, the Figure 1 ziggurat lower
  bound, and the amended Theorem 1 in sandwich (`main_asymptote`), $k$-th root
  (`main_asymptote_tendsto`), and logarithmic (`main_asymptote_log`) forms.
- **Repaired discrepancy in Eq. `(asymptote)` (`moments.tex:93`)**: when exponentiating
  $\psi(\tau_0)$ from `moments.tex:203-205` to state Eq. `(asymptote)`, the factor $p^{\tau}/e$ was
  omitted. We prove both a formal disproof of the literal printed formula
  (`literal_asymptote_disproof`, `literal_asymptote_disproof_sandwich`,
  `literalPsi_gt_one_at_one_half`, together with `standing_hypotheses_nonvacuous`) and the full
  amended Theorem 1 with $\Psi = \exp(\psi(\tau_0))$. See `## Formalization Notes` for details.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2504_05766/Defs.lean` | Core definitions on `ProbabilityTheory.binomial`, `Nat.stirlingSecond`, `Nat.descFactorial`, and `Real.lambertW` (`binomialRawMoment`, `stirlingWeight`, `saddleChi`, `psiLog`, `psiExp`, `optChi`, `optTau`, `optPsi`, `literalPsi`). |
| `Papers/arxiv_2504_05766/IntroIdentities.lean` | Section 1 identities `(LHS)` and `(RHS)`, Knoblauch's expansion, expected sample size, and elementary/Jensen bounds (`moments.tex:50-73`). |
| `Papers/arxiv_2504_05766/Klaner.lean` | Lemma 2: Klaner's ratio inequality, log-concavity (`IsLogConcaveFin`), unimodality (`IsUnimodalFin`), and interior-peak localization (`moments.tex:106-153`). |
| `Papers/arxiv_2504_05766/SaddleChi.lean` | Analytic properties, monotonicity, differentiability, and uniqueness of `saddleChi`, plus Temme's square-root factor bound (`moments.tex:162-184`). |
| `Papers/arxiv_2504_05766/StirlingAsymptotics.lean` | Knuth's factorial bounds and uniform log-asymptotics for `S(k, j)`, `(n)_j`, and `stirlingWeight` (`moments.tex:186-206`). |
| `Papers/arxiv_2504_05766/PsiOptimization.lean` | Derivatives, strict concavity, unique maximizer `(optChi, optTau)`, evaluation `exp(psiLog(optTau)) = optPsi`, comparison `optPsi < literalPsi`, and compact-interval derivative bounds (`moments.tex:93-99`, `207-226`, `243-254`). |
| `Papers/arxiv_2504_05766/MainTheorem.lean` | Geometric ziggurat lower bound (Figure 1, `ziggurat.pdf`), upper and lower asymptotic bounds, amended Theorem 1 (`main_asymptote`, `main_asymptote_tendsto`, `main_asymptote_log`), disproof of the literal printed constant (`literal_asymptote_disproof`, `literal_asymptote_disproof_sandwich`, `literalPsi_gt_one_at_one_half`), and non-vacuity witness (`standing_hypotheses_nonvacuous`). |
| `Papers/arxiv_2504_05766.lean` | Public umbrella exporting all modules of the formalization. |

## Formalization Notes

Source: Kalle Leppälä, *On raw moments of the binomial distribution* (`arXiv:2504.05766`,
`moments.tex`).

### 1. Missing factor $p^{\tau} / e$ in Equation `(asymptote)` of Theorem 1 (`moments.tex:93`)

### Note

In Section 2 (`moments.tex:203-205`), the proof correctly derives the logarithmic exponent function
$$
  \psi(\tau)
  = \tau \log(e^{\chi} - 1) - \log \chi
    + \tau \log\!\left(\frac{\beta}{\tau} - 1\right)
    - \beta \log\!\left(1 - \frac{\tau}{\beta}\right)
    + \tau \log p - 1,
$$
and correctly determines its unique maximizer $(\chi_0, \tau_0)$ in `moments.tex:96-97` and
`moments.tex:223-224`.

However, when exponentiating $\psi(\tau_0)$ to state the closed form for $\Psi$ in equation
`(asymptote)` (`moments.tex:93`), the final two terms $\tau \log p - 1$ were omitted, yielding
the printed expression
$$
  \Psi_{\mathrm{lit}}
  = \frac{\beta^{\beta} (e^{\chi} - 1)^{\tau}}{\tau^{\tau} (\beta - \tau)^{\beta - \tau} \chi}
$$
(`Papers.arxiv_2504_05766.literalPsi`) in place of the true exponential
$$
  \Psi = e^{\psi(\tau_0)}
  = \frac{\beta^{\beta} (e^{\chi} - 1)^{\tau} p^{\tau}}{e \cdot \tau^{\tau} (\beta - \tau)^{\beta - \tau} \chi}
$$
(`Papers.arxiv_2504_05766.optPsi`).

In addition, in `moments.tex:221`, `240`, `243`, and `253`, the exposition writes $\psi(\tau_0)$
and $\psi(\tau)^k$ where the exponentiated profile $\exp(\psi(\tau))$ is intended.

Because $\Psi_{\mathrm{lit}} = (e / p^{\tau_0}) \Psi$ with $0 < p < 1$ and $\tau_0 > 0$, we have
$e / p^{\tau_0} > e > 1$ and hence $\Psi_{\mathrm{lit}} > \Psi$ for every valid choice of
$\beta > 0$ and $p \in (0, 1)$. In particular, at $\beta = 1$ and $p = 1/2$ with $n_k = k$, we
have $\Psi_{\mathrm{lit}} > 1$, contradicting the elementary bound $\mathbb{E}(R^k) \le n^k = k^k$.

### Formal Disproof and Adjusted formulation

All declarations below are proved under standard Lean axioms in
`Papers.arxiv_2504_05766.PsiOptimization` and `Papers.arxiv_2504_05766.MainTheorem`:

- **Ratio and strict inequality**:
  `Papers.arxiv_2504_05766.literalPsi_eq_mul_optPsi` and
  `Papers.arxiv_2504_05766.optPsi_lt_literalPsi` establish
  $\Psi_{\mathrm{lit}} = (e / p^{\tau_0}) \Psi > \Psi$ for all $\beta > 0$ and $0 < p < 1$.
- **Standing-hypothesis non-vacuity**:
  `Papers.arxiv_2504_05766.standing_hypotheses_nonvacuous` exhibits $(\beta, p, n) = (1, 1/2, \mathrm{id})$
  satisfying all standing hypotheses $\beta > 0$, $0 < p < 1$, and $n_k / k \to \beta$.
- **Concrete sanity check**:
  `Papers.arxiv_2504_05766.literalPsi_gt_one_at_one_half` proves $1 < \Psi_{\mathrm{lit}}(1, 1/2)$.
- **Formal disproof of literal Eq. `(asymptote)`**:
  `Papers.arxiv_2504_05766.literal_asymptote_disproof` and
  `Papers.arxiv_2504_05766.literal_asymptote_disproof_sandwich` prove that for every $\beta > 0$,
  $0 < p < 1$, and $n_k / k \to \beta$, $(\mathbb{E}(R^k))^{1/k} / k$ does not converge to
  $\Psi_{\mathrm{lit}}$, and in fact eventually lies strictly below
  $k^k (\Psi_{\mathrm{lit}} - \varepsilon)^k$ for an explicit $\varepsilon > 0$.
- **Adjusted formulation (Theorem 1)**:
  `Papers.arxiv_2504_05766.exp_psiLog_optTau_eq_optPsi` evaluates $\exp(\psi(\tau_0)) = \Psi$,
  and `Papers.arxiv_2504_05766.main_asymptote`,
  `Papers.arxiv_2504_05766.main_asymptote_tendsto`, and
  `Papers.arxiv_2504_05766.main_asymptote_log` prove Theorem 1 with the repaired asymptotic base
  $\Psi = \mathrm{optPsi}\,\beta\,p$.

## Source & Attribution

- **Title**: *On raw moments of the binomial distribution*
- **Author(s)**: Kalle Leppälä
- **Copyright**: Copyright © 2025 Kalle Leppälä (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.05766 (`arXiv:2504.05766v1`); arXiv math.PR
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
