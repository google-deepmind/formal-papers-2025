# Pre-Schwarzian and Schwarzian Norm Estimates for Robertson Class (`arXiv:2511.16702`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Molla Basir Ahamed, Rajesh Hossain, and Xiaoyuan Wang,
*Pre-Schwarzian and Schwarzian norm Estimates for Robertson class* (`arXiv:2511.16702`,
math.CV, 2025). Several key bounds claimed for $\alpha \neq 0$ (notably Theorems 2.4 and 2.5 and
the lower distortion bound of Theorem 2.2) do not hold as stated even under $f''(0) = 0$ and
are formally disproved under standard Lean axioms alongside all sound results and valid repairs
(see `## Formalization Notes`).

## Scope and Verification Summary

- **Axioms**: Every declaration in `Papers/arxiv_2511_16702/` is proved with zero `sorry`s
  solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
  external megatheorems or conjecture axioms.
- **Canonical carriers**: Built directly on `Metric.ball (0 : ℂ) 1` and canonical `PaperLib`
  and `TauCeti` definitions (`Complex.IsNormalizedAnalytic`, `Complex.IsLocallyUnivalent`,
  `Complex.IsConvexAnalytic`, `Complex.IsSchwarzMap`, `Complex.IsSubordinate`,
  `Complex.preSchwarzian`, `Complex.preSchwarzianNorm`, `TauCeti.schwarzian`, and the
  Schwarz–Pick inequalities in `TauCeti.Analysis.Complex.Conformal.SchwarzPick`).
- **Discrepancies and refuted claims**: Formal verification uncovered several mathematical
  discrepancies in the compiled preprint (`Aha-Raj-Wang-P1-19-11-2025.tex`), including an
  not valid as stated sharp Schwarzian norm bound in Theorem 2.4 (`Th-4.4`) and its $\gamma$-dependent
  generalization in Theorem 2.5 (`Th-4.5`) for $\alpha \neq 0$, a false lower distortion bound in
  Theorem 2.2 (`Th-4.2`) even under $f''(0) = 0$, a missing $e^{-i\alpha}$ rotation factor in
  Theorem 2.1(iii), an ill-typed/false real inequality in Corollary 2.1 for $\alpha \in (-\pi/2, 0)$,
  omitted $f''(0) = 0$ hypotheses in Theorems 2.2 and 2.3, and non-membership of the proposed
  extremal $f_\alpha$ in $\mathcal{S}_\alpha$ for $\alpha \neq 0$. All sound results are proved
  faithfully, every false literal claim is formally disproved under all standing hypotheses (with
  intended-domain non-vacuity verified by `Papers.arxiv_2511_16702.exists_isRobertson_nonlinear`),
  and every repairable result is paired with a valid amended theorem (sharp where equality is
  attained). See `## Formalization Notes` for full details.

## Module Structure

All declarations live in `namespace Papers.arxiv_2511_16702` and are exported by
`Papers/arxiv_2511_16702.lean`:

- `Papers/arxiv_2511_16702/Defs.lean`: `IsSpirallike`, `IsRobertson`,
  `isRobertson_zero_iff_isConvexAnalytic`, `isRobertson_iff_isSpirallike_mul_deriv`,
  `IsSchurClass`, `IsSchurZero`, `schwarzianNorm`, `HasFiniteSchwarzianNorm`,
  `IsSchwarzianBoundedBy`, and the associated Schur map `robertsonSchurMap`.
- `Papers/arxiv_2511_16702/Extremals.lean`: closed-form extremal `robertsonExtremal`, odd
  extremal `robertsonOddExtremal`, candidate family `paperCandidateExtremal`, and
  intended-domain non-vacuity `exists_isRobertson_nonlinear`.
- `Papers/arxiv_2511_16702/Characterization.lean`: Lemma A (`schwarz_lemma`), Equation (2.1)
  (`isRobertson_iff_isSubordinate`), Theorem 2.1 (`theorem_2_1_i_iff_ii`,
  `theorem_2_1_ii_strict_unless`, `theorem_2_1_i_iff_iii_repaired`,
  `theorem_2_1_iii_literal_false`), Corollary 2.1 & Equation (2.3)
  (`corollary_2_1_literal_rhs_nonreal`, `corollary_2_1_unrotated_re_false`, `eq_2_3_iff`,
  `corollary_2_1_at_zero`, `corollary_2_1_rotated`), and Corollary 2.2 & Equation (2.4)
  (`eq_2_4_iff`, `corollary_2_2`).
- `Papers/arxiv_2511_16702/DistortionGrowth.lean`: Theorem 2.2 literal and $f''(0) = 0$
  disproofs (`theorem_2_2_literal_false`, `not_theorem_2_2_literal`,
  `theorem_2_2_lower_distortion_false_with_deriv2_zero`,
  `not_theorem_2_2_lower_distortion_with_deriv2_zero`), pointwise sharp radial bounds and valid
  repaired distortion and upper growth bounds (`theorem_2_2_radial_re_bounds`,
  `theorem_2_2_repaired_distortion_with_deriv2_zero`, `theorem_2_2_upper_growth_with_deriv2_zero`),
  and the complete sharp $\alpha = 0$ theorem (`theorem_2_2_at_zero_distortion`,
  `theorem_2_2_at_zero_growth`, `theorem_2_2_at_zero_sharp`).
- `Papers/arxiv_2511_16702/PreSchwarzianNorm.lean`: Carrasco–Hernández Lemma A
  (`lemma_A_carrasco_hernandez`, `lemma_A_weaker_denom`), Theorem 2.3 (`theorem_2_3_literal_false`,
  `theorem_2_3_repaired_bound`, `theorem_2_3_repaired_sharp`, `theorem_2_3_general_bound`,
  `theorem_2_3_general_sharp`), Corollary 2.3 (`corollary_2_3_repaired`,
  `corollary_2_3_repaired_sharp`), and `paperCandidateExtremal_not_isRobertson`.
- `Papers/arxiv_2511_16702/SchwarzianNorm.lean`: exact Schwarzian representation
  (`schwarzian_eq_robertsonSchurMap`, `norm_one_sub_exp_neg_I_mul_cos`, `one_sub_norm_sq_psi_eq`),
  Theorem 2.4 (`theorem_2_4_refuted`, `theorem_2_4_norm_refuted`,
  `theorem_2_4_repaired_upper_bound`), Corollary 2.4 (`corollary_2_4`, `corollary_2_4_sharp`),
  Example 2.1 (`example_2_1_schwarzianNorm`), Theorem 2.5 (`theorem_2_5_refuted`,
  `theorem_2_5_repaired`), and Corollary 2.5 (`corollary_2_5_at_zero`).

## Formalization Notes

This file records verified mathematical discrepancies found during the formalization of
Molla Basir Ahamed, Rajesh Hossain, and Xiaoyuan Wang, *Pre-Schwarzian and Schwarzian norm
Estimates for Robertson class* (`arXiv:2511.16702`, compiled source
`Aha-Raj-Wang-P1-19-11-2025.tex`). Every counterexample and
refutation below is formally proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on genuine holomorphic functions in `IsRobertson α` (whose intended-domain
non-vacuity on non-linear functions is established by
`Papers.arxiv_2511_16702.exists_isRobertson_nonlinear`). No downstream results were omitted as
dependent on refuted claims: every independent and $\alpha = 0$ corollary is proved
unconditionally, and every repairable theorem is proved in amended form (sharp wherever equality
holds).

### 1. Theorem 2.1(iii) (`Aha-Raj-Wang-P1-19-11-2025.tex:240-241`, `Th-4.1`)

- **Compiled statement**: Item (iii) omits the rotation factor $e^{-i\alpha}$ on the center term,
  stating $\left|(1 - |z|^2)\frac{f''(z)}{f'(z)} - (2\cos\alpha)\bar{z}\right| \le 2\cos\alpha$.
- **Counterexample**: For every $\alpha \in (-\pi/2, \pi/2)$ with $\alpha \neq 0$, the extremal
  function $h_{\alpha,1} \in \mathcal{S}_\alpha$ (`robertsonExtremal α 1`, with
  $h_{\alpha,1}'(z) = (1 - z)^{-2e^{-i\alpha}\cos\alpha}$) violates the literal inequality at
  $z = 1/2$, proved in `Papers.arxiv_2511_16702.theorem_2_1_iii_literal_false`.
- **Formalization**: Restoring the rotation factor $e^{-i\alpha}$ yields
  $\left|(1 - |z|^2)\frac{f''(z)}{f'(z)} - (2 e^{-i\alpha}\cos\alpha)\bar{z}\right| \le
  2\cos\alpha$, which is equivalent to $f \in \mathcal{S}_\alpha$ and to Theorem 2.1(ii)
  (`Papers.arxiv_2511_16702.theorem_2_1_i_iff_iii_repaired`).

### 2. Corollary 2.1 (`Aha-Raj-Wang-P1-19-11-2025.tex:312-317`, `Cor-2.1`) and Remark 2.1 (`L318-324`)

- **Compiled statement**: Corollary 2.1 drops $e^{i\alpha}$ from the left-hand side while placing
  the complex number $2 e^{-i\alpha}\cos\alpha$ in the real right-hand side for
  $\alpha \in (-\pi/2, 0]$.
- **Note**: For every $\alpha \in (-\pi/2, 0)$, the right-hand side at $z = 0$ has nonzero
  imaginary part $\sin\alpha\cos\alpha$ (`Papers.arxiv_2511_16702.corollary_2_1_literal_rhs_nonreal`),
  and moreover $\mathrm{Re}(1 + z f''(z)/f'(z))$ is not even bounded below by $0$ on
  $\mathcal{S}_\alpha$ (`Papers.arxiv_2511_16702.corollary_2_1_unrotated_re_false`, witnessed by
  `robertsonExtremal α 1`). In Remark 2.1 (`L321`), $|f''(z)/f'(z)|$ also omits the exponent $2$
  present in Equation (2.3) (`L201`).
- **Valid specializations**: At $\alpha = 0$, the inequality reduces to Equation (2.3)
  (`Papers.arxiv_2511_16702.eq_2_3_iff`, `corollary_2_1_at_zero`, `corollary_2_1_at_zero_mul`),
  and for all $\alpha \in (-\pi/2, \pi/2)$ the rotated bound from Theorem 2.1(ii) holds with
  $|z f''(z)/f'(z)|^2$ (`Papers.arxiv_2511_16702.corollary_2_1_rotated`).

### 3. Theorem 2.2 (`Aha-Raj-Wang-P1-19-11-2025.tex:345-412`, `Th-4.2`)

- **Compiled statement**: Claims for all $f \in \mathcal{S}_\alpha$ and $-\pi/2 < \alpha < \pi/2$
  that $(1 + |z|^2)^{-\cos\alpha} \le |f'(z)| \le (1 - |z|^2)^{-\cos\alpha}$ and the
  corresponding integrated growth bounds, with all bounds sharp.
- **Discrepancies**:
  1. The proof (`L357`) assumes $\phi(0) = 0$ (equivalently $f''(0) = 0$), which is absent from
     the theorem statement. Without $f''(0) = 0$, the standard convex function
     $f(z) = z/(1-z) \in \mathcal{S}_0$ violates all four literal bounds
     (`Papers.arxiv_2511_16702.theorem_2_2_literal_false`,
     `Papers.arxiv_2511_16702.not_theorem_2_2_literal`).
  2. Even with $f''(0) = 0$, the proof (`L379-383`) omits the rotation factor $e^{i\alpha}$ on
     $z f''(z)/f'(z)$, so the stated lower distortion bound does not hold for $\alpha \neq 0$: at
     $\alpha = \pi/3$, the odd extremal $g_{\pi/3,-i} \in \mathcal{S}_{\pi/3}$
     (`robertsonOddExtremal (π / 3) (-I)`) satisfies $g_{\pi/3,-i}''(0) = 0$ yet
     $|g_{\pi/3,-i}'(19/20)| < (1 + (19/20)^2)^{-\cos(\pi/3)}$
     (`Papers.arxiv_2511_16702.theorem_2_2_lower_distortion_false_with_deriv2_zero`,
     `Papers.arxiv_2511_16702.not_theorem_2_2_lower_distortion_with_deriv2_zero`).
- **Repairs**: Under $f''(0) = 0$, the pointwise sharp radial bounds
  (`theorem_2_2_radial_re_bounds`) integrate to the valid repaired two-sided distortion
  inequalities
  $\left(\frac{(1-|z|^2)^{1-\cos\alpha}}{(1+|z|^2)^{1+\cos\alpha}}\right)^{\cos\alpha/2} \le
  |f'(z)| \le \left(\frac{(1+|z|^2)^{1-\cos\alpha}}{(1-|z|^2)^{1+\cos\alpha}}\right)^{\cos\alpha/2}$,
  which imply the paper's upper distortion and upper growth bounds
  (`theorem_2_2_repaired_distortion_with_deriv2_zero`, `theorem_2_2_upper_growth_with_deriv2_zero`).
  At $\alpha = 0$ with $f''(0) = 0$, all four stated bounds hold and are sharp
  (`theorem_2_2_at_zero_distortion`, `theorem_2_2_at_zero_growth`, `theorem_2_2_at_zero_sharp`)
  in `DistortionGrowth.lean`.

### 4. Lemma A (`Aha-Raj-Wang-P1-19-11-2025.tex:414-420`, `lemA`)

- **Compiled statement**: Equation (2.24) prints $(\phi(0) + |z|)^2$ without the modulus on
  $\phi(0)$ and $(1 - |\phi(0)|)^2$ in the denominator, whereas the proof of Theorem 2.5 (`L573`)
  uses the sharp Carrasco–Hernández form $\frac{(|\phi(0)| + |z|)^2}{(1 - |\phi(0)|^2)(1 - |z|^2)}$.
- **Formalization**: Both the sharp form (`Papers.arxiv_2511_16702.lemma_A_carrasco_hernandez`)
  and the weaker $(1 - |\phi(0)|)^2$-denominator form (`lemma_A_weaker_denom`) are proved from the
  Schwarz–Pick lemma.

### 5. Theorem 2.3 (`Aha-Raj-Wang-P1-19-11-2025.tex:422-441`, `Th-4.3`), Corollary 2.3 (`L443-460`), and Example 2.1 (`L526-547`)

- **Compiled statement**: Theorem 2.3 and Corollary 2.3 omit the condition $f''(0) = 0$ (mentioned
  in prose at `L413`), and the sharpness proofs (`L438`, Example 2.1 `L529`) use
  $f_\alpha(z) = \int_0^z (1 - \xi^2)^{-\cos\alpha}\,d\xi$ as an extremal in $\mathcal{S}_\alpha$.
  Line 454 also prints $P f_0 = 2/(1 - z^2)$ instead of $2z/(1 - z^2)$.
- **Discrepancies**:
  1. Without $f''(0) = 0$, $h_{0,1}(z) = z/(1-z) \in \mathcal{S}_0$ satisfies $\|P h_{0,1}\| = 4 > 2$
     (`Papers.arxiv_2511_16702.theorem_2_3_literal_false`). The sharp unconditional bound on
     $\mathcal{S}_\alpha$ is $\|P f\| \le 4\cos\alpha$ (`theorem_2_3_general_bound`,
     `theorem_2_3_general_sharp`).
  2. For every $\alpha \in (-\pi/2, \pi/2)$ with $\alpha \neq 0$, the candidate function $f_\alpha$
     (`paperCandidateExtremal α`) does not belong to $\mathcal{S}_\alpha$
     (`Papers.arxiv_2511_16702.paperCandidateExtremal_not_isRobertson`).
- **Formalization**: Adding $f''(0) = 0$ makes $\|P f\| \le 2\cos\alpha$ valid and sharp, attained
  by the true odd extremal $g_{\alpha,1} \in \mathcal{S}_\alpha$ (`robertsonOddExtremal α 1`,
  `theorem_2_3_repaired_bound`, `theorem_2_3_repaired_sharp`, `corollary_2_3_repaired`,
  `corollary_2_3_repaired_sharp`).

### 6. Theorem 2.4 (`Aha-Raj-Wang-P1-19-11-2025.tex:464-470`, `Th-4.4`)

- **Compiled statement**: Claims $\|S f\| \le 2\cos\alpha(2 - \cos\alpha)$ (and sharpness) for
  $f \in \mathcal{S}_\alpha$, $-\pi/2 < \alpha < \pi/2$.
- **Disproof under $f''(0) = 0$**: In the proof (`L490`),
  $|1 - e^{-i\alpha}\cos\alpha|$ is replaced by $1 - |e^{i\alpha}\cos\alpha| = 1 - \cos\alpha$,
  whereas $|1 - e^{-i\alpha}\cos\alpha| = |\sin\alpha| > 1 - \cos\alpha$ for every $\alpha \neq 0$
  (`Papers.arxiv_2511_16702.norm_one_sub_exp_neg_I_mul_cos`). For every
  $\alpha \in (-\pi/2, \pi/2)$ with $\alpha \neq 0$, the odd extremal
  $g_{\alpha,1} \in \mathcal{S}_\alpha$ satisfies $g_{\alpha,1}''(0) = 0$ and strictly exceeds
  the claimed bound $2\cos\alpha(2 - \cos\alpha)$ at the explicit real point
  $r = \sqrt{(2 + \cos\alpha)/(2(1 + \cos\alpha))} \in (0, 1)$, proving
  $2\cos\alpha(2 - \cos\alpha) < (1 - r^2)^2 |S g_{\alpha,1}(r)| \le \|S g_{\alpha,1}\|$
  in `Papers.arxiv_2511_16702.theorem_2_4_refuted` and
  `Papers.arxiv_2511_16702.theorem_2_4_norm_refuted`.
- **Corrected upper bound and valid $\alpha = 0$ case**: Replacing $1 - \cos\alpha$ by
  $|\sin\alpha|$ yields the valid upper bound $\|S f\| \le 2\cos\alpha(1 + |\sin\alpha|)$ under
  $f''(0) = 0$ (`Papers.arxiv_2511_16702.theorem_2_4_repaired_upper_bound`). At $\alpha = 0$,
  Corollary 2.4 (`\|S f\| \le 2`, sharp via $f_0$) holds unconditionally for all
  $f \in \mathcal{S}_0$ (`Papers.arxiv_2511_16702.corollary_2_4`, `corollary_2_4_sharp`).

### 7. Theorem 2.5 (`Aha-Raj-Wang-P1-19-11-2025.tex:550-559`, `Th-4.5`) and Corollary 2.5 (`L560-569`)

- **Compiled statement**: Claims
  $(1 - |z|^2)^2 |S_f(z)| \le 2\cos\alpha\left(1 + (1 - \cos\alpha)\frac{1+\gamma}{1-\gamma}\right)$
  for $\gamma = |f''(0)| / (2\cos\alpha)$, and Corollary 2.5 retains the parameter $\alpha$ in the
  conclusion despite specializing to $f \in \mathcal{S}_0$.
- **Counterexample and formalization**: For every $\alpha \in (-\pi/2, \pi/2)$ with $\alpha \neq 0$, the odd extremal
  $g_{\alpha,1} \in \mathcal{S}_\alpha$ has $\gamma = 0 < 1$ and strictly violates the claimed
  bound (`Papers.arxiv_2511_16702.theorem_2_5_refuted`).
- **Formalization**: Replacing $1 - \cos\alpha$ by $|\sin\alpha|$ and requiring $\gamma < 1$ yields
  $(1 - |z|^2)^2 |S_f(z)| \le 2\cos\alpha\left(1 + |\sin\alpha|\frac{1+\gamma}{1-\gamma}\right)$
  (`Papers.arxiv_2511_16702.theorem_2_5_repaired`), which at $\alpha = 0$ reduces to the valid
  unconditional convex bound $(1 - |z|^2)^2 |S_f(z)| \le 2$
  (`Papers.arxiv_2511_16702.corollary_2_5_at_zero`).

## Source & Attribution

- **Title**: *Pre-Schwarzian and Schwarzian norm Estimates for Robertson class*
- **Author(s)**: Molla Basir Ahamed, Rajesh Hossain, Xiaoyuan Wang
- **Copyright**: Copyright © 2025 Molla Basir Ahamed, Rajesh Hossain, Xiaoyuan Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.16702 (`arXiv:2511.16702v1`); arXiv math.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
