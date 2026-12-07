# Formalization of *Interesting Deformed $q$-Series Involving The Central Fibonomial Coefficient*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Ronald Orozco López, *Interesting Deformed $q$-Series Involving The Central Fibonomial Coefficient* (`arXiv:2504.07352v1`).

## Formalization Notes

The notes below record statement discrepancies and branch/convergence notes observed while formalizing Ronald Orozco López, *Interesting Deformed $q$-Series Involving The Central Fibonomial Coefficient* (`arXiv:2504.07352v1`, `main.tex`). All line citations refer strictly to `main.tex` of `arXiv:2504.07352v1`. Each amended identity is proved in Lean 4, and the corresponding counterexamples and divergence witnesses are formalized in `Papers/arxiv-2504.07352/ErrataWitnesses.lean`, `Papers/arxiv-2504.07352/ErrataSpecializations.lean`, and `Papers/arxiv-2504.07352/Section1_Lehmer.lean`.

### Section 1: Classical Lehmer Series

1. **Missing leading minus sign in `eqn_iden1` (`main.tex` L66)**:
   The source writes
   $$\sum_{n=0}^{\infty}\binom{2n}{n}\frac{(-1)^n}{2^{2n}(2n-1)}x^n = \sqrt{1+x}.$$
   Since $(1 + x)^{1/2} = \sum_{n=0}^\infty \binom{1/2}{n} x^n$ and $\binom{1/2}{n} = -\binom{2n}{n}\frac{(-1)^n}{2^{2n}(2n-1)}$, the right-hand side is $-\sqrt{1+x}$ for $|x| < 1$. At $x = 0$, the series evaluates to $-1 \neq 1 = \sqrt{1+0}$.
   - **Witnesses**: `centralBinom_div_two_mul_sub_one_at_zero_ne_sqrt` (`Section1_Lehmer.lean`), `erratum1_eqn_iden1_counterexample` (`ErrataWitnesses.lean`).
   - **Repaired**: `hasSum_centralBinom_div_two_mul_sub_one`, `tsum_centralBinom_div_two_mul_sub_one` (`Section1_Lehmer.lean`).

2. **Sign of the linear term in `eqn_iden5` (`main.tex` L70)**:
   The source writes the linear term $+x(\ln 4 - 1)$, whereas subtracting the shifted Catalan generating series from the logarithmic central binomial series yields $+x(1 - \ln 4)$. Since $\ln 4 > 1$, the two expressions differ by $2x(\ln 4 - 1) \neq 0$ for every nonzero $x$ with $|x| < 1/4$ (witnessed explicitly at $x = 3/16$).
   - **Witnesses**: `centralBinom_div_mul_add_one_ne_paper` (`Section1_Lehmer.lean`), `erratum2_eqn_iden5_rhs_ne_corrected`, `erratum2_eqn_iden5_counterexample` (`ErrataWitnesses.lean`).
   - **Repaired**: `hasSum_centralBinom_div_mul_add_one`, `mul_tsum_centralBinom_div_mul_add_one`, `hasSum_centralBinom_div_mul_add_one_ite` (`Section1_Lehmer.lean`).

### Sections 2–3: $q$-Calculus and Deformed Basic Hypergeometric Series

3. **Missing square on $q$ in the duplication identity (`main.tex` L106)**:
   The source writes $(a; q)_{2n} = (a; q^2)_n (a q; q)_n$, omitting the square on $q$ in the second factor. The valid identity is $(a; q)_{2n} = (a; q^2)_n (a q; q^2)_n$. At $(a, q, n) = (1/2, 1/2, 2)$ over $\mathbb{Q}$, the two sides are unequal.
   - **Witness**: `erratum3_qPochhammer_two_mul_counterexample` (`ErrataWitnesses.lean`).
   - **Repaired**: `qPochhammer_two_mul_repaired` (`Section2_3_DeformedQ.lean`).

4. **Index typo and omitted convergence assumptions in Theorem `theo_1Phi0` (`main.tex` L248, L287)**:
   In Theorem `theo_1Phi0` (L248) and inside the proof of `eqn_gAndrews` (L287), the factor inside the $j$-indexed sum is printed as $\mathrm{e}_q(q^i x, u)$ rather than $\mathrm{e}_q(q^j x, u)$ (used correctly at L256). Convergence of the expansion also requires $|q| < 1$, $|a| < 1$, and either $|u| < 1$ or ($|u| \le 1$ and $|x| < 1$).
   - **Repaired**: `hasSum_theo_1Phi0`, `theo_1Phi0` (`Section2_3_DeformedQ.lean`).

5. **Sign and nonvanishing discrepancies in `eqn_gAndrews` and Andrews specialization (`main.tex` L264, L298)**:
   Equation `eqn_gAndrews` (L264) writes ${}_1\phi_1(a; 0; q, x) = (-x, a; q)_\infty \cdot {}_2\phi_1(0, 0; -x; q, a)$ instead of ${}_1\phi_1(a; 0; q, -x)$ on the left-hand side (because $\mathrm{e}_q(-x, q) = (-x; q)_\infty$, matching Euler-II with $x \mapsto -x$). Furthermore, $(-x; q)_\infty \neq 0$ (alongside $|q| < 1$ and $|a| < 1$) is required to avoid dividing by zero in $(-x; q)_j$. Consequently, setting $x = q$ directly in L264 as printed fails (for example at $a = 0$, $q = 1/2$); Andrews's identity at L298 arises from setting $x = q$ in the $-x$ identity (equivalently $x = -q$ in the unnegated ${}_1\phi_1(a; 0; q, x)$).
   - **Witnesses**: `erratum4_eqn_gAndrews_counterexample` (at $(a, q, x) = (0, 1/2, 1/2)$), `erratum4_eqn_gAndrews_andrews_at_q_counterexample` (L298 at $a = 0, q = 1/2$), and `erratum4_eqn_gAndrews_pole_counterexample` (sharpness of $(-x; q)_\infty \neq 0$ at $(a, q, x) = (1/2, 1/2, -1)$) (`ErrataWitnesses.lean`).
   - **Repaired**: `cor_gAndrews_repaired`, `andrews_identity_all` (`Section2_3_DeformedQ.lean`).

### Sections 4–5: Central Fibonomials and Deformed Lehmer $q$-Series

6. **Sign, exponent, and branch-cut discrepancies in $\left\{\begin{smallmatrix}1/2\\n\end{smallmatrix}\right\}_{s,t}$ (`main.tex` L391–392) and proof typo at L448**:
   - At L391 (`eqn1_bino_(1/2)`), the source omits the leading minus sign and writes $\sqrt{\varphi_{s,t}}^{-3n+1}$ instead of $\varphi_{s,t}^{(-3n+2)/2}$, losing a factor of $-\sqrt{\varphi_{s,t}}$. At $(s, t, n) = (3, -2, 0)$ (where $\varphi_{3,-2} = 2$ and $q = 1/2$), the left-hand side is $1$ whereas the source expression has negative real part $(1 - \sqrt{1/2}) / (1 - \sqrt{2}) < 0$.
   - At L392 (`eqn3_bino_(1/2)`), writing $\sqrt{q^{-1}} = (q^{-1})^{1/2}$ disagrees in sign with $q^{-1/2}$ under the principal complex square root when $t > 0$ ($q < 0$), as witnessed at $(s, t, n) = (1, 2, 1)$ ($q = -1/2$); using $q^{-1/2}$ preserves the identity in both the $t < 0$ and $t > 0$ regimes.
   - Inside the proof of Theorem `theo_rep_dbhs` at L448, $(q^\alpha; q)_n$ is a misprint for $(q^{-\alpha}; q)_n$ (the statement L436 and lines L447, L451 are unaffected).
   - **Witnesses**: `erratum5_genFibonomial_half_counterexample`, `erratum5_eqn3_bino_half_branch_counterexample` (`ErrataWitnesses.lean`).
   - **Repaired**: `eqn1_bino_half_repaired`, `eqn3_bino_half` (`Section4_Fibonomial.lean`).

7. **Insufficient convergence hypothesis for the deformed $q$-exponential representation (`main.tex` L460–463)**:
   The theorem states $\mathbf{R}_\alpha(x; u \mid s, t) = (q^{-\alpha}; q)_\infty \sum_{n=0}^\infty \frac{q^{-\alpha n}}{(q; q)_n} \mathrm{e}_q(-\varphi_{s,t}^{\alpha-1} q^{\alpha+n} x, -u/t)$ for "all complex number $\alpha$ with $\alpha \neq n$". When $0 < |q| < 1$ and $\mathrm{Re}(\alpha) > 0$ (for example $\alpha = 1/2$, which satisfies $\alpha \notin \mathbb{N}$), $|q^{-\alpha}| > 1$, so the series diverges even at $u = 1$, $x = 0$. Convergence holds under $|q^{-\alpha}| < 1$ together with $|u/t| < 1$ or ($|u/t| \le 1$ and $|\varphi_{s,t}^{\alpha-1} q^\alpha x| < 1$).
   - **Witness**: `erratum6_rr_half_series_not_summable` (`ErrataWitnesses.lean`, at $(s, t, \alpha, u, x) = (3, -2, 1/2, 1, 0)$).
   - **Repaired**: `theo_rep_deformedQExp` (`Section4_DeformedLehmer.lean`).

8. **Section 5.2 deformed $q$-Lehmer identities (`main.tex` L470–789)**:
   - **`theo_dfg_iden1` (L470–478)**: Inherits the missing leading minus sign and writes $\sqrt{\varphi_{s,t}}$ in place of $\varphi_{s,t}$ in the right-hand denominator. Disproved at $(s, t, u, x) = (3, -2, 1, 0)$ by `erratum7_theo_dfg_iden1_counterexample` (`ErrataWitnesses.lean`); repaired by `theo_dfg_iden1_repaired` (`Section4_DeformedLehmer.lean`).
   - **Proof misprints (`theo_dfg_iden2` L519, `theo_dfg_iden3` L564)**: L519 omits the exponent $n$ on $(4x / \sqrt{-t\varphi_{s,t}})$ and L564 omits the prefactor $\frac{1}{1-q}$, though the theorem statements at L504 and L537 are unaffected.
   - **`theo_dfg_iden5` (L620–627)**: The right-hand denominator writes $(1 - q)^2 (1 + q)$ instead of $(1 - q)^3 (1 + q)$ (stemming from L642 omitting $(1 - q)$ in $(q^2; q)_n / (q^3; q)_n$, alongside stray `d_q\theta` / $\theta$ tokens and an extra factor of $x$ in L642–649). Disproved at $(s, t, u, x) = (3, -2, 0, 1/10)$ by `erratum8_theo_dfg_iden5_counterexample` (`ErrataWitnesses.lean`); repaired by `theo_dfg_iden5_repaired` (`Section4_DeformedLehmer.lean`).
   - **`theo_dfg_iden7` (L702–716)**: Omits $(1 - q)$ in the first right-hand term and writes $-4 u^2 x / (t^2 \sqrt{-t\varphi_{s,t}})$ instead of $+4 u^2 x / (t^2 \sqrt{-t\varphi_{s,t}})$ in the second ${}_1\Phi_0$ argument. Disproved at $(s, t, u, x) = (3, -2, 0, 1/10)$ by `erratum9_theo_dfg_iden7_counterexample` (`ErrataWitnesses.lean`); repaired by `theo_dfg_iden7_repaired` (`Section4_DeformedLehmer.lean`).
   - **`theo_dfg_iden8` (L754–761, L777)**: Starts the sum at $n = 1$ instead of $n = 0$, omits the matching factor $x$ on the left-hand side, and writes the right-hand argument as $-4x^2 / (t \sqrt{\varphi_{s,t}})$ instead of $4x^2 / \sqrt{-t \varphi_{s,t}}$ (note also L777 writes $4\theta^2 / \sqrt{\varphi_{s,t}}$, omitting $-t$). Disproved at $(s, t, u, x) = (3, -2, 0, 1/10)$ by `erratum10_theo_dfg_iden8_counterexample` (`ErrataWitnesses.lean`); repaired by `theo_dfg_iden8_repaired` and `theo_dfg_iden8_div_x` (`Section4_DeformedLehmer.lean`).

### Section 6: Specializations (`ErrataSpecializations.lean`)

9. **Section 6.1 — Euler-Type 1 (`u = -t`, `main.tex` L794–876)**:
   - **Identity 1 (L797–798)**: Inherits the omitted leading minus sign and $\sqrt{\varphi_{s,t}}$ in place of $\varphi_{s,t}$, and requires $|\varphi_{s,t}^{-1/2} \sqrt{q} x| < 1$ (`sec5_1_iden1_repaired`).
   - **Identity 2 (L802)**: Writes $-x$ instead of $4x$ in the left-hand summand and omits $|4x / \sqrt{-t\varphi_{s,t}}| < 1$ (witnessed at $(s, t, x) = (3, -2, 1/10)$ by `erratum11_sec5_1_L802_counterexample`; repaired by `sec5_1_iden2_repaired`).
   - **Identities 3–8 (L806–875)**: Omit the convergence hypothesis $|4x / \sqrt{-t\varphi_{s,t}}| < 1$ (or $|4x^2 / \sqrt{-t\varphi_{s,t}}| < 1$ in L868).
   - **Identity 5 (L828–835)**: Writes $(1 - q^{n+2})$ instead of $(1 - q^{n+1})$ on the left-hand side and $(1 - q)^2$ instead of $(1 - q)^3$ on the right-hand side (`sec5_1_iden5_repaired`).
   - **Identity 7 (L850–864)**: Retains an unspecialized $(-u/t)^{\binom{n}{2}}$ factor on the left-hand side, omits $(1 - q)$ in the first term, and writes $-4x / \sqrt{-t\varphi_{s,t}}$ instead of $+4x / \sqrt{-t\varphi_{s,t}}$ in the second ${}_1\phi_0$ (`sec5_1_iden7_repaired`).
   - **Identity 8 (L868–875)**: Starts at $n = 1$ instead of $n = 0$, omits $x$ on the left-hand side, and writes $-4x^2 / (t\sqrt{\varphi_{s,t}})$ instead of $4x^2 / \sqrt{-t\varphi_{s,t}}$ (witnessed at $(s, t, x) = (3, -2, 0)$ by `erratum11_sec5_1_L869_counterexample`; repaired by `sec5_1_iden8_repaired` and `sec5_1_iden8_div_x`).

10. **Section 6.2 — Euler-Type 2 (`u = -tq`, `main.tex` L880–974)**:
    - **Identity 1 (L882–891)**: L882 prints the specialization condition $\varphi_{s,t}^{-3/2}\sqrt{-t}x = q$ before leaving $x$ general in L884–891. The display L884–891 inherits the omitted minus sign and $\sqrt{\varphi_{s,t}}$, and expresses the right-hand side via ${}_2\phi_1(0, 0; -\varphi_{s,t}^{-3/2}\sqrt{-t}x; q, q^{-1/2})$, which diverges whenever $0 < |q| < 1$ since $|q^{-1/2}| > 1$ (witnessed at $(s, t, x) = (3, -2, 1)$ by `erratum11_sec5_2_L885_not_summable`). The convergent ${}_1\phi_1$ form holds for all $x \in \mathbb{C}$ (`sec5_2_iden1_phi11`).
    - **First Andrews specialization (L893–897)**: Assumes $\varphi_{s,t}^{-3/2}\sqrt{-t}x = q$ instead of $-q$ (which would leave $(-1)^n$ in the summand), inherits the omitted minus sign and $\sqrt{\varphi_{s,t}}$, and writes $(-\sqrt{q}; q^2)_\infty$ instead of $(\sqrt{q}; q^2)_\infty$ (witnessed at $(s, t) = (3, -2)$ by `erratum11_sec5_2_L895_counterexample`; repaired by `sec5_2_andrews_iden1_repaired`).
    - **Second Andrews specialization (L898–901)**: Writes $4x = \sqrt{-t}q$ (omitting $\sqrt{\varphi_{s,t}}$) and writes $(-x / \sqrt{-t\varphi_{s,t}})^n$ instead of $(4x / \sqrt{-t\varphi_{s,t}})^n$ (witnessed at $(s, t) = (3, -2)$ by `erratum11_sec6_2_L898_counterexample`; repaired by `sec5_2_andrews_iden2_repaired` and generalized by `sec5_2_iden2_phi21`).
    - **Identity 5 (L926–933)**: Writes $(1 - q^{n+2})$ instead of $(1 - q^{n+1})$, $(1 - q)^2$ instead of $(1 - q)^3$, and $\theta$ instead of $x$ inside ${}_3\phi_3$ (`sec5_2_iden5_repaired`).
    - **Identity 6 (L937–944)**: Omits the lower parameter $0$ in ${}_1\phi_1$ (`sec5_2_iden6_repaired`).
    - **Identity 7 (L948–962)**: Omits $(1 - q)$ in the first term, omits the lower parameter $0$ in the first ${}_1\phi_1$, and writes ${}_1\phi_0$ instead of ${}_1\phi_1(q^2\sqrt{q}; 0; q, \dots)$ in the second term (`sec5_2_iden7_repaired`).
    - **Identity 8 (L966–973)**: Starts at $n = 1$ instead of $n = 0$, omits $x$ on the left-hand side, omits the lower parameter $0$ in ${}_3\phi_3$, and writes $-4x^2 / (t\sqrt{\varphi_{s,t}})$ instead of $-4x^2 / \sqrt{-t\varphi_{s,t}}$ (witnessed at $(s, t, x) = (3, -2, 0)$ by `erratum11_sec5_2_L967_counterexample`; repaired by `sec5_2_iden8_repaired` and `sec5_2_iden8_div_x`).

11. **Section 6.3 — Rogers–Ramanujan-Type (`u = -tq^2`, $x \mapsto qx$, `main.tex` L977–1073)**:
    - **Identity 1 (L981–988)**: Inherits the omitted minus sign and $\sqrt{\varphi_{s,t}}$ (`sec5_3_iden1_repaired`).
    - **Identity 5 (L1025–1032)**: Writes $(1 - q^{n+2})$ instead of $(1 - q^{n+1})$ and $(1 - q)^2$ instead of $(1 - q)^3$ (`sec5_3_iden5_repaired`).
    - **Identity 7 (L1047–1061)**: Omits $(1 - q)$ in the first right-hand term and writes $4q^3 x / \sqrt{-t\varphi_{s,t}}$ instead of $4q^4 x / \sqrt{-t\varphi_{s,t}}$ in the first ${}_1\phi_2$ (`sec5_3_iden7_repaired`).
    - **Identity 8 (L1065–1072)**: Starts at $n = 1$ instead of $n = 0$, omits $x$ on the left-hand side, writes exponent $n^2 + n + 1$ instead of $n^2 + n$, and writes $-4q^2 x^2 / (t\sqrt{\varphi_{s,t}})$ instead of $4q^2 x^2 / \sqrt{-t\varphi_{s,t}}$ (witnessed at $(s, t, x) = (3, -2, 0)$ by `erratum11_sec5_3_L1066_counterexample`; repaired by `sec5_3_iden8_repaired` and `sec5_3_iden8_div_x`).

12. **Section 6.4 — Exton-Type (`u = -t\sqrt{q}`, `main.tex` L1075–1171)**:
    - **Sign flip in Exton reductions (L1078–1140)**: Because the Exton reduction (L195–208) negates the argument $z \mapsto -z$, lines L1084, L1095, L1106, L1117, L1128, and L1139 each omit the sign negation in the right-hand ${}_{2r+2}\phi_{2r+2}$ argument (witnessed for L1089–1096 at $(s, t, x) = (3, -2, 1/10)$ by `erratum11_sec6_4_L1089_counterexample`; repaired by `sec5_4_iden1_repaired` through `sec5_4_iden6_repaired`).
    - **Identity 1 (L1079)**: Inherits the omitted leading minus sign and $\sqrt{\varphi_{s,t}}$ (`sec5_4_iden1_repaired`).
    - **Fourth-root branches for $t > 0$ (L1081, L1114, L1125, L1136, L1147, L1166)**: Under principal complex roots when $t > 0$ ($q < 0$), $\sqrt[4]{q^3} = (q^3)^{1/4}$ and $\sqrt[4]{q^{-1}} = (q^{-1})^{1/4}$ fail $(\sqrt[4]{q^3})^2 = q\sqrt{q}$ and $(\sqrt[4]{q^{-1}})^2 = q^{-1/2}$; defining the fourth root iteratively as $q_4 = (q^{1/2})^{1/2}$ ensures $q_4^2 = \sqrt{q}$, $(q_4^{-1})^2 = q^{-1/2}$, and $(q_4^3)^2 = q\sqrt{q}$ for both $t < 0$ and $t > 0$.
    - **Identity 5 (L1122–1126)**: Writes $(1 - q^{n+2})$ instead of $(1 - q^{n+1})$ on the left-hand side, $(1 - q)^2(1 + q)$ instead of $(1 - q)^3(1 + q)$ on the right-hand side, and repeated lower parameters $\sqrt{q^3}, \sqrt{q^3}$ instead of $q\sqrt{q}, -q\sqrt{q}$ (`sec5_4_iden5_repaired`).
    - **Identity 7 (L1145)**: Omits $(1 - q)$ in the first right-hand term (`sec5_4_iden7_repaired`).
    - **Identity 8 (L1162–1169)**: Starts at $n = 1$ instead of $n = 0$, omits $x$ on the left-hand side, and writes $-4x^2 / (t\sqrt{\varphi_{s,t}})$ instead of $-4x^2 / \sqrt{-t\varphi_{s,t}}$ (witnessed at $(s, t, x) = (3, -2, 0)$ by `erratum11_sec5_4_L1163_counterexample`; repaired by `sec5_4_iden8_repaired` and `sec5_4_iden8_div_x`).

13. **Section 6.5 — $(s, t)$-Catalan Series (`u = -t\varphi_{s,t}^2`, `main.tex` L1174–1257)**:
    - **Convergence domain (L1187–1256)**: Identities 3–8 omit the convergence conditions $|\varphi_{s,t}^2| < 1$ or ($|\varphi_{s,t}^2| \le 1$ and $|4x / \sqrt{-t\varphi_{s,t}}| < 1$, with $x^2$ in Identity 8). When $|\varphi_{s,t}| > 1$ (for example classical Fibonacci parameters $s = t = 1$), the series diverge for $x \neq 0$ (witnessed at $(s, t, x) = (1, 1, 1)$ by `erratum11_sec6_5_L1187_not_summable`).
    - **Identity 5 (L1210)**: The denominator writes $(1 - q)(1 + q)$ instead of $(1 - q)^2(1 + q)$ (`sec5_5_iden5_repaired`).
    - **Identity 7 (L1232, L1244)**: The first term omits a factor of $(1 - q)$ (writing $4(1 - q)(1 - \sqrt{q})x$ instead of $4(1 - q)^2(1 - \sqrt{q})x$), and the second ${}_1\Phi_0$ argument writes $-4\varphi_{s,t}^4 x$ instead of $+4\varphi_{s,t}^4 x$ (`sec5_5_iden7_repaired`).
    - **Identity 8 (L1249–1256)**: Starts at $n = 1$ instead of $n = 0$, omits $x$ on both sides, and writes $-4x^2 / (t\sqrt{\varphi_{s,t}})$ instead of $4x^2 / \sqrt{-t\varphi_{s,t}}$ (witnessed at $(s, t, x) = (3, -2, 0)$ by `erratum11_sec5_5_L1250_counterexample`; repaired by `sec5_5_iden8_repaired` and `sec5_5_iden8_div_x`).

## Source & Attribution

- **Title**: *Interesting Deformed $q$-Series Involving The Central Fibonomial Coefficient*
- **Author(s)**: Ronald Orozco López
- **Copyright**: Copyright © 2025 Ronald Orozco López (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07352 (`arXiv:2504.07352v1`); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. Mathematical statements and proofs have been translated and formalized in Lean 4, with explicit convergence hypotheses and repaired statements for verified source discrepancies documented in `## Formalization Notes`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axiom profile**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms, no megatheorems, and no open-conjecture or preprint hypotheses.
- **Coverage**: Every mathematical definition, theorem, proposition, corollary, and displayed identity across Sections 1–6 of `arXiv:2504.07352v1` (`main.tex`, lines 48–1257) is formalized on canonical Mathlib, `TauCeti`, and `PaperLib` types (`ℝ`, `ℂ`, `Nat.choose`, `LinearRecurrence.lucasU`, `TauCeti.qPochhammer`, `TauCeti.qPochhammerInf`, `QAnalogue.qBinom`, `QCalculus.qDeriv`, `QCalculus.jacksonIntegral`, `QCalculus.basicHypergeom`, `QCalculus.deformedBasicHypergeom`, `QCalculus.deformedQExp`, `LucasSequence.fibConst`, `LucasSequence.fibRatio`, `LucasSequence.genFibonomial`, and `LucasSequence.stCatalan`).
- **Explicit analytic & parameter hypotheses**:
  - Convergence domains for series identities ($|x| < 1$, $|x| < 1/4$, $|x| < 1/2$, $|q| < 1$, $|a| < 1$, $|u/t| < 1 \lor (|u/t| \le 1 \land \dots)$, $|q^{-\alpha}| < 1$, and $(-x; q)_\infty \ne 0$) and removable singularities at $x = 0$ are made explicit, with the continuous extensions and $x = 0$ values also proved separately.
  - Real hyperbolic $(s, t)$-Fibonomial parameters ($s > 0$, $t \ne 0$, $s^2 + 4t > 0$) handle both $t < 0$ ($0 < q < 1$) and $t > 0$ ($-1 < q < 0$) uniformly using principal complex powers and the iterated principal fourth root $q_4 = (q^{1/2})^{1/2}$, accompanied by joint non-vacuity witnesses for both sign regimes (`theo_1Phi0_nonvacuity_witness`, `section4_nonvacuity_witness`, `sec5_nonvacuity_neg_t`, `sec5_nonvacuity_pos_t`, `sec5_5_nonvacuity_neg_t_witness`, `sec5_4_and_5_5_nonvacuity_pos_t_witness`). For the degenerate repeated-root case $s^2 + 4t = 0$ ($s = \pm 2 i \sqrt{t}$), both Binet branches are proved directly on `LinearRecurrence.lucasU s (-t)` (`lucasU_repeated_root`, `lucasU_repeated_root_pm_I_sqrt`).
  - Where statements in `arXiv:2504.07352v1` contain mathematical discrepancies, the formalization proves the sharp amended identities and provides Lean counterexample or non-summability witnesses; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`arXiv:2504.07352v1`) | Lean module | Summary of contents |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv-2504.07352.lean` | Public import of all eight formalization modules |
| Deformed $q$-series prerequisites | `PaperLib/Analysis/QCalculus/Deformed.lean` | `${}_r\Phi_s$`, `$\mathrm{e}_q(z, u)$`, `$\mathcal{R}_q$`, `$\mathcal{E}_q$`, Euler/Rogers–Ramanujan/Exton reductions, convergence |
| Fibonomial & $(s, t)$-Catalan prerequisites | `PaperLib/NumberTheory/FibonacciPolynomial/Fibonomial.lean` | `$\varphi_{s,t}$`, `$\varphi'_{s,t}$`, `$q$`, `$\{\alpha\}_{s,t}$`, `$\left\{\begin{smallmatrix}\alpha\\k\end{smallmatrix}\right\}_{s,t}$`, `$C_{\{n\}}$`, `$q$-Pochhammer` factorizations |
| Section 1 (`main.tex` L62–85) | `Papers/arxiv-2504.07352/Section1_Lehmer.lean` | Eight classical Lehmer series of Type I and central Fibonomial-to-$q$-binomial bridge |
| Sections 2–3 (`main.tex` L86–331) | `Papers/arxiv-2504.07352/Section2_3_DeformedQ.lean` | `$q$-Pochhammer` / `$q$-binomial` laws, `$D_q$`, definite & termwise Jackson `$q$`-integral, `${}_1\Phi_0$` (`theo_1Phi0`), Corollaries `cor_gAndrews_repaired`, `cor_gAndrewsq2`, `cor_gAndrewssqrtq`, Andrews's identity for all `$a \in \mathbb{C}$` |
| Section 4 & Sec. 5.1 rewrites (`main.tex` L335–422) | `Papers/arxiv-2504.07352/Section4_Fibonomial.lean` | Characteristic roots, distinct- & repeated-root Binet formulas, reflection law, `$\alpha = \pm 1/2$` Fibonomial identities, Type I/II deformed Lehmer rewrites |
| Section 5 (`main.tex` L423–790) | `Papers/arxiv-2504.07352/Section4_DeformedLehmer.lean` | `$\mathbf{R}_\alpha(x; u \mid s, t)$`, DBHS & `$\mathrm{e}_q$` representations, eight deformed `$q$`-Lehmer identities |
| Sections 6.1–6.3 (`main.tex` L792–1073) | `Papers/arxiv-2504.07352/Section5_EulerRogers.lean` | Euler-Type 1 (`$u = -t$`), Euler-Type 2 (`$u = -t q$`, incl. Andrews specializations), and Rogers–Ramanujan-Type (`$u = -t q^2$`, `$x \mapsto q x$`) specializations |
| Sections 6.4–6.5 (`main.tex` L1075–1257) | `Papers/arxiv-2504.07352/Section5_ExtonCatalan.lean` | Exton-Type (`$u = -t \sqrt{q}$`) specializations via `$q_4 = (q^{1/2})^{1/2}$` and `$(s, t)$`-Catalan (`$u = -t \varphi_{s,t}^2$`) series |
| Formalization notes counterexamples (Secs. 1–5) | `Papers/arxiv-2504.07352/ErrataWitnesses.lean` | Machine-checked counterexamples and divergence witnesses across Sections 1–5 |
| Formalization notes counterexamples (Sec. 6) | `Papers/arxiv-2504.07352/ErrataSpecializations.lean` | Machine-checked counterexamples and divergence witnesses across Sections 6.1–6.5 |

## Building

From the repository root:

```bash
lake build
```
