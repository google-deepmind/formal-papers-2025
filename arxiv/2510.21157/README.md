# Transformation of Third Order Mock Theta Functions and New $q$-Series Identities (`arXiv:2510.21157`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Frank Garvan and Avi Mukhopadhyay, *"Transformation of Third Order Mock Theta Functions and New $q$-Series Identities"* (`arXiv:2510.21157`, source file `MockThetaWWatson.tex`).

## Source & Attribution

- **Title**: *Transformation of Third Order Mock Theta Functions and New $q$-Series Identities*
- **Author(s)**: Frank Garvan, Avi Mukhopadhyay
- **Copyright**: Copyright © 2025 Frank Garvan, Avi Mukhopadhyay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.21157 (`arXiv:2510.21157v1`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Garvan and Mukhopadhyay give a proof of Zwegers' vector-valued modular transformation law (Theorem 1.3 / Zwegers Theorem 3.6) for the completion $H(\tau) = F(\tau) - G(\tau) = (h_0(\tau), h_1(\tau), h_2(\tau))^T$ of Ramanujan's third-order mock theta functions $f(q)$ and $\omega(q)$ that avoids Watson's classical transformation formulae, relying instead on Appell–Lerch sum identities from Chapter 1 of Zwegers' thesis and three new $q$-series identities (`eq:NEWOMEGA`, `eq:NEWOMEGA2`, `eq:NEWF`) proved via $3$-dissections. Combining Theorem 1.3 with the transformation of the period integral vector $G(\tau)$ (Lemma 1.2) and Zwegers' Mordell-integral identification of $R(\tau)$ recovers Watson's transformation formulae (Lemma 1.1 and the $\alpha$-transformation).

Every definition, lemma, proposition, theorem, and display identity from Sections 1–4 of `arXiv:2510.21157` is formalized in `namespace Papers.arxiv_2510_21157` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. The two identities from Ramanujan's Lost Notebook (`eq:rlnomega`, `eq:rlnF`) mentioned as an open problem in Section 5 (Conclusion) are not proved in the paper and are outside the proved theorem scope here. Seven typographical/sign errors in compiled formulas of `arXiv:2510.21157` are documented in [Formalization Notes](#formalization-notes), each accompanied by a formalized counterexample and a proof of the sharp repaired statement.

## Module Map

Exported through [`Papers/arxiv_2510_21157.lean`](Papers/arxiv_2510_21157/):

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core definitions (`mockThetaF`, `mockThetaOmega`, `eulerProd`, `jacobiThetaZwegers`, `zwegersErf`, `zwegersBeta`, `zwegersR`, `appellLerchMu`, `completedMu`, `unaryTheta`, `g0..g2`, `eichlerIntegral`, `F0..F2`, `FVec`, `G0..G2`, `GVec`, `h0..h2`, `HVec`, $3$-dissection functions `etaQuotientDissectE0..E2`, `appellSumY*`). |
| `JacobiTheta.lean` | Quasi-periodicity and basic identities for Zwegers' Jacobi theta function $\vartheta(z; \tau)$, error function `zwegersErf_real`, and `jacobiThetaZwegers_one_third_two_mul`. |
| `QSeriesIdentities.lean` | Section 2.2: Dedekind $\eta$ inversion (`eq:Etatrans`), Jacobi triple product (`eq:JTP`), Andrews–Garvan crank generating identity (`eq:CRANK`), Watson's $\omega(q)$ identity (`eq:OMEGAWATSON`), Watson's $f(q)$ identity (`eq:fidWAT`, repaired factor $2$ + counterexample `watson_f_identity_unrepaired_false`). |
| `ZwegersTheta.lean` | Section 2.1: Proposition 2.1 (`zwegersR_add_one/add_tau/neg`), Proposition 2.3 (`unaryTheta_*`), Theorem 2.4 (`eichlerIntegral_unaryTheta_half_add`), Lemma 2.5 (`zwegersR_neg_half_div_two_sub`). |
| `CompletedMu.lean` | Section 2.1: Proposition 2.2(a),(c) — elliptic transformation, oddness, and symmetry of $\widetilde{\mu}(u, v; \tau)$. |
| `CompletedMuModularAux.lean` | Analytic, Cauchy–Riemann, residue, and $\eta$-multiplier helpers for Proposition 2.2(b). |
| `CompletedMuModular.lean` | Section 2.1: Proposition 2.2(b) — $S$-transformation and full $\mathrm{SL}_2(\mathbb{Z})$ modularity of $\widetilde{\mu}(u, v; \tau)$. |
| `ThetaQuotient.lean` | Theta-quotient identity (`eq:thetaid`) used in Section 3.3. |
| `ThreeDissections.lean` | Sections 3.3–3.4: Lemma 3.2 ($3$-dissection of the $\eta$-quotient) and Lemma 3.3(i)–(v) ($3$-dissections of $Y_0, Y_1, Y_2$). |
| `NewOmegaIdentity.lean` | Sections 3.4–3.5: Lemma 3.3(vi), Appell–Lerch shift identity, and the first new $\omega$-identity (`eq:NEWOMEGA`) in $q$-series, $\eta$-quotient, and $\mu$-function forms. |
| `ThirdOrderH2.lean` | Sections 3.1–3.2: Theorem 3.1 / `eq:h2mutilde` (`F2_eq_eta_sub_mu`, `h2_eq_eta_sub_completedMu`), counterexample `h2_thm_unrepaired_false`, and $S$-transformation `h2_neg_one_div` (`eq:3rdocomptrans`). |
| `ThirdOrderH0.lean` | Section 4.1: `F0_eq_eta_add_mu`, `h0_eq_eta_add_completedMu`, second new $\omega$-identity (`eq:newomid`/`eq:NEWOMEGA2`, counterexample `new_omega_identity_two_unrepaired_false`), and $S$-transformation `h0_neg_one_div` (`eq:Stransh0`). |
| `ThirdOrderH1.lean` | Section 4.2: $S$-transformation `h1_neg_one_div` (`eq:Stransh1`), `F1_eq_eta_sub_mu`, `h1_eq_eta_sub_completedMu`, and new $f$-identity (`eq:NEWF`, counterexample `new_f_identity_unrepaired_false`). |
| `PeriodIntegralsAux.lean` | Modularity, holomorphicity, exponential decay, and $S$-transformation of Eichler integrals of $g_0, g_1, g_2$, plus `periodIntegralZero` and `periodRVec`. |
| `PeriodIntegrals.lean` | Section 1: transformation matrices `matT`, `matS`, $T$-transformations of $F, G, H$ (`eq:T-transformation`), and Lemma 1.2 (`GVec_neg_one_div`). |
| `MordellIntegralsAux.lean` | Watson's Mordell integrals `watsonJ1`, `watsonJ2`, `watsonJ3`, trigonometric ratio identities, and holomorphicity on $\mathbb{H}$. |
| `MordellIntegrals.lean` | Zwegers' identification of $R(\tau)$ with $(j_2(\tau), -j_1(\tau), j_3(\tau))^T$ (`periodRVec_eq_watsonMordell`) and counterexample `watson_R_unrepaired_false`. |
| `MainTheorem.lean` | Section 1 headline assembly: Theorem 1.3 (`HVec_neg_one_div`, `zwegers_main_theorem`), Lemma 1.1 (`FVec_neg_one_div`, `FVec_neg_one_div_mordell`, `watson_lemma`), Watson's $\alpha$-transformation (`watson_alpha_transformation`), and counterexamples `h1_duplicate_mu_unrepaired_false` and `gabints_sqrt_i_unrepaired_false`. |

## Result Correspondence

| Paper Reference (`arXiv:2510.21157`) | Lean Declaration (`Papers.arxiv_2510_21157`) |
| :--- | :--- |
| Section 1, line 126 ($\alpha$-transformation) | `watson_alpha_transformation` |
| Lemma 1.1 (`lem:watsontrans`) | `FVec_add_one`, `FVec_neg_one_div`, `FVec_neg_one_div_mordell`, `watson_lemma` |
| Section 1, Zwegers Lemma 3.3 ($R(\tau)$ vs Mordell integrals) | `periodRVec_eq_watsonMordell` |
| Lemma 1.2 ($G$-transformation) | `GVec_add_one`, `GVec_neg_one_div` |
| Theorem 1.3 (`thm:Zwthm`, `eq:T-transformation`, `eq:S-transformation`) | `HVec_add_one`, `HVec_neg_one_div`, `zwegers_main_theorem` |
| `eq:NEWOMEGA` (Section 1 / 3.5) | `new_omega_identity_q`, `new_omega_identity_eta`, `new_omega_identity_mu` |
| `eq:NEWOMEGA2` / `eq:newomid` (Section 1 / 4.1) | `new_omega_identity_two_eta`, `new_omega_identity_two_mu` |
| `eq:NEWF` (Section 1 / 4.2) | `new_f_identity_eta`, `new_f_identity_mu` |
| Proposition 2.1 (`propo:Rellprops`) | `zwegersR_add_one`, `zwegersR_add_tau`, `zwegersR_neg` |
| Proposition 2.2 (`propo:mutwidprops`) | `completedMu_add_lattice`, `completedMu_neg`, `completedMu_swap`, `completedMu_neg_one_div`, `completedMu_modular` |
| Proposition 2.3 (`propo:gabprops`) | `unaryTheta_add_one_left`, `unaryTheta_add_one_right`, `unaryTheta_neg`, `unaryTheta_add_one_tau`, `unaryTheta_neg_inv_tau` |
| Theorem 2.4 (`thm:gabints`) | `eichlerIntegral_unaryTheta_half_add` |
| Lemma 2.5 (`lem:Rext`) | `zwegersR_neg_half_div_two_sub` |
| Section 2.2 (`eq:Etatrans`, `eq:JTP`, `eq:CRANK`, `eq:OMEGAWATSON`, `eq:fidWAT`) | `dedekindEta_neg_one_div`, `jacobi_triple_product_qPochhammer`, `crank_generating_identity`, `watson_omega_identity`, `watson_f_identity` |
| Theorem 3.1 / `eq:h2mutilde` (`thm:h2thm`) | `F2_eq_eta_sub_mu`, `h2_eq_eta_sub_completedMu` |
| Section 3.2 (`eq:3rdocomptrans`) | `h2_neg_one_div` |
| Section 3.3 (`eq:thetaid`, Lemma 3.2 `lem:eta3diss`) | `theta_quotient_identity`, `eta_quotient_three_dissection` |
| Section 3.4 (Lemma 3.3 `lem:mudiss`) | `appellSum_three_split`, `appellSumY0_three_dissection`, `appellSumY1_three_dissection`, `appellSumY0_sub_appellSumY2`, `appellSumY00_div_eulerProd`, `appellSumY01_div_eulerProd`, `appellSumY10_eq_zero`, `appellSumY11_eq_zero`, `appellSumY12_div_eulerProd`, `two_mul_appellSumY02_div_eulerProd` |
| Section 4.1 (`eq:Stransh0`) | `F0_eq_eta_add_mu`, `h0_eq_eta_add_completedMu`, `h0_neg_one_div` |
| Section 4.2 (`eq:Stransh1`) | `h1_neg_one_div`, `F1_eq_eta_sub_mu`, `h1_eq_eta_sub_completedMu` |

## Formalization Notes

This document records mathematical discrepancies found in the compiled LaTeX source of Frank Garvan and Avi Mukhopadhyay, *"Transformation of Third Order Mock Theta Functions and New $q$-Series Identities"* (`arXiv:2510.21157`, `MockThetaWWatson.tex`). Each entry cites the exact compiled location, summarizes the issue, and points to the formalized counterexample and repaired theorem in `namespace Papers.arxiv_2510_21157`.

1. **Section 1, Lemma 1.1 (`lem:watsontrans`, line 150)** — *First component of $R(\tau)$ printed as $j_1(\tau)$ instead of $j_2(\tau)$.*
   - **Printed formula**: $R(\tau) = 4\sqrt{3}\sqrt{-i\tau}(j_1(\tau), -j_1(\tau), j_3(\tau))^T$.
   - **Discrepancy**: Comparing with Zwegers' Lemma 3.3 (and the Eichler period integral of $g_0$), the first component is $j_2(\tau)$, not $j_1(\tau)$.
   - **Counterexample**: `watson_R_unrepaired_false` in `MordellIntegrals.lean` proves that at $\tau = i / 1000 \in \mathbb{H}$, $j_2(i/1000) \ne j_1(i/1000)$, so the printed vector formula fails.
   - **Repair**: `periodRVec_eq_watsonMordell` (`MordellIntegrals.lean`) and `FVec_neg_one_div_mordell`, `watson_lemma` (`MainTheorem.lean`) prove $R(\tau) = 4\sqrt{3}\sqrt{-i\tau}(j_2(\tau), -j_1(\tau), j_3(\tau))^T$ on $\mathbb{H}$.

2. **Section 2.1, Theorem 2.4 (`thm:gabints`, line 408)** — *Missing minus sign inside the square root $\sqrt{i(z+\tau)}$.*
   - **Printed formula**: $\int_{-\overline{\tau}}^{i\infty} \frac{g_{a+1/2, b+1/2}(z)\,dz}{\sqrt{i(z+\tau)}} = -e^{-\pi i a^2 \tau + 2\pi i a(b+1/2)} R(a\tau - b; \tau)$.
   - **Discrepancy**: Along the integration ray $z = -\tau + i v$ ($v > 2\mathrm{Im}\tau$), $-i(z+\tau) = v > 0$, whereas $i(z+\tau) = -v < 0$ has principal square root $i\sqrt{v}$, dividing the left-hand side by $i$. Elsewhere in the paper (e.g., Lemma 2.5 and Sections 3–4), the correct denominator $\sqrt{-i(z+\tau)}$ is used.
   - **Counterexample**: `gabints_sqrt_i_unrepaired_false` in `MainTheorem.lean` proves that the formula with $\sqrt{i(z+\tau)}$ fails at $\tau = i$, $a = 0$, $b = -1/4$.
   - **Repair**: `eichlerIntegral_unaryTheta_half_add` (`ZwegersTheta.lean`) proves the identity with $\sqrt{-i(z+\tau)}$.

3. **Section 2.2, `eq:fidWAT` (line 511)** — *Missing factor of $2$ in Watson's identity for $f(q)$.*
   - **Printed formula**: $f(q) = \frac{1}{(q;q)_\infty} \sum_{n=-\infty}^{\infty} \frac{(-1)^n q^{n(3n+1)/2}}{1 + q^n}$.
   - **Discrepancy**: The right-hand side evaluates to $\frac{1}{2} f(q)$ (for example, at $q \to 0$, the $n = 0$ term contributes $1/(1+1) = 1/2$ while $f(0) = 1$). The factor $2$ is restored in the paper's subsequent use of Watson's identity.
   - **Counterexample**: `watson_f_identity_unrepaired_false` in `QSeriesIdentities.lean` refutes the printed formula at $q = 1/2$.
   - **Repair**: `watson_f_identity` (`QSeriesIdentities.lean`) proves $f(q) = \frac{2}{(q;q)_\infty} \sum_{n \in \mathbb{Z}} \frac{(-1)^n q^{n(3n+1)/2}}{1 + q^n}$ for $0 < |q| < 1$ with $q^n \ne -1$.

4. **Section 3.1, Theorem 3.1 (`thm:h2thm`, lines 621–624)** — *Uncompleted $\mu$ and sign of arguments in the theorem statement.*
   - **Printed formula**: $h_2(\tau) = 2\frac{\eta(6\tau)^2 \eta(3\tau/2)^2}{\eta(3\tau)^2 \eta(\tau)} - 4 q^{-1/24} \mu(3\tau/2 + 1/2, \tau; 3\tau)$.
   - **Discrepancy**: The theorem statement prints the uncompleted Appell–Lerch series $\mu(3\tau/2 + 1/2, \tau; 3\tau)$ rather than the completed function $\widetilde{\mu}(-3\tau/2 + 1/2, -\tau; 3\tau)$ that is actually derived in equation `eq:h2mutilde` of the proof.
   - **Counterexample**: `h2_thm_unrepaired_false` in `ThirdOrderH2.lean` refutes the printed statement at $\tau = i$ (where $h_2(i) = 0$ by the $S$-transformation, while the printed right-hand side has strictly positive real part).
   - **Repair**: `h2_eq_eta_sub_completedMu` (`ThirdOrderH2.lean`) proves the sharp identity `eq:h2mutilde`: $h_2(\tau) = 2\frac{\eta(6\tau)^2 \eta(3\tau/2)^2}{\eta(3\tau)^2 \eta(\tau)} - 4 q^{-1/24} \widetilde{\mu}(-3\tau/2 + 1/2, -\tau; 3\tau)$.

5. **Section 1, `eq:NEWOMEGA2` (lines 231–234)** — *Sign error $+\frac{4}{3}$ instead of $-\frac{4}{3}$ in the introduction display.*
   - **Printed formula**: $2q^2\omega(q^3) = -\frac{2i}{\sqrt{3}} + \frac{2}{3}\frac{\eta(2\tau)^4}{\eta(6\tau)\eta(\tau)^2} + \frac{4}{3}\frac{e^{-\pi i/3}}{E(q^6)}\sum_{n \in \mathbb{Z}} \frac{(-1)^n \zeta_3^{2n} q^{n^2+n}}{1 - \zeta_3 q^{2n+1}}$.
   - **Discrepancy**: Section 4.1 (`eq:newomid`) derives the same identity with $-\frac{4}{3}$ on the Appell–Lerch sum; the introduction reverses this sign to $+\frac{4}{3}$.
   - **Counterexample**: `new_omega_identity_two_unrepaired_false` in `ThirdOrderH0.lean` refutes the $+\frac{4}{3}$ sign at $\tau = i$.
   - **Repair**: `new_omega_identity_two_eta` and `new_omega_identity_two_mu` (`ThirdOrderH0.lean`) prove the identity with $-\frac{4}{3}$.

6. **Section 1, `eq:NEWF` (lines 235–237)** — *Sign error $-\frac{4}{3}$ and denominator $1 + q^{2n}$ in the introduction display.*
   - **Printed formula**: $q^{-1/8} f(q^3) = \frac{1}{3}\frac{\eta(\tau)^4}{\eta(3\tau)\eta(2\tau)^2} - \frac{4}{3}\frac{q^{-1/8}}{E(q^3)}\sum_{n \in \mathbb{Z}} \frac{(-1)^n \zeta_3^n q^{(n^2+n)/2}}{1 + q^{2n}}$.
   - **Discrepancy**: Section 4.2 derives this identity with $+\frac{4}{3}$ and denominator $1 + q^n$ (rather than $-\frac{4}{3}$ and $1 + q^{2n}$).
   - **Counterexample**: `new_f_identity_unrepaired_false` in `ThirdOrderH1.lean` refutes the printed introduction formula at $\tau = i$.
   - **Repair**: `new_f_identity_eta` and `new_f_identity_mu` (`ThirdOrderH1.lean`) prove the identity with $+\frac{4}{3}$ and denominator $1 + q^n$.

7. **Section 4.2, display for $h_1(\tau)$ (line 1101)** — *Duplicate uncompleted $\mu$ term retained alongside $\widetilde{\mu}$.*
   - **Printed formula**: $h_1(\tau) = 2\frac{\eta(3\tau)^4}{\eta(\tau)\eta(3\tau/2)^2} - 4i q^{-1/24}\mu(3\tau/2, \tau; 3\tau) - 4i q^{-1/24}\widetilde{\mu}(3\tau/2, \tau; 3\tau)$.
   - **Discrepancy**: Combining $-4i q^{-1/24}\mu(3\tau/2, \tau; 3\tau)$ with the Eichler integral $+2 q^{-1/24} R(-\tau/2; 3\tau)$ yields $-4i q^{-1/24}\widetilde{\mu}(3\tau/2, \tau; 3\tau)$ alone; the printed line accidentally retains the uncompleted $\mu$ term as well (which is dropped in the very next equation on line 1105).
   - **Counterexample**: `h1_duplicate_mu_unrepaired_false` in `MainTheorem.lean` refutes the printed line at $\tau = i$ by proving $\mu(3i/2, i; 3i) \ne 0$.
   - **Repair**: `h1_eq_eta_sub_completedMu` (`ThirdOrderH1.lean`) proves $h_1(\tau) = 2\frac{\eta(3\tau)^4}{\eta(\tau)\eta(3\tau/2)^2} - 4i q^{-1/24}\widetilde{\mu}(3\tau/2, \tau; 3\tau)$.
