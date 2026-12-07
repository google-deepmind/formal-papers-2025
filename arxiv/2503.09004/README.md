# Formalization of `arXiv:2503.09004`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jihua Yang and Qipeng Zhang, *Bifurcation of limit cycles from a cubic reversible isochrone* (`arXiv:2503.09004`), verified unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms and zero `sorry`.

## Source & Attribution

- **Title**: *Bifurcation of limit cycles from a cubic reversible isochrone*
- **Author(s)**: Jihua Yang, Qipeng Zhang
- **Copyright**: Copyright © 2025 Jihua Yang, Qipeng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.09004 (`arXiv:2503.09004v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

This formalization covers all mathematical definitions, algebraic recurrences, elliptic-integral evaluations, Poincaré–Melnikov reduction, and analytical limit-cycle bounds in `main.tex` under **standard Lean axioms**:

- **Theorem 1.1 (`Papers.arxiv_2503_09004.theorem_1_1`)**:
  - **Upper bound (`theorem_1_1_upper_bound`)**: For every `n ≥ 1` and perturbation polynomial `f(x) = ∑_{i=0}^n a_i x^i` whose Abelian integral `I(h)` (`abelianIntegral a n`) is not identically zero on `(0, ∞)`, on every compact energy strip `annulusStrip h₁ h₂` (`0 < h₁ ≤ h₂`) of the period annulus around `(-1, 0)` and all sufficiently small nonzero `ε`, system `(1.6)_ε` has finitely many periodic orbits `P` and limit cycles `L`, with `L.ncard ≤ P.ncard ≤ 10 * n + 5 ≤ 22 * n + 6` (and sharply `≤ 1` for `n ≤ 2`, `≤ 10 * n + 1` for odd `n ≥ 3`).
  - **Lower bounds (`theorem_1_1_lower_bound_n1`, `theorem_1_1_lower_bound_n2`, `theorem_1_1_lower_bound_n3`)**: For `n = 1, 2`, there exist coefficient sequences with `a n ≠ 0` producing `1` limit cycle (`L.ncard = 1`) on a compact energy strip; for `n = 3`, there exists a coefficient sequence with `a 3 ≠ 0` producing at least `2` disjoint limit cycles (`2 ≤ L.ncard`).
- **Source repairs & non-formalized figures**: Five statement discrepancies in `arXiv:2503.09004` (sign/factor slips in Lemma 2.4, the false `n + m + 1` elliptic zero bound of Proposition 3.1, domain/denominator/degree hypotheses in Lemma 3.1, and the explicit `n = 1, 2, 3` tuples in Section 3.2) are documented with compiling counterexamples in `ErrataCounterexamples.lean` and [Formalization Notes](#formalization-notes), and replaced by rigorous Riccati–Rolle bounds and verified lower-bound witnesses. Section 3.2's numerical phase-portrait plots (`Figs. 2–9`, omitted as image files in the arXiv source) lie outside the formal theorem scope; the analytical lower-bound assertions of Theorem 1.1 are fully proved.

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2503_09004.lean](Papers/arxiv_2503_09004/) | Top-level export module importing all 12 submodules |
| [System.lean](Papers/arxiv_2503_09004/System.lean) | Systems `(1.5)`–`(1.6)`, `sys15_equiv_sys16`, first integral `H`, integrating factor `μ`, orbital derivative |
| [PeriodAnnulus.lean](Papers/arxiv_2503_09004/PeriodAnnulus.lean) | Inner/outer endpoints `u(h)` and `1 / u(h)`, `h(u)`, quartic radicand, weighted polar parameterization `polarPoint` |
| [PeriodIntegrals.lean](Papers/arxiv_2503_09004/PeriodIntegrals.lean) | Contour integrals `I_{i, j}(h)`, Abelian integral `I(h)`, symmetry `I_{2-i, 1} = I_{i, 1}`, periodic integration by parts `(2.2)` |
| [Recurrence.lean](Papers/arxiv_2503_09004/Recurrence.lean) | Relations `(2.3)`–`(2.6)`, `(2.9)`–`(2.10)`, and Lemmas 2.1–2.3 |
| [EllipticEval.lean](Papers/arxiv_2503_09004/EllipticEval.lean) | Trigonometric reduction, `I_{0, 1} = I_{2, 1} = -4πh`, repaired Lemma 2.4 (`I_{1, 1}, I_{3, 1} > 0`), Landen monotonicity for `n ≤ 2` |
| [PicardFuchs.lean](Papers/arxiv_2503_09004/PicardFuchs.lean) | Real-analyticity, Picard–Fuchs ODEs, `ℝ[s]`/`ℝ[z]`-linear independence, repaired Lemma 3.1 on `(-1, 1) \ {0}`, `s`-derivative iteration |
| [ErrataCounterexamples.lean](Papers/arxiv_2503_09004/ErrataCounterexamples.lean) | Genuine-domain counterexamples to printed Lemma 2.4 formulas, Proposition 3.1, Lemma 3.1, and Section 3.2 tuples |
| [PoincareMap.lean](Papers/arxiv_2503_09004/PoincareMap.lean) | Weighted polar angular/energy ODE, planar-polar equivalence, local `C^∞` Picard flow |
| [Melnikov.lean](Papers/arxiv_2503_09004/Melnikov.lean) | Global smooth Poincaré map `poincareH`, Hadamard slope `melnikovSlope`, uniform `C^N` convergence `melnikovSlope (h, ε) → -I(h)` |
| [RiccatiZeros.lean](Papers/arxiv_2503_09004/RiccatiZeros.lean) | Proposition 2.1 in `u` and `s = u²`, Riccati–Rolle zero bound, `abelianIntegral_zeros_bound`, `n = 1, 2, 3` simple-zero witnesses |
| [PoincareBridge.lean](Papers/arxiv_2503_09004/PoincareBridge.lean) | Planar periodic-orbit / limit-cycle correspondence, multiplicity-counted Melnikov zero counting, limit-cycle bounds |
| [MainTheorem.lean](Papers/arxiv_2503_09004/MainTheorem.lean) | Headline Theorem 1.1 upper bounds and `n = 1, 2, 3` lower bounds |

## Formalization Notes

This note documents statement discrepancies identified in `main.tex` (Jihua Yang and Qipeng Zhang, *Bifurcation of limit cycles from a cubic reversible isochrone*, `arXiv:2503.09004`), together with compiling counterexamples on genuine carriers under all standing assumptions of the paper ([ErrataCounterexamples.lean](Papers/arxiv_2503_09004/ErrataCounterexamples.lean)) and repaired Lean 4 proofs under standard Lean axioms.

### 1. Lemma 2.4: Sign and Factor Discrepancies in $I_{1,1}(h)$ and $I_{3,1}(h)$

* **Location**: `main.tex`, Lemma 2.4, lines 222–223 (and intermediate lines 242, 246).
* **Printed statement**:
  * Line 222 prints
    $$I_{1,1}(h) = \frac{2}{\sqrt{8h+1-4\sqrt{4h^2+h}}} E(k) - \frac{16h+2}{\sqrt{8h+1+4\sqrt{4h^2+h}}} K(k).$$
    Comparing with $(2.14)$ at $h > 0$, one has $a = 1/u$, $b = u$, and $u^2 + u^{-2} = 16h + 2$, so $2a - ak^2 = a(1 + u^4) = (u^4 + 1)/u = (16h + 2)u$, yielding the exact identity $I_{1,1}(h) = ((u^4 + 1) K(k) - 2 E(k)) / u = (16h + 2) u K(k) - 2 u^{-1} E(k) > 0$, which is the exact negative of line 222 (`paperI11 h = -periodIntegral 1 1 h`).
  * Lines 223, 242, and 246 print
    $$I_{3,1}(h) = \frac{16h+2 - 8\sqrt{4h^2+h}\sqrt{8h+1-4\sqrt{4h^2+h}}}{3\sqrt{8h+1-4\sqrt{4h^2+h}}} K(k) - \frac{16h+2}{3\sqrt{8h+1-4\sqrt{4h^2+h}}} E(k),$$
    reflecting a missing factor of $b$ in line 242 ($-\frac{ak^2}{3b} J_0$ instead of $-\frac{ak^2}{3b^2} J_0$) together with sign inversions on $K(k)$ and $E(k)$. The exact identity for $h > 0$ is
    $$I_{3,1}(h) = \frac{-2u^4 K(k) + (u^4 + 1) E(k)}{3u^3} = \frac{-2(8h+1-4\sqrt{4h^2+h})^2 K(k) + 2(8h+1) E(k)}{3(8h+1-4\sqrt{4h^2+h})^{3/2}} > 0.$$
* **Counterexamples**:
  * `paperI11_eq_neg_periodIntegral`, `paperI11_neg_of_pos`, and `counterexample_paperI11` (`ErrataCounterexamples.lean`) prove `paperI11 h = -periodIntegral 1 1 h < 0 < periodIntegral 1 1 h` for all $h > 0$ and explicitly at $h = 1$.
  * `counterexample_paperI31` (`ErrataCounterexamples.lean`) evaluates both expressions at $h = 9/64$ ($u = 1/2$, two-step Landen modulus $1/9$) and proves `paperI31 (9/64) < periodIntegral 3 1 (9/64)`.
* **Repair**: `periodIntegral_one_one_eq`, `periodIntegral_one_one_eq_h_form`, `periodIntegral_one_one_pos`, `periodIntegral_three_one_eq`, `periodIntegral_three_one_eq_h_form`, and `periodIntegral_three_one_pos` in [EllipticEval.lean](Papers/arxiv_2503_09004/EllipticEval.lean).

### 2. Proposition 3.1: Counterexamples to the $n + m + 1$ Elliptic Zero Bound

* **Location**: `main.tex`, Proposition 3.1, lines 309–312 (and its application in lines 377–380).
* **Printed statement**: Claims that for real polynomials $\varphi(z), \psi(z)$ of degrees at most $n, m$, the linear combination
  $$\Phi(z) = \varphi(z) K(\sqrt{1 - z^4}) + \psi(z) E(\sqrt{1 - z^4})$$
  has at most $n + m + 1$ zeros in $(-1, 1)$, counted with multiplicity.
* **Counterexamples**:
  1. **Parity on $(-1, 1)$ at $(n, m) = (0, 0)$**: Since $z \mapsto K(\sqrt{1-z^4})$ and $z \mapsto E(\sqrt{1-z^4})$ are even functions on $(-1, 1)$, setting $c_0 = -K(\sqrt{15}/4) / E(\sqrt{15}/4)$ yields $\Phi_0(z) = K(\sqrt{1-z^4}) + c_0 E(\sqrt{1-z^4})$ of degree $(0, 0)$ that is not identically zero on $(-1, 1)$ yet vanishes at both $z = -1/2$ and $z = 1/2$ (two distinct zeros, exceeding $0 + 0 + 1 = 1$; `counterexample_prop31_symm` in `ErrataCounterexamples.lean`).
  2. **Failure on $(0, 1)$ at $(n, m) = (1, 1)$**: Even after restricting from $(-1, 1)$ to $(0, 1)$, the degree-$(1, 1)$ combination
     $$\Phi_1(z) = \left(-\frac{64}{500} - \frac{141}{500} z\right) K(\sqrt{1 - z^4}) + \left(1 - \frac{296}{500} z\right) E(\sqrt{1 - z^4})$$
     strictly changes sign across $z \in \{\frac{1}{100}, \frac{1}{5}, \frac{3}{5}, \frac{9}{10}, \frac{99}{100}\}$ and hence possesses at least $4$ distinct zeros in $(0, 1)$, exceeding $1 + 1 + 1 = 3$ (`counterexample_prop31_one_one` in `ErrataCounterexamples.lean`).
* **Repair**: Passing to $s = z^2 \in (0, 1)$ and eliminating $K(\sqrt{1-s^2})$ and $E(\sqrt{1-s^2})$ via a Riccati ODE and Rolle's theorem (`riccati_elliptic_zero_bound` in [RiccatiZeros.lean](Papers/arxiv_2503_09004/RiccatiZeros.lean)) yields a multiplicity-counted zero bound of $q + 1 + \max(2p,\, 2q + 2,\, p + q + 2)$ on $(0, 1)$ for polynomial degrees $p, q$ in $s$. Combining this with the parity-reduced `s`-representation `proposition_2_1_s` and closing the $n = 1, 2$ cases omitted in `main.tex:382` via Landen monotonicity (`abelianIntegral_le_two_zeros_le_one` in [EllipticEval.lean](Papers/arxiv_2503_09004/EllipticEval.lean)) proves the sharp Abelian-integral zero bound $\le 10n + 5$ for all $n \ge 1$ (`abelianIntegral_zeros_bound`, implying Theorem 1.1's $\le 22n + 6$ bound).

### 3. Lemma 3.1: Domain Singularity, Variable Typo, and Degree Bounds

* **Location**: `main.tex`, Lemma 3.1, lines 349–353.
* **Printed statement**: States $\Psi(z) = P_m(z) K(k) + Q_n(z) E(k)$ ($k^2 = 1 - z^4$) on $z \in (-1, 1)$ and writes
  $$\Psi^{(l)}(z) = \frac{1}{u^l (1 - u^4)^l}\bigl(P_{m + 4l}(z) K(k) + Q_{n + 4l}(z) E(k)\bigr)$$
  with polynomials of degrees $m + 4l$ and $n + 4l$.
* **Discrepancies**:
  1. $K(\sqrt{1 - z^4})$ has a logarithmic singularity at $z = 0$ (`tendsto_KOfZ_nhdsGT_zero` in [PicardFuchs.lean](Papers/arxiv_2503_09004/PicardFuchs.lean), disproved for continuity at `0` on `(P, Q) = (1, 1)` by `counterexample_lemma31_singularity`), so $\Psi$ is not differentiable across $(-1, 1)$; the regular domain is $(-1, 1) \setminus \{0\}$.
  2. The denominator writes $u^l (1 - u^4)^l$ rather than $z^l (1 - z^4)^l$.
  3. The numerator polynomials do not satisfy the bounds $m + 4l$ and $n + 4l$ for arbitrary $(m, n)$ (disproved for $(P, Q) = (1, X^5)$ and $(X^5, 1)$ at $l = 1$ in `counterexample_lemma31_unbalanced`), nor exact degree equality even when balanced with nonzero polynomials (disproved for $(1 - X^4, 1)$ at $l = 1$ in `counterexample_lemma31_exact_degree`, where cancellation yields $Q_1 = -2$ of degree $0 \ne 0 + 4$); valid upper bounds are $\le m + 4l$ and $\le n + 4l$ under $n \le m \le n + 4$, or $\le \max(m, n) + 4l$ in general.
* **Repair**: Formalized on $(-1, 1) \setminus \{0\}$ (`∀ z ∈ Ioo (-1) 1, z ≠ 0 → ...`) with corrected denominator and upper degree bounds in `lemma_3_1_balanced` and `lemma_3_1_general` ([PicardFuchs.lean](Papers/arxiv_2503_09004/PicardFuchs.lean)).

### 4. Section 3.2: Printed Coefficient Tuples for $n = 1, 2, 3$

* **Location**: `main.tex`, Section 3.2, lines 391–427 (`(3.5)`–`(3.7)`).
* **Printed statement**: Supplies explicit tuples `a_paper3` (line 393–396 and 404–405), `a_paper2` (line 412), and `a_paper1` (line 425), claiming zeros of $I(u)$ at $u = 1/3$ ($h = 4/9$), $u = 1/2$, and $u = \sqrt{5}/5$, respectively (also omitting $\varepsilon$ in the display systems `(3.5)`–`(3.7)` while assuming $0 < |\varepsilon| \ll 1$ in the surrounding prose).
* **Counterexamples**: Propagating the Lemma 2.4 discrepancies invalidates those tuples for the actual Abelian integral `(1.8)`:
  * `counterexample_sec32_n1` proves `abelianIntegral a_paper1 1 h > 0` for every $h > 0$ (no positive zeros).
  * `counterexample_sec32_n2` proves `abelianIntegral a_paper2 2 h < 0` for every $h > 0$ (no positive zeros).
  * `counterexample_sec32_n3` proves `abelianIntegral a_paper3 3 (4 / 9) < 0` (not a root at $u = 1/3$).
* **Repair**: Verified degree-$n$ coefficient sequences (`a n ≠ 0`) with genuine simple positive zeros ($1$ simple zero for $n = 1, 2$ and $2$ simple zeros for $n = 3$) are constructed in `witness_n1_simple_zero`, `witness_n2_simple_zero`, and `witness_n3_two_simple_zeros` ([RiccatiZeros.lean](Papers/arxiv_2503_09004/RiccatiZeros.lean)) and lifted to genuine limit cycles in `theorem_1_1_lower_bound_n1`, `theorem_1_1_lower_bound_n2`, and `theorem_1_1_lower_bound_n3` ([MainTheorem.lean](Papers/arxiv_2503_09004/MainTheorem.lean)).
