# The Tribonacci Constant and Finite Automata (`arXiv:2510.10834v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical content of:

- **Author**: Jeffrey Shallit
- **Title**: *The Tribonacci constant and finite automata*
- **arXiv**: `arXiv:2510.10834v2` (https://arxiv.org/abs/2510.10834)

All definitions, lemmas, propositions, and theorems in the paper are formalized without `sorry` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Tribonacci constant and finite automata*
- **Author(s)**: Jeffrey Shallit
- **Copyright**: Copyright © 2025 Jeffrey Shallit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10834 (`arXiv:2510.10834v2`); arXiv cs.FL (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

Every section of `arXiv:2510.10834v2` is formalized inside `namespace Papers.arxiv_2510_10834` on canonical shared carriers (`Nat.trib`, `List.tribVal`, `List.No111`, `List.IsTribRep`, `Nat.tribRep`, `Nat.tribShift`, `Real.tribonacciConstant`, `Complex.tribonacciConj`, `beattySeq`, `Beatty.natSeq`, `List.characteristicSturmian`, `List.tribWord`, `List.tribWordDFAO`, `List.tribZeroPos`, `Nat.tribShiftDFA`, `DFA`, `NFA`, `TauCeti.DFAO`, `Language`, `Language.IsRegular`, `Language.NerodeCongruence`, `Language.NerodeQuotient`, `Real.isEquidistributedModOne_nat_mul_add_iff`, `FirstOrder.Language`, `FirstOrder.Language.Structure`, `FirstOrder.Language.BoundedFormula`, `Set.Definable`, `Set.TermDefinable₁`, `Complex`, `Int.floor`, `Int.fract`, `Nat.fib`, `Real.goldenRatio`):

1. **Section 2 — The Tribonacci numbers (`Papers/arxiv_2510_10834/Tribonacci.lean`)**:
   - The Tribonacci sequence $T_0 = 0, T_1 = 1, T_2 = 1, T_{n+3} = T_{n+2} + T_{n+1} + T_n$ (`tribonacci`, bridging to `Nat.trib`), positivity, and strict monotonicity for $n \ge 2$ (`tribonacci_strictMonoOn`).
   - The Tribonacci constant $\psi = 1.839286755\cdots \in (1, 2)$ (`psi`, bridging to `Real.tribonacciConstant`) as the unique real root of $X^3 - X^2 - X - 1$ (`real_root_tribPoly_iff`), $\mathbb{Z}$-linear independence of $\{1, \psi, \psi^2\}$ (`int_quad_psi_eq_zero`), and irrationality (`irrational_psi`).
   - The complex conjugate zeros $\alpha, \beta$ (`alpha`, `beta`, bridging to `Complex.tribonacciConj`) with $\|\alpha\| = \|\beta\| < 3/4 < 1$, Binet coefficients $c_1, c_2, c_3$, Spickerman's Binet formula $T_n = c_1 \psi^n + c_2 \alpha^n + c_3 \beta^n$ (`tribonacci_binet`, `tribonacci_binet_real`), and $T_n = c_1 \psi^n + o(1)$ (`tendsto_tribonacci_sub_c1_psi_pow`).

2. **Section 3 — Tribonacci representations & automata (`Papers/arxiv_2510_10834/Representation.lean`, `Papers/arxiv_2510_10834/TribonacciAutomata.lean`)**:
   - Carlitz–Scoville–Hoggatt Tribonacci representation (`evalTribWord`, `IsTribValid`, `IsCanonicalTribWord`, `tribWord`, bridging to `List.tribVal`, `List.No111`, `List.IsTribRep`, and `Nat.tribRep`), proving uniqueness (`eq_tribWord_of_isCanonicalTribWord`), $\mathrm{tribWord}(T_{i+2}) = 1 0^i$ (`tribWord_tribonacci`), the smallest-Tribonacci-summand valuation $V'(n)$ (`tribValuation`, `tribValuation_eq_tribonacci_trailingZeros`, `tribValuation_is_least_summand`), and the $4$-state validity DFAs (`tribValidDFA`, `tribTupleValidDFA`).
   - Parallel $k$-track languages (`tribTupleLanguage`, `minimalTribTupleLanguage`), Tribonacci-recognizable relations (`IsTribonacciRecognizable`), Tribonacci-synchronized functions (`IsTribonacciSynchronized`), and Tribonacci-automatic sequences (`IsTribonacciAutomatic`, via `TauCeti.DFAO`), MSB-first existential projection (`projectLastMSB`), Boolean closure properties, arbitrary-universe `Finite` and valid-input-only DFA equivalences (`isTribonacciRecognizable_iff_exists_dfa_agree_on_valid`, `not_isTribonacciAutomatic_of_finite`), and leading-zero convention equivalence theorems (`isTribonacciRecognizable_iff_minimalParallel`, `isTribonacciSynchronized_iff_minimalParallel`, `isTribonacciAutomatic_iff_all_valid`).

3. **Section 4 — Sequences, Binet residual, Galois irrationality, Kronecker density & addition automaton (`Papers/arxiv_2510_10834/BinetResidual.lean`, `Papers/arxiv_2510_10834/KroneckerSign.lean`, `Papers/arxiv_2510_10834/AtomicAutomata.lean`, `Papers/arxiv_2510_10834/AdditionAutomaton.lean`)**:
   - The Beatty/Sturmian sequences $a(n) = \lfloor \psi n \rfloor$ (`aSeq`, `aNatSeq`, bridging to `beattySeq psi` and `Beatty.natSeq psi`), $b(n) = \lfloor (\psi - 1)(n + 2) \rfloor - \lfloor (\psi - 1)(n + 1) \rfloor$ (`bSeq`, `bNatSeq`, bridging to `List.characteristicSturmian (psi - 1)`), and $c(n) = \lfloor \psi(n + 1) \rfloor - \lfloor \psi n \rfloor$ (`cSeq`, `cNatSeq`), with $c(n + 1) = b(n) + 1$ (`cSeq_add_one_eq_bSeq_add_one`), $c(n) = 1 \iff \{\psi n\} < 2 - \psi$ (`cSeq_eq_one_iff_fract_lt`), and the sharp repair (`bSeq_eq_one_iff_exists_aNatSeq`) + counterexample (`erratum_bSeq_formula_false`) for `trib2.tex:182`.
   - Exact Binet residual $\psi T_n - T_{n+1} = 2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n)$ (`tribResidual`, `psi_mul_tribonacci_sub_succ`, `tribResidual_ne_zero_all`), the tail bound $|2 \mathrm{Re}(c_2(\psi - \alpha)\alpha^n)| < 2 - \psi$ for $n \ge 5$ (`abs_tribResidual_lt_two_sub_psi`), and the sign characterization $c(T_n) = 1 \iff \mathrm{tribResidual}(n) > 0$ (`cSeq_tribonacci_eq_one_iff`).
   - The degree-$12$ polynomial $X^{12} + 4 X^{10} + 11 X^8 + 12 X^6 + 11 X^4 + 4 X^2 + 1 = 0$ satisfied by $\alpha / \|\alpha\|$ (`alphaUnit_poly_twelve`), non-cyclotomicity (`alphaUnit_pow_ne_one`), $\mathbb{Q}$-linear independence of $\zeta = \arg \alpha$ and $2\pi$ (`irrational_zetaAngle_div_two_pi`, `rat_linear_independent_zetaAngle_two_pi`), phase criterion via `phaseAngle` (`cSeq_tribonacci_eq_one_iff_phaseAngle`), 1D Kronecker density (`kronecker_fract_mem_Ioo`, via `Real.isEquidistributedModOne_nat_mul_add_iff`), repaired Case 1 / Case 2 sign alternation (`infinite_cSeq_tribonacci_ne_add`, `exists_cSeq_tribonacci_ne`), and Case 1 / Case 2 counterexamples (`erratum_case1_literal_false`, `erratum_case1_gamma_interval_false`, `erratum_case2_literal_false`, `erratum_case2_gamma_interval_false`).
   - Explicit finite-state DFAs for equality, constants $0, 1$, smallest summand $V'(n)$, and Tribonacci addition (`tribEqDFA`, `tribZeroDFA`, `tribOneDFA`, `tribVpDFA`, `tribAddDFA` via Pisot carry bounds `carryLpsi` / `carryLalpha`), plus the shift and Büchi reductions (`IsTribonacciAutomatic.isTribonacciAutomatic_cSeq_of_bSeq`, `IsTribonacciSynchronized.isTribonacciAutomatic_bSeq`).

4. **Sections 4–5 — First-order Tribonacci arithmetic and Main Theorems 1 & 2 (`Papers/arxiv_2510_10834/LogicImplications.lean`, `Papers/arxiv_2510_10834/MainTheorem.lean`)**:
   - First-order language `tribLogicLang` and parameterized structures `tribLogicStructureWithZero c` ($V'(0) = c \in \mathbb{N}$, with standard `tribLogicStructure` at $c = 0$), plus an effective proof of the Büchi–Bruyère theorem for $\langle \mathbb{N}, +, V'_c(n) \rangle$ (`isTribonacciRecognizable_realize_boundedFormula_withZero`, `isTribonacciRecognizable_of_definable_withZero`).
   - Myhill–Nerode distinguishability of $1 0^i$ by $0^k$ (`not_nerodeCongruence_cSeqOneLanguage_tribPowerWord`, `injective_eval_tribPowerWord_of_computes_cSeq`) and non-automaticity of $c(n)$ (`not_isTribonacciAutomatic_cSeq`).
   - **Theorem 1**: $(a(n))_{n \ge 0}$ is not Tribonacci-synchronized and $(b(n))_{n \ge 0}$ (equivalently the Sturmian characteristic word `List.characteristicSturmian (psi - 1)`) is not Tribonacci-automatic (`not_isTribonacciSynchronized_aNatSeq`, `not_isTribonacciSynchronized_beattyNatSeq`, `not_isRegular_minimalTribTupleLanguage_aNatSeq`, `not_exists_dfa_agree_on_valid_aNatSeq`, `not_isTribonacciAutomatic_bSeq`, `not_isTribonacciAutomatic_characteristicSturmian`, `not_isTribonacciAutomatic_bSeq_all_valid`, `not_exists_finite_dfao_bSeq`, `main_theorem_one`).
   - **Theorem 2**: $n \mapsto \lfloor \psi n \rfloor$ is not expressible in the first-order theory of $\langle \mathbb{N}, +, V'(n) \rangle$, for every convention $V'(0) = c \in \mathbb{N}$ (`not_exists_boundedFormula_aNatSeq_withZero`, `not_definable_aNatSeq_graph_withZero`, `main_theorem_two_withZero`, `main_theorem_two`).

5. **Section 6 — Final words (`Papers/arxiv_2510_10834/FinalWords.lean`)**:
   - Partition, infinitude, and concrete witnesses of OEIS A352719 / A352748 (`oeisA352719_disjoint_oeisA352748`, `oeisA352719_union_oeisA352748`, `oeisA352719_infinite`, `oeisA352748_infinite`).
   - Period-$2$ periodicity of $F_{n+1} - \varphi F_n$ (`fib_sign_periodic`), non-periodicity of $T_{n+1} - \psi T_n$ (`not_eventually_periodic_tribonacci_sign`), and counterexample for the $\varphi$ typo on `trib2.tex:317` (`erratum_trib_sub_goldenRatio_pos`).
   - Tribonacci-automaticity of ${\bf TR}$ (`isTribonacciAutomatic_tribWord`), Tribonacci synchronization of `Nat.tribShift` and the $0$-position sequence $A_n = \mathrm{List.tribZeroPos}\, n$ of ${\bf TR} = 0102010\cdots$ (`isTribonacciSynchronized_tribZeroPos`), and a self-contained proof of the Dekking–Shallit–Sloane approximation $\lfloor \psi n \rfloor - 1 \le A_n \le \lfloor \psi n \rfloor + 1$ (`dekking_shallit_sloane_bounds`, `dekking_shallit_sloane_bounds_beatty`).

## Formalization Notes

Three minor typographical or interval-offset discrepancies in `trib2.tex` (`arXiv:2510.10834v2`) are resolved cleanly in the formalization without affecting any main theorem (each accompanied by a counterexample and sharp repair proved under standard Lean axioms):

1. **Section 4 (`trib2.tex:182`, `arXiv:2510.10834v2`) — Swapped variables in the first-order reduction for $b(n)$**:
   - *Printed statement*: The first-order formula written for $b(n) = 1$ (using the synchronized relation $A(n, x) \iff x = a(n) = \lfloor \psi n \rfloor$) is $\exists y, z\, (A(n+2, y) \wedge A(n+1, z) \wedge z = y + 2)$.
   - *Note & counterexample*: Since $a(n+2) - a(n+1) = c(n+1) \in \{1, 2\}$, we always have $a(n+2) \ge a(n+1) + 1$, so $z = y + 2$ ($a(n+1) = a(n+2) + 2$) is unsatisfiable for every $n \in \mathbb{N}$ (`Papers.arxiv_2510_10834.erratum_bSeq_formula_false`, with concrete $n = 0$ witness `Papers.arxiv_2510_10834.erratum_bSeq_formula_counterexample_zero`, where $b(0) = 1$, $a(2) = 3$, and $a(1) = 1$).
   - *Repair*: Since $b(n) = a(n+2) - a(n+1) - 1$, $b(n) = 1$ holds if and only if $y = z + 2$ (`Papers.arxiv_2510_10834.bSeq_eq_one_iff_exists_aNatSeq`), yielding the Section 4 reduction `Papers.arxiv_2510_10834.IsTribonacciSynchronized.isTribonacciAutomatic_bSeq`.

2. **Section 4 (`trib2.tex:243–256`, `arXiv:2510.10834v2`) — Case 1 and Case 2 Kronecker target intervals**:
   - *Printed statement*: In Case 1 ($0 < \delta < \pi$ where $\delta = \zeta d \bmod 2\pi$ and $\tau = \pi - \delta$), lines 243–248 state that $m \zeta \bmod 2\pi \in (\pi/2 - \tau, \pi/2)$ implies $c(T_m) = 1$ and $c(T_{m+d}) = 2$. In Case 2 ($\pi < \delta < 2\pi$ and $\tau = 2\pi - \delta$), lines 252–256 state that $m \zeta \bmod 2\pi \in (3\pi/2 - \tau, 3\pi/2)$ implies $c(T_m) = 2$ and $c(T_{m+d}) = 1$.
   - *Note & counterexamples*: Both cases write $m \zeta \bmod 2\pi$ in place of the shifted phase $v(m) = (\gamma + m\zeta) \bmod 2\pi$ (omitting $\gamma = \arg(c_2(\psi - \alpha)) \in (\pi/2, \pi)$), and even when $\gamma$ is restored in $v(m)$, the stated interval bounds using $\tau$ can yield the opposite values:
     - Case 1 literal without $\gamma$ (`Papers.arxiv_2510_10834.erratum_case1_literal_false`): there exists $d \ge 1$ with $0 < \delta < \pi$ and infinitely many $m \ge 5$ satisfying $m\zeta \bmod 2\pi \in (\pi/2 - \tau, \pi/2)$ yet $c(T_m) = 2 \ne 1$.
     - Case 1 with $\gamma$ restored (`Papers.arxiv_2510_10834.erratum_case1_gamma_interval_false`): there exists $d \ge 1$ with $0 < \delta < \pi/2$ ($\tau = \pi - \delta > \pi/2$) and infinitely many $m \ge 5$ satisfying $v(m) \in (\pi/2 - \tau, \pi/2)$ yet $c(T_{m+d}) = 1 \ne 2$.
     - Case 2 literal without $\gamma$ (`Papers.arxiv_2510_10834.erratum_case2_literal_false`): for $d = 1$ ($\delta \in (\pi, 2\pi)$), there exist infinitely many $m \ge 5$ with $m\zeta \bmod 2\pi \in (3\pi/2 - \tau, 3\pi/2)$ yet $c(T_m) = 1 \ne 2$.
     - Case 2 with $\gamma$ restored (`Papers.arxiv_2510_10834.erratum_case2_gamma_interval_false`): for $d = 1$, there exist infinitely many $m \ge 5$ with $v(m) \in (3\pi/2 - \tau, 3\pi/2)$ yet $c(T_{m+1}) = 2 \ne 1$.
   - *Repair*: Choosing the shifted fractional-phase intervals $(\max(0, 1/4 - \delta/(2\pi)), 1/4)$ in Case 1 (`Papers.arxiv_2510_10834.exists_cSeq_tribonacci_one_two_of_case1`) and $(\max(1/4, 1 - \delta/(2\pi)), 5/4 - \delta/(2\pi))$ in Case 2 (`Papers.arxiv_2510_10834.exists_cSeq_tribonacci_two_one_of_case2`) yields infinitely many $m \ge 5$ with $c(T_m) \ne c(T_{m+d})$ for every $d \ge 1$ (`Papers.arxiv_2510_10834.infinite_cSeq_tribonacci_ne_add`).

3. **Section 6 (`trib2.tex:317`, `arXiv:2510.10834v2`) — Golden ratio $\varphi$ printed for $\psi$**:
   - *Printed statement*: Line 317 writes that "the sign of $T_{n+1} - \varphi T_n$ is not periodic".
   - *Note & counterexample*: With $\varphi = (1 + \sqrt{5})/2 < 7/4 < \psi$, $T_{n+1} - \varphi T_n > 0$ holds for every $n \ge 2$ (`Papers.arxiv_2510_10834.erratum_trib_sub_goldenRatio_pos`), so the sign of $T_{n+1} - \varphi T_n$ is eventually constant of period $1$ (`Papers.arxiv_2510_10834.erratum_trib_sub_goldenRatio_eventually_periodic`).
   - *Repair*: For the Tribonacci constant $\psi$, the sign of $T_{n+1} - \psi T_n$ is not eventually periodic for any period $d \ge 1$ (`Papers.arxiv_2510_10834.not_eventually_periodic_tribonacci_sign`, `Papers.arxiv_2510_10834.not_periodic_tribonacci_sign`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2510.10834v2`) | Lean 4 Module(s) |
| :--- | :--- |
| Section 1: Introduction | `Papers/arxiv_2510_10834/MainTheorem.lean` |
| Section 2: The Tribonacci numbers | `Papers/arxiv_2510_10834/Tribonacci.lean` |
| Section 3: Tribonacci automata | `Papers/arxiv_2510_10834/Representation.lean`, `Papers/arxiv_2510_10834/TribonacciAutomata.lean` |
| Section 4: The main theorem (Theorem 1) | `Papers/arxiv_2510_10834/BinetResidual.lean`, `Papers/arxiv_2510_10834/KroneckerSign.lean`, `Papers/arxiv_2510_10834/AtomicAutomata.lean`, `Papers/arxiv_2510_10834/AdditionAutomaton.lean`, `Papers/arxiv_2510_10834/MainTheorem.lean` |
| Section 5: Implications for logic (Theorem 2) | `Papers/arxiv_2510_10834/AtomicAutomata.lean`, `Papers/arxiv_2510_10834/AdditionAutomaton.lean`, `Papers/arxiv_2510_10834/LogicImplications.lean`, `Papers/arxiv_2510_10834/MainTheorem.lean` |
| Section 6: Final words | `Papers/arxiv_2510_10834/FinalWords.lean` |
| Umbrella module | `Papers/arxiv_2510_10834.lean` |
