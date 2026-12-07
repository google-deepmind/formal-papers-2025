# Homogeneous Rota--Baxter Operators of Weight 0 on $B(q)$ (`arXiv:2512.12093v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Mohsen Ben Abdallah and Marwa Ennaceur, *"Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$"*, `arXiv:2512.12093v1`.

> **Important Status Notice**: A mathematical and formal audit shows that the headline classification theorems, structural claims, functional-equation correspondences, and cohomological hypothesis in `arXiv:2512.12093v1` do not hold as stated on well-posed mathematical definitions. Accordingly, this formalization (see [Formalization Notes](#formalization-notes)):
> 1. Formalizes all sound definitions, canonical algebraic carriers, sound partial classifications, and sound edge cases in `Papers/arxiv_2512_12093/*.lean` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s;
> 2. Commits explicit, `sorry`-free, standard-Lean-axioms disproofs (`Papers.arxiv_2512_12093.*`) under all standing and local paper hypotheses for every refuted claim, together with standing-hypothesis non-vacuity theorems (`blockWitt_nonvacuous`, `exists_nontrivial_homogeneous_rb_of_degree`); and
> 3. **Omits** conditional proofs of broken downstream headline theorems (Theorem 2.1(1a), (2), Corollary 2.2, Proposition 4.1(1), Proposition 4.4, Theorem 4.5, Theorem 4.6, Theorem 5.1(1a), (2), Proposition A.1, Corollary A.2(1), (3), and Section A.3).

## Source & Attribution

- **Title**: *Homogeneous Rota--Baxter Operators of Weight~0 on $B(q)$*
- **Author(s)**: Mohsen Ben Abdallah, Marwa Ennaceur
- **Copyright**: Copyright © 2025 Mohsen Ben Abdallah, Marwa Ennaceur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.12093 (`arXiv:2512.12093v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Papers/arxiv_2512_12093.lean](Papers/arxiv_2512_12093/) — root export importing all six submodules.
- [Defs.lean](Papers/arxiv_2512_12093/Defs.lean) — `BlockWitt R q` ($\mathbb{Z}^2 \to_0 R$), basis `L(m, i)`, `DirectSum.Decomposition` grading, `LieRing` and `LieAlgebra R` structure, `L(0, 0)` adjoint formulas, `blockWitt_nonvacuous`, and disproof of `main.tex:230`.
- [HomogeneousOperators.lean](Papers/arxiv_2512_12093/HomogeneousOperators.lean) — `IsHomogeneousOfDegree`, `homOp`, `vertLineOp`, `lineOp`, exact equations (`IsShiftedRBEq`, `IsLineRBEq`), `LinearMap.IsCYBE` / `LieModule.IsKupershmidtOOperator` bridges on `homOp`, literal source equations (`IsPaperRBEq`, `IsPaperNonresEq`), and `exists_nontrivial_homogeneous_rb_of_degree`.
- [AbstractFramework.lean](Papers/arxiv_2512_12093/AbstractFramework.lean) — `affineBlockBracket`, `genBlockBracket`, `α = β` Lie characterization, `Cor. 2.3` basis Lie isomorphism `blockWittLieEquivOfBasis`, bidirectional separation of `IsPaperRBEq` from `IsLieRotaBaxterOp 0`, and refutations of Eq. (3) and Eqs. (1), (5).
- [NonResonant.lean](Papers/arxiv_2512_12093/NonResonant.lean) — sound `k = 0, q ≠ k'` classification on `BlockWitt` and abstract generalized Block-type Lie algebras (`abstract_nonresonant_k_zero_iff`), unconditional inadmissibility of `g(i) = i`, general non-constant polynomials (`deg ≥ 1`), and exponentials (`b^i`, including the `b = 1` exception on `IsPaperNonresEq`), plus refutations of `Prop. 4.1(1)`, `Thm. 5.1(1a)`, `Thm. 2.1(1a)`, `Rem. 4.3`, `Tab. 1`, and `Rem. 5.3`.
- [Resonant.lean](Papers/arxiv_2512_12093/Resonant.lean) — sound `k = 0` and horizontal-line `i = -2k'` resonant families, and refutations of critical-line sufficiency (`Prop. 4.4`, `Rem. 5.2(1)`, `Tab. 1` for constants, exponentials, and non-constant polynomials when `k ≠ 0`), no-two-line superposition (`Thm. 4.5`), and single-line rigidity (`Thm. 4.6`, `Thm. 5.1(2)`, `Thm. 2.1(2)`).
- [DerivedAndCohomology.lean](Papers/arxiv_2512_12093/DerivedAndCohomology.lean) — `LeftPreLieAlgebra` bridge via `RotaBaxter.LieRotaBaxterPreLie`, `Cor. A.2(2)` support vanishing, refutations of `Prop. A.1` and `Cor. A.2`, explicit outer derivation `degreeDeriv₂`, and refutation of $H^1(B(q), B(q)) = 0$ for all `q : ℂ`.

## Formalized Sound Results & Scope

All sound constructions, classifications, and edge cases in the paper are formalized cleanly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):
- Canonical `BlockWitt R q` carrier, `ℤ × ℤ`-grading (`DirectSum.Decomposition`), `LieRing`/`LieAlgebra R`, `L(0, 0)` adjoint formulas, and `blockWitt_nonvacuous`.
- Exact shifted characterization `BlockWitt.isLieRotaBaxterOp_zero_homOp_iff` (`IsShiftedRBEq`) and critical-line characterization `BlockWitt.isLieRotaBaxterOp_zero_lineOp_iff` (`IsLineRBEq`) alongside `isCYBE_homOp_iff`, `isKupershmidtOOperator_homOp_iff`, and `exists_nontrivial_homogeneous_rb_of_degree`.
- Sound `α = β = q` Lie specialization `blockWittLieEquivOfBasis` (`Cor. 2.3`).
- Complete sound classification for `k = 0, q ≠ k'` (`isLieRotaBaxterOp_zero_k_zero_iff`, `isPaperRBEq_k_zero_iff`, `abstract_nonresonant_k_zero_iff`), unconditional refutation of `g(i) = i` (`not_isPaperNonresEq_id`, `not_isLineRBEq_id`, `not_isLieRotaBaxterOp_zero_lineOp_id`, repairing the loophole in `Ex. 4.2`), general non-constant polynomials (`not_isPaperNonresEq_poly`, `not_isLineRBEq_poly`, `not_isLieRotaBaxterOp_zero_lineOp_poly`), and exponentials (`not_isPaperNonresEq_zpow` for `b ≠ 0, 1`, `not_isLineRBEq_zpow` and `not_isLieRotaBaxterOp_zero_lineOp_zpow` for all `b ≠ 0`).
- Complete sound resonant families (`lineOp_zero_resonant_isLieRotaBaxterOp`, `horizLineOp_resonant_isLieRotaBaxterOp` along `i = -2k'`) and `Rem. 5.2` correction (`forall_lineOp_isLieRotaBaxterOp_iff`).
- Genuine `LeftPreLieAlgebra` structure via `RotaBaxter.LieRotaBaxterPreLie`, critical-line bracket `lie_lineOp_L_L`, and sound support-vanishing statement `Cor. A.2(2)` (`paperDeformTerm_eq_zero_of_ne`).

## Formalization Notes

Compiled source checked: `main.tex` (`arXiv:2512.12093v1`).

Each entry below records a mathematical discrepancy or literal statement admitting a counterexample in the compiled text, together with a Lean-verified counterexample on canonical carriers (`BlockWitt`), the sound repair or exact characterization proved in `Papers/arxiv_2512_12093/`, and any strictly dependent downstream results not formalized.

1. **Generalized Block-type brackets are not Lie brackets when $\alpha \neq \beta$**
   (Section 2.1, Eq. (3), `main.tex:94-106`, `arXiv:2512.12093v1`):
   - *Printed statement*: $[x_{m,i}, x_{n,j}] = (n(i+\alpha) - m(j+\beta)) x_{m+n,i+j}$ defines a Lie bracket for fixed $\alpha, \beta \in \mathbb{C}$, including non-symmetric deformations such as $a_i = 2i+q, b_j = j+q$.
   - *Counterexample*: At $(m,i) = (n,j) = (1,0)$, $[x_{1,0}, x_{1,0}] = (\alpha - \beta) x_{2,0} \neq 0$ whenever $\alpha \neq \beta$; for $a_i = 2i+q, b_j = j+q$, $[x_{1,1}, x_{1,1}] = x_{2,2} \neq 0$.
   - *Formal verification*: `Papers.arxiv_2512_12093.isAlternating_genBlockBracket_iff`, `Papers.arxiv_2512_12093.isLieBracket_genBlockBracket_iff`, `Papers.arxiv_2512_12093.not_alternating_genBlockBracket_of_ne`, `Papers.arxiv_2512_12093.not_alternating_affineBlockBracket_twoMul`, `Papers.arxiv_2512_12093.eq_of_lie_basis_genBlockBracket` (`AbstractFramework.lean`).
   - *Downstream results not formalized*: Theorem 2.1(1a) and (2) (the sound `α = β = q` reduction `blockWittLieEquivOfBasis` and `k = 0` case `abstract_nonresonant_k_zero_iff` are formalized).

2. **Sign and index errors in the Rota--Baxter functional equations Eq. (4) and Eq. (7)**
   (Section 2.1, `main.tex:116-123`; Section 3, `main.tex:214-224`, `arXiv:2512.12093v1`):
   - *Printed equations*: Homogeneous weight-zero Lie Rota--Baxter operators of degree `(k, k')` are equated with `IsPaperRBEq q k k' f`, where the left-hand side uses unshifted indices $n(i+q) - m(j+q)$ instead of $(n+k)(i+k'+q) - (m+k)(j+k'+q)$ coming from $[L(m+k, i+k'), L(n+k, j+k')]$, and the right-hand side subtracts the second term (`- f(n, j) (...)`) instead of adding it (`+ f(n, j) (...)`).
   - *Counterexamples*: Neither equation is equivalent to the weight-zero Lie Rota--Baxter identity:
     - Over $\mathbb{C}$ ($q = 1/2, k = 1, k' = 0$), $g(i) = 1/(i + 1/2)$ gives a genuine weight-zero Lie Rota--Baxter operator `lineOp 1 0 g`, yet fails `IsPaperRBEq` at $(-1, 2, -1, 0)$ (`Papers.arxiv_2512_12093.isLieRotaBaxterOp_zero_and_not_isPaperRBEq_witness`).
     - Over `ZMod 2` ($q = 1, k = 1, k' = 0$), `1_{(-1,0), (1,1)}` satisfies `IsPaperRBEq` identically, yet fails `IsLieRotaBaxterOp 0` at $(-1, 0, 1, 1)$ (`Papers.arxiv_2512_12093.isPaperRBEq_and_not_isLieRotaBaxterOp_zero_zmod2_witness`).
   - *Repair*: Exact characterization `BlockWitt.IsShiftedRBEq` (`isLieRotaBaxterOp_zero_homOp_iff` in `HomogeneousOperators.lean`).
   - *Downstream results not formalized*: broken `k ≠ 0` derivations of Proposition 4.1(1), Proposition 4.4, Theorem 5.1(1a), (2), and Theorem 2.1(1a), (2).

3. **Adjoint formula for $L(0, 0)$** (Section 3, `main.tex:230`, `arXiv:2512.12093v1`):
   - *Printed formula*: $[L(m, i), L(0, 0)] = -m(i + q) L(m, i)$.
   - *True formula*: $[L(m, i), L(0, 0)] = -m q\, L(m, i)$ (`BlockWitt.lie_L_zero_zero`).
   - *Counterexample*: At $q = 0, m = 1, i = 1$, $[L(1, 1), L(0, 0)] = 0 \neq -L(1, 1)$ (`Papers.arxiv_2512_12093.BlockWitt.not_lie_L_zero_zero_paper_formula` in `Defs.lean`).
   - *Downstream scope*: No sound downstream results are omitted for this item; the corrected identity `BlockWitt.lie_L_zero_zero` is formalized in full.

4. **Failure of the universal algebraic constraint `(q - k')(m + k) f(m, i)^2 = 0`**
   (Section 1, Eq. (1), `main.tex:63`; Section 2.1, Eq. (5), `main.tex:128`, `arXiv:2512.12093v1`):
   - *Cause*: Substituting $(n, j) = (0, 0)$ into the right-hand side evaluates $f$ at $(m + k, i + k')$ and multiplies by $f(0, 0)$, not $f(m, i)^2$.
   - *Counterexample*: At $q = 1, k = 1, k' = 0$, $f(m, i) = \delta_{(m,i),(0,-2)}$ satisfies both `IsLieRotaBaxterOp 0` and `IsPaperRBEq`, yet $(1 - 0)(0 + 1) f(0, -2)^2 = 1 \neq 0$ (`Papers.arxiv_2512_12093.not_paperUniversalConstraint`, `Papers.arxiv_2512_12093.not_paperUniversalConstraint_of_isPaperRBEq` in `AbstractFramework.lean`).
   - *Sound remnant*: When $k = 0$ and $q \neq k'$, testing $(n, j) = (0, -k')$ does force $f(m, i) = 0$ for $m \neq 0$ (`eq_lineProfile_zero_of_isShiftedRBEq` in `NonResonant.lean`).
   - *Downstream results not formalized*: Proposition 4.1(1), Theorem 5.1(1a), and Theorem 2.1(1a).

5. **Non-resonant $k \neq 0$ classification (Proposition 4.1(1), Theorem 5.1(1a), Theorem 2.1(1a))**
   (`main.tex:147-155, 276, 362-371`, `arXiv:2512.12093v1`):
   - *Necessity fails (support outside $m = -k$)*: For any $m_0 \in \mathbb{Z}$, at $q = 1, k = 1, k' = 0$, $\delta_{(m_0, -m_0 - 2)}$ satisfies both `IsLieRotaBaxterOp 0` and `IsPaperRBEq` (`offlineDelta_isShiftedRBEq`, `Papers.arxiv_2512_12093.exists_nonresonant_offline_rb` in `NonResonant.lean`).
   - *Finiteness fails on $m = -k$*: At $q = 1/2, k = 1, k' = 0$, $g(i) = 1/(i + 1/2)$ has support $\mathbb{Z}$ and yields a genuine weight-zero Lie Rota--Baxter operator (`Papers.arxiv_2512_12093.exists_nonresonant_infinite_support_rb` in `NonResonant.lean`).
   - *Sufficiency fails*: Even on $m = -k$, `IsPaperNonresEq` is not equivalent to the Rota--Baxter condition; $g(i) \equiv 1$ satisfies `IsPaperNonresEq 1 0` while `lineOp 1 0 (fun _ ↦ 1)` fails both `IsLieRotaBaxterOp 0` and `IsPaperRBEq` (`Papers.arxiv_2512_12093.const_one_isPaperNonresEq_and_not_rb` in `NonResonant.lean`).
   - *Downstream results not formalized*: Proposition 4.1(1), Theorem 5.1(1a), and Theorem 2.1(1a).

6. **Loophole in Example 4.2 (`main.tex:289-295`)**:
   - Testing only $(i, j) = (1, 0)$ leaves open $k' = -1$ and $q = -1 - k'$. Testing $(1, 0)$, $(-1, 0)$, and $(2, 0)$ rules out $g(i) = i$ unconditionally for all $(q, k')$ (`not_isPaperNonresEq_id`, `not_isLineRBEq_id` in `NonResonant.lean`).

7. **Profile admissibility table (Remark 4.3, Table 1, Remark 5.3, `main.tex:77, 297-303, 417-441`, `arXiv:2512.12093v1`)**:
   - *Kronecker deltas*: $g(i) = \delta_{i, 1}$ fails `IsPaperNonresEq 1 0` (and `IsLineRBEq 1 0`) at $(i, j) = (1, 0)$, giving $0 \neq 2$ (`Papers.arxiv_2512_12093.not_kronecker_isPaperNonresEq`).
   - *Finite-support profiles*: $g = 2\delta_0 + \delta_1$ fails `IsPaperNonresEq 1 0` at $(1, 0)$ ($2 \neq 0$) and `IsLineRBEq 1 0` at $(1, -1)$ (`Papers.arxiv_2512_12093.not_finite_support_isPaperNonresEq`).
   - *Exponential profiles*: For $b = 1$, $g(i) = 1^i \equiv 1$ satisfies `IsPaperNonresEq q k'` for every $(q, k')$ (`Papers.arxiv_2512_12093.zpow_one_isPaperNonresEq`), contradicting the blanket exclusion of all $b \neq 0$ from Eq. (2); for $b \neq 0, 1$, $g(i) = b^i$ fails `IsPaperNonresEq` (`not_isPaperNonresEq_zpow`), and for every $b \neq 0$ it fails `IsLineRBEq` and `IsLieRotaBaxterOp 0 (lineOp k k' ...)` whenever $k \neq 0$ (`not_isLineRBEq_zpow`, `not_isLieRotaBaxterOp_zero_lineOp_zpow`).
   - *Non-constant periodic profiles*: $g(i) = \mathbf{1}_{2 \mid i}$ is period-$2$ non-constant yet satisfies `IsPaperNonresEq 1 0` identically (`Papers.arxiv_2512_12093.periodic_even_isPaperNonresEq`).
   - *Downstream scope*: All sound exclusions (`g(i) = i`, general non-constant polynomials, and `b^i` for `b ≠ 0` under `IsLineRBEq` / `b ≠ 0, 1` under `IsPaperNonresEq`) are formalized in `NonResonant.lean`; Regime I (`q = k', k ≠ 0`) entries in Table 1 are addressed in item 8 below.

8. **Resonant $k \neq 0$ claims (Proposition 4.4, Theorem 4.5, Theorem 4.6, Theorem 5.1(2), Remark 5.2(1), Table 1 Rows 4–5, Theorem 2.1(2), `main.tex:159, 309-352, 382-390, 411, 425-430`, `arXiv:2512.12093v1`)**:
   - *Critical-line sufficiency fails*: In the proof of Proposition 4.4 (`main.tex:316`), $g(j)$ was replaced by $g(i)$ and the left-hand bracket was dropped. Whenever $k \neq 0$, nonzero constant, exponential ($b \neq 0$), and non-constant polynomial ($\deg \ge 1$) critical-line profiles fail both `IsLieRotaBaxterOp 0` and `IsPaperRBEq` (`Papers.arxiv_2512_12093.not_lineOp_resonant_isLieRotaBaxterOp`, `Papers.arxiv_2512_12093.not_lineProfile_resonant_isPaperRBEq`, `Papers.arxiv_2512_12093.not_lineOp_resonant_zpow_isLieRotaBaxterOp`, `Papers.arxiv_2512_12093.not_lineProfile_resonant_zpow_isPaperRBEq`, `Papers.arxiv_2512_12093.not_lineOp_resonant_poly_isLieRotaBaxterOp`, `Papers.arxiv_2512_12093.not_lineProfile_resonant_poly_isPaperRBEq`, `forall_lineOp_isLieRotaBaxterOp_iff` in `Resonant.lean`), contradicting the Regime I `\checkmark` entries at $q = k', k \neq 0$ in Table 1.
   - *No-two-line superposition and single-line rigidity fail*: At $q = k' = 0, k = 1$, horizontal-line operators `horizLineOp 1 0 0 h` satisfy both `IsLieRotaBaxterOp 0` and `IsPaperRBEq` for arbitrary $h : \mathbb{Z} \to \mathbb{C}$, yielding genuine operators supported on two vertical lines (`Papers.arxiv_2512_12093.not_no_two_line_superposition`, `Papers.arxiv_2512_12093.not_resonant_supported_on_neg_k`, `Papers.arxiv_2512_12093.not_resonant_single_vertical_line`) or on every vertical line $m \in \mathbb{Z}$ (`Papers.arxiv_2512_12093.exists_resonant_all_vertical_lines_rb`).
   - *Downstream results not formalized*: Proposition 4.4, Theorem 4.5, Theorem 4.6, Theorem 5.1(2), and Theorem 2.1(2).

9. **Derived pre-Lie and deformed Lie bracket formulas (Proposition A.1, Corollary A.2, `main.tex:455-500`, `arXiv:2512.12093v1`)**:
   - *Proposition A.1 fails*: Off-line Rota--Baxter operators do not induce the critical-line product `paperPreLieProd` (`Papers.arxiv_2512_12093.not_all_rb_eq_paperPreLieProd`), and at $q = k' = 0, k = 1, g \equiv 1$, `paperPreLieProd` fails the left pre-Lie identity (`Papers.arxiv_2512_12093.not_leftPreLie_paperPreLieProd_resonant`).
   - *Deformed bracket `main.tex:480` violates Jacobi*: `{x, y} := [Rx, y] - [Ry, x] + [x, y]` fails the Jacobi identity even for the genuine weight-0 RB operator `lineOp 0 0 δ_0` on `BlockWitt ℂ 1` (`Papers.arxiv_2512_12093.not_jacobi_paperDeformedBracket`). For a weight-zero Lie Rota--Baxter operator, the sub-adjacent Lie bracket is `[R x, y] + [x, R y] = [R x, y] - [R y, x]` with **no** `± [x, y]` term; adding `+ [x, y]` introduces a weight-`1` / post-Lie term, and changing the sign to `[R x, y] - [R y, x] - [x, y]` also fails Jacobi on the same witness (`2 • L(1, 1) ≠ 0`).
   - *Corollary A.2(1) & (3) fail*: `δ_0` at $q = k = k' = 0$ is nonzero yet gives `paperDeformTerm = 0` (`Papers.arxiv_2512_12093.not_paperDeformTerm_eq_zero_iff`), and `g(i) = 1/(i + 1/2)` yields a nontrivial sub-adjacent Lie deformation while failing `IsPaperNonresEq` (`Papers.arxiv_2512_12093.exists_nonres_deformation_violating_paperEq`).
   - *Downstream results not formalized*: Proposition A.1 and Corollary A.2(1), (3) (sound `Cor. A.2(2)` support vanishing `paperDeformTerm_eq_zero_of_ne` is formalized).

10. **Vacuity of $H^1(B(q), B(q)) = 0$ (Section 1 `main.tex:85`, Corollary 2.2 `main.tex:183-185`, Section A.3 `main.tex:510`, `arXiv:2512.12093v1`)**:
    - *Printed claim*: For generic $q$, $H^1(B(q), B(q)) = 0$.
    - *Counterexample for all $q \in \mathbb{C}$*: The second-degree derivation $D_2(L(m, i)) = i\, L(m, i)$ (`degreeDeriv₂ q`) is an outer derivation of `BlockWitt ℂ q` for **every** $q \in \mathbb{C}$, witnessing `Nontrivial (TauCeti.LieModule.Cohomology.cohomology ℂ (BlockWitt ℂ q) (BlockWitt ℂ q) 1)` and `¬ Subsingleton ...` for all $q \in \mathbb{C}$ (`Papers.arxiv_2512_12093.degreeDeriv₂_not_mem_range_inner`, `Papers.arxiv_2512_12093.firstCohomology_blockWitt_nontrivial`, `Papers.arxiv_2512_12093.not_subsingleton_firstCohomology_blockWitt`, `Papers.arxiv_2512_12093.cohomology_one_blockWitt_nontrivial`, `Papers.arxiv_2512_12093.not_subsingleton_cohomology_one_blockWitt` in `DerivedAndCohomology.lean`).
    - *Downstream results not formalized*: Corollary 2.2 and Section A.3 conditional bijection.
