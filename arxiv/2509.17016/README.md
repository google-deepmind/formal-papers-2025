# Guardian Maps for Continuous-Time Systems: A Lie-Algebraic Approach

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the compiled results from Eyal Bar-Shalom, Alexander Ovseevich, and Michael Margaliot, *Guardian maps for continuous-time systems: A Lie-algebraic approach* (`arXiv:2509.17016v1`, 2025-09-21), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two mathematical discrepancies found in the compiled LaTeX source `main.tex` (arXiv `2509.17016`, dated 2025-09-21). Commented-out draft text inside `\begin{comment}...\end{comment}` and `\iffalse...\fi` blocks is excluded.

### 1. Bialternate-Sum Corollary (`Section III`, `Corollary`, line 1274)

- **Compiled source text**: *"The mapping $\rho(A) = \det(A \diamondplus A)$ is a guardian representation."*
- **Formalization note**: By `Definition \ref{def:guar_rep}`, a guardian representation $\rho : \mathfrak{gl}(n, \mathbb{R}) \to \mathfrak{gl}(m, \mathbb{R})$ must be linear and preserve the Lie bracket, whereas $A \mapsto \det(A \diamondplus A)$ is scalar-valued and homogeneous of degree $\binom{n}{2}$. For $n \ge 3$, it is neither additive nor $\mathbb{R}$-homogeneous, so it is not a Lie algebra representation. The proof given on lines 1277–1279 invokes `Proposition \ref{prop:2comp}` ($A \mapsto A^{[2]}$) and `Proposition \ref{prop:new}` ($A \diamondplus A = A^{[2]}$), which establishes the matrix-valued map $\rho(A) = A \diamondplus A$ rather than its determinant.
- **Lean counterexample**: In [`Bialternate.lean`](Papers/arxiv_2509_17016/Bialternate.lean) (and [`Errata.lean`](Papers/arxiv_2509_17016/Errata.lean)), at $n = 3$ with $A = I_3$:
  - `det_bialternateSum_one_fin_three`: $\det(I_3 \diamondplus I_3) = 8$.
  - `det_bialternateSum_two_smul_one_fin_three`: $\det((2 I_3) \diamondplus (2 I_3)) = 64 \neq 2 \cdot 8$.
  - `not_exists_isGuardianRep_det_bialternateSum_fin_three` and `not_exists_isGuardianRep_det_bialternateSum_smul_one_fin_three`: no linear map representing $\det(A \diamondplus A)$ exists for $n = 3$.
- **Formalized statement**: [`bialternateSum_isGuardianRep`](Papers/arxiv_2509_17016/Bialternate.lean) proves `IsGuardianRep (bialternateSumLinearMap n)` for every $n \in \mathbb{N}$ (i.e., $\rho(A) = A \diamondplus A$ is a guardian representation).

### 2. Upper Bound on Monomial Exponents in Schläflian Lifts (`Section III`, lines 1040, 1084, 1149)

- **Compiled source text**: For integer $p \ge 1$ and $z \in \mathbb{R}^n$, the monomial list $s_p(z)$ (line 1040) and the eigenvalue lists of $U_p(A)$ (line 1084) and $L_p(A)$ (line 1149) specify exponents $p_i \in \{0, 1, \dots, n\}$ with $\sum_{i=1}^n p_i = p$, while line 1042 states the dimension $r_p(n) := \binom{n+p-1}{p}$.
- **Formalization note**: When $p > n$, valid exponent tuples can contain an entry $p_i > n$ (up to $p$). Restricting $p_i \le n$ omits such terms, reducing the count below $\binom{n+p-1}{p}$ and omitting eigenvalues such as $\lambda_i^p$ from $U_p(A)$ and $p \lambda_i$ from $L_p(A)$. The intended range is $p_i \in \{0, 1, \dots, p\}$ (nonnegative integers summing to $p$). For $p = 2$ and $n \ge 2$ (as in `Proposition \ref{prop:lower}`), $\{0, 1, \dots, n\}$ contains $\{0, 1, 2\}$, so no terms are lost in the $p = 2$, $n \ge 2$ case.
- **Lean counterexample**: In [`Errata.lean`](Papers/arxiv_2509_17016/Errata.lean), at $n = 2, p = 3$:
  - `schlaflian_boundedByN_card_fin_two_three`: there are only $2$ pairs $(p_1, p_2) \in \{0, 1, 2\}^2$ with $p_1 + p_2 = 3$, whereas $r_3(2) = \binom{4}{3} = 4$.
  - `schlaflian_diag_counterexample_fin_two_three`: for $A = \mathrm{diag}(1, 2)$, $1$ is an eigenvalue of $U_3(A)$ and $3$ is an eigenvalue of $L_3(A)$ (corresponding to $(p_1, p_2) = (3, 0)$), neither of which can be formed with $p_1, p_2 \in \{0, 1, 2\}$ and $p_1 + p_2 = 3$.
- **Formalized statement**: [`Schlaflian.lean`](Papers/arxiv_2509_17016/Schlaflian.lean) indexes by nondecreasing $p$-tuples `MonoTuple n p` (`monoExpCount_le` proves `monoExpCount α i ≤ p`), yielding exact cardinality `card_monoTuple` (`Nat.choose (n + p - 1) p`) and exact spectral factorizations `upperSchlaflian_diagonal` and `charpoly_lowerSchlaflian_real_eq_prod`.

## Source & Attribution

- **Title**: *Guardian maps for continuous-time systems: A Lie-algebraic approach*
- **Author(s)**: Eyal Bar-Shalom, Alexander Ovseevich, Michael Margaliot
- **Copyright**: Copyright © 2025 Eyal Bar-Shalom, Alexander Ovseevich, Michael Margaliot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17016 (`arXiv:2509.17016v1`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalizes all compiled mathematical definitions, propositions, lemmas, corollaries, and examples reachable from `main.tex` before `\end{document}` (excluding `\begin{comment}...\end{comment}`, `\iffalse...\fi`, and `%`-commented draft material).
- Every theorem and lemma is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); no additional axioms are introduced.
- Two statement discrepancies in the compiled source text are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Mathematical content | Lean module |
|:--- |:--- |:--- |
| Section I & III (`\eqref{eq:defn}`, `\eqref{eq:defm}`, `Definition \ref{def:guar_rep}`, `Example \ref{exa:kron_sum_is_repres}`, `Proposition \ref{prop:2}`) | Strong/weak guardian maps, `det(A) g(A)`, Lie algebra and guardian representations, `A ⊕ A` spectrum and guardian proof, similarity & contragradient preservation | [`Guardian.lean`](Papers/arxiv_2509_17016/Guardian.lean) |
| Section II (`\eqref{eq:def_rho}`, `Example \ref{exa:oplus_lie_aleg}`, `Remark \ref{rem:gropu_I}`) | Group representation properties, Lie differentiation of continuous representations `GL(n, ℝ) → GL(m, ℝ)` via one-parameter subgroups and Lie–Trotter, Kronecker square | [`LieDifferentiation.lean`](Papers/arxiv_2509_17016/LieDifferentiation.lean) |
| Section II & III (`Definition \ref{def:MC}`, `Definition \ref{def:AC}`, `\eqref{eq:cbin}`, `Proposition \ref{prop:2comp}`) | Lexicographic multiplicative and additive compounds `A^{(k)}` and `A^{[k]}`, Cauchy–Binet, Schur spectral theorems, `A ↦ A^{[2]}` guardian representation | [`Compound.lean`](Papers/arxiv_2509_17016/Compound.lean) |
| Section III.1 (`\eqref{eq:pmat}`, `\eqref{eq:deflow}`, `\eqref{eq:nedfork}`, `Proposition \ref{prop:lower}`) | Monomial lift `s_p(z)`, upper and lower Schläflian matrices `U_p(A)` and `L_p(A)`, ODE characterization, Schur spectral theorem, `A ↦ L_2(A)` guardian representation | [`Schlaflian.lean`](Papers/arxiv_2509_17016/Schlaflian.lean) |
| Section III.2 (`\eqref{eq:xylist}`, `Proposition \ref{prop:new}`, Corollary) | Bialternate sum `A ⋄₊ A`, proof of `A ⋄₊ A = A^{[2]}`, `A ↦ A ⋄₊ A` guardian representation, `n = 3` nonlinearity counterexample for `det(A ⋄₊ A)` | [`Bialternate.lean`](Papers/arxiv_2509_17016/Bialternate.lean) |
| Appendix (`\eqref{eq:adotax}`–`\eqref{eq:vxder}`, `Proposition \ref{prop:symm}`, `Lemma \ref{lem:la2}`, `Proposition \ref{prop:skew}`) | Matrix Lyapunov ODE `X' = A X + X Aᵀ`, row-stacking `A ⊕ A` ODE, symmetric `L_2(A)` and skew-symmetric `A^{[2]}` reductions, basis lifting lemma | [`MatrixODE.lean`](Papers/arxiv_2509_17016/MatrixODE.lean) |
| Discrepancy witnesses (`Section III.1`, `Corollary`) | Compiling counterexamples and amended statements | [`Errata.lean`](Papers/arxiv_2509_17016/Errata.lean) |
