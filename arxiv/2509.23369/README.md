# Binary Representation in Multicomplex and Clifford Algebras

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Derek Courchesne and Sébastien Tremblay, *Binary Representation in Multicomplex and Clifford
Algebras* (`arXiv:2509.23369v1`).

## Formalization Notes

1. **Order guard `2 ≤ n` in Proposition 5 (`main.tex:345-354`)**:
   - *Compiled statement*: Proposition 5 states that in any hypercomplex algebra, the commutation relation $u_i u_j = \lambda u_j u_i$ for $i \neq j$ ($i, j = 1, \dots, n$) implies $\lambda = +1$ or $\lambda = -1$, applying the relation twice for a pair of distinct indices $i \neq j$.
   - *Boundary case*: When $n \le 1$, there exist no distinct indices $i \neq j$ in $\{1, \dots, n\}$, so the commutation relation holds vacuously for every $\lambda \in \mathbb{K}$, including $\lambda = 0$ (`lam_eq_one_or_neg_one_counterexample_one` in `Papers/arxiv_2509_23369/HypercomplexXOR.lean`).
   - *Repair*: Making the implicit `2 ≤ n` hypothesis explicit restores the conclusion over any integral domain `K` (`HypercomplexBasis.lam_eq_one_or_neg_one`).

2. **Degenerate `n = 0` / characteristic-2 guard in Theorem 13 and Corollary 15 (`main.tex:480-549`, item 6)**:
   - *Compiled statement*: Item 6 of Theorem 13 (and its specialization in Corollary 15) states that for all $n \ge 0$ and all $p = 0, \dots, 2^n - 1$, $s(p, p) s(0, 0)$ (resp. $s(p, p)$) has a square root with at least two distinct solutions in $\mathbb{K}$, arguing that otherwise the $p$-th column of $T$ would be collinear with the $0$-th column.
   - *Counterexample / boundary case*: When $n = 0$ ($2^0 = 1$), $p = 0$ is the only column of $T$, so no distinct column $p \neq 0$ exists. Over $\mathbb{F}_2$ (`ZMod 2`, where $2 = 0$ and $1 = -1$), the $1 \times 1$ matrix $T = [1]$ is invertible and $s(0, 0)^2 = 1$, yet $1$ has only a single square root in $\mathbb{F}_2$ (formalized in `xor_diagBasis_item6_zmod2_counterexample` in `Papers/arxiv_2509_23369/DiagonalBasis.lean`).
   - *Repair*: Over an arbitrary field `K`, item 6 holds whenever `1 ≤ n` (`xor_diagBasis_conditions`, `xor_diagBasis_conditions_of_idempotent`, and `xor_diagBasis_conditions_of_one`), which automatically forces `(2 : K) ≠ 0`. For all `n ≥ 0`, it holds whenever `(2 : K) ≠ 0` (`xor_diagBasis_conditions_of_two_ne_zero`, `xor_diagBasis_conditions_of_one_of_two_ne_zero`), and in particular under `[CharZero K]` (`xor_diagBasis_conditions_charZero`, `xor_diagBasis_conditions_of_idempotent_charZero`, `xor_diagBasis_conditions_of_one_charZero`).

3. **Odd-binomial summation upper bound in Theorem 18 (`main.tex:597`, Eq. (16))**:
   - *Compiled statement*: The proof of Theorem 18 states
     $$2^{m-1} = \sum_{l=0}^{\lfloor m/2 \rfloor} \binom{m}{2l} = \sum_{l=0}^{\lfloor m/2 \rfloor - 1} \binom{m}{2l+1} \quad (m \ge 1).$$
   - *Counterexample*: For any odd $m = 2k + 1$, the upper bound $\lfloor m/2 \rfloor - 1 = k - 1$ omits the final term $\binom{2k+1}{2k+1} = 1$, giving $2^{m-1} - 1$ instead of $2^{m-1}$. At $m = 3$, $\sum_{l=0}^{0} \binom{3}{2l+1} = 3 \neq 4 = 2^{3-1}$ (formalized in `odd_choose_paper_bound_ne` and `odd_choose_three_counterexample` in `Papers/arxiv_2509_23369/MulticomplexSpace.lean`).
   - *Repair*: Using the upper limit $\lfloor (m - 1)/2 \rfloor$ (`Finset.range ((m + 1) / 2)`) recovers the identity for all $m \ge 1$ (`sum_odd_choose_eq_two_pow`).

4. **Sign-choice condition in Theorem 22 (`main.tex:690-695, 724`, Eq. (21))**:
   - *Compiled statement*: Theorem 22 asserts that $T_n := [\nu_q (-1)^{\langle p, q \rangle}]_{p,q=0}^{2^n-1}$ defines a multiplicative diagonal basis with $\nu_q^2 = s(q, q)$, and its proof chooses $\nu_q \in \{1, i\}$ and claims in Eq. (21) that $\nu_{q + 2^n} = \sqrt{s(2^n, 2^n) s(q, q)} = \nu_{2^n} \nu_q$.
   - *Counterexample*: In the commutative hypercomplex algebra $\mathbb{M}_{0,2}(\mathbb{C})$ (`PreMulticomplex ℂ 0 2`), where $u_1^2 = u_2^2 = -1$ and $(u_1 u_2)^2 = 1$, the profile $\nu = (1, i, i, 1)$ satisfies $\nu_q \in \{1, i\}$, $\|\nu_q\| = 1$, and $\nu_q^2 = s(q, q)$ for all $q \in \{0, 1, 2, 3\}$, yet violates $\nu_{q + 2^1} = \nu_{2^1} \nu_q$ at $q = 1$ ($\nu_3 = 1 \neq -1 = \nu_2 \nu_1$) and fails to satisfy the diagonal-basis coordinate equation $s(p, q) T_{\alpha, p \oplus q} = T_{\alpha, p} T_{\alpha, q}$ (formalized on `ModelHypercomplex ℂ 2 1 (one_pow 2) (fun _ ↦ -1)` in `not_isDiagBasis_principal_branch_bicomplex` in `Papers/arxiv_2509_23369/SylvesterHadamard.lean`).
   - *Repair*: The existential theorem holds unconditionally over $\mathbb{C}$ (`exists_diagBasis_complex_comm_hypercomplex`) and over any field `K` with `(2 : K) ≠ 0` admitting square roots of `h.sqSign i` (`exists_diagBasis_of_comm_hypercomplex_of_sqRoots`). For the constructive diagonalization `hadamardDiagBasis`, choosing $\nu$ with $\nu_0 = 1$ and disjoint-bit multiplicativity $\nu_{p \oplus q} = \nu_p \nu_q$ when $p \wedge q = 0$ (e.g., $\nu_q = \prod_j \mu_j^{q_j}$ via `nuOfRoots`, with $\mu_j^2 = s(2^j, 2^j)$) restores `hadamardDiagBasis_isDiagBasis` and `exists_diagBasis_of_comm_hypercomplex`.

5. **Polar-angle formula in Section 6 (`main.tex:798-799`)**:
   - *Compiled statement*: For an arbitrary nonzero complex number $z = x + iy$, the polar representation writes $e^{i\theta} = (x + iy)/|z|$ with $\theta := \arctan(y/x)$.
   - *Counterexample*: For $z = -1$ ($x = -1$, $y = 0$), $\arctan(0 / (-1)) = 0 \neq \pi = \arg(-1)$, so $|z| e^{i \arctan(y/x)} = 1 \neq -1$ (formalized in `complex_arg_ne_arctan_of_neg_one` in `Papers/arxiv_2509_23369/ConjugateAlgebra.lean`).
   - *Repair*: The equality $\arg z = \arctan(y/x)$ holds on the open right half-plane $x > 0$, while in general $z = |z| e^{i \arg z}$ (`complex_polar_conj_decomposition`).

6. **Domain of real exponentiation and the conjugate algebra in Section 6.1 (`main.tex:837-917`, Definition 28, Theorem 31, Corollary 33)**:
   - *Compiled statement*: Real exponentiation $x^a := \sum_{k=0}^{2^n-1} x_{\hat{k}}^a \varepsilon_k$ ($a \in \mathbb{R}$), the conjugate-algebra laws of $(\ddagger, +, \circ)_x$ (Theorem 31), and the diagonal-basis factorization $x = \prod_p x^{\tilde{\ddagger}_p}$ (Corollary 33) are stated for arbitrary invertible elements $x \in \mathbb{D}_n$ ($x_{\hat{k}} \neq 0$ for all $k$).
   - *Counterexample*: Over $\mathbb{R}$, an invertible multiperplex element with negative idempotent coordinates fails to admit real fractional powers inside $\mathbb{D}_n$: for every $n \in \mathbb{N}$, $x = -1 \in \mathbb{D}_n$ is invertible (`IsUnit (-1)`), yet no element $y \in \mathbb{D}_n$ satisfies $y^2 = -1$ (`neg_one_isUnit_and_not_exists_sq_multiperplex` in `Papers/arxiv_2509_23369/ConjugateAlgebra.lean`). Consequently, there exists no real-exponent power map $f : \mathbb{R} \to \mathbb{D}_n$ satisfying $f(1) = -1$ and $f(a + b) = f(a) f(b)$ for all $a, b \in \mathbb{R}$ (`no_real_pow_hom_neg_one`), and more generally no such power map exists for any invertible $x \in \mathbb{D}_n$ failing `IsStrictlyPositivePerplex x` (`no_real_pow_hom_of_not_isStrictlyPositivePerplex`).
   - *Repair*: Restricting to strictly positive multiperplex elements (`IsStrictlyPositivePerplex x`, i.e., $x_{\hat{k}} > 0$ for all $k$) is both necessary and sufficient for $x_{\hat{k}}^a \in (0, \infty)$ to be single-valued and satisfy $(x^a)^b = x^{ab}$ and $x^{a+b} = x^a x^b$ for all $a, b \in \mathbb{R}$, restoring `conjEval_add`, `conjEval_smul`, `conjEval_mul`, and `prod_conjEval_conjugateDiagBasis`.

## Source & Attribution

- **Title**: *Binary Representation in Multicomplex and Clifford Algebras*
- **Author(s)**: Derek Courchesne, Sébastien Tremblay
- **Copyright**: Copyright © 2025 Derek Courchesne, Sébastien Tremblay (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.23369 (`arXiv:2509.23369v1`); arXiv math-ph (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Formalization Notes

All definitions, propositions, lemmas, theorems, corollaries, and worked algebraic examples in
Sections 2–6 of `arXiv:2509.23369v1` (`main.tex`) are formalized
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2509_23369`:

- **Section 2 & 2.1**: Multiplier and index functions `HasMultIndex`, algebra isomorphism from
  matching tables, `k`-bit binary numeral equivalence `binEquiv : Fin (2 ^ k) ≃ (Fin k → Fin 2)`,
  bitwise XOR/AND/inner product, and explicit verification on `ℂ`, split-complex numbers, dual
  numbers, quaternions `ℍ` (including the Levi-Civita / Kronecker delta formula), bicomplex numbers
  `Multicomplex ℝ 2`, and `CliffordAlgebra Q₁₁`.
- **Section 3**: Hypercomplex algebras `HypercomplexBasis` and concrete `ModelHypercomplex`,
  commutation scalar constraint `λ ∈ {1, -1}` (with `2 ≤ n` guard documented), the XOR index
  theorem `hasMultIndex_xor`, and the three multiplier sign regimes.
- **Section 4**: Multiplicative diagonal bases `IsDiagBasis`, zero-divisor property for dimension
  `≥ 2`, change-of-coordinates equation `s(p, q) T_{α, r(p, q)} = T_{α, p} T_{α, q}`, nonvanishing of
  all entries of `T`, and the six necessary conditions for XOR-indexed algebras (with `1 ≤ n` or
  `(2 : K) ≠ 0` / `[CharZero K]` documented for item 6).
- **Section 5 & 5.1**: Complete classification of real and complex Clifford algebras admitting a
  diagonal basis (together with explicit algebra isomorphisms for the five admissible signatures),
  pre-multicomplex spaces `𝕄_{a,b}(K)` and the isomorphism chain
  `𝕄_{a,b}(ℂ) ≃ₐ[ℝ] 𝕄_{a,b+1}(ℝ) ≃ₐ[ℝ] 𝕄_{0,a+b+1}(ℝ) ≃ₐ[ℝ] 𝕄_{0,a+b}(ℂ)`, multiperplex and
  multicomplex spaces `𝔻_n` and `𝕄_n`, and the Sylvester–Hadamard constructive diagonalization
  (with the inductive sign-consistency relation `ν_{q + 2^n} = ν_{2^n} ν_q` realized via
  `nuOfRoots`).
- **Section 6 & 6.1**: Binary-indexed conjugation automorphisms `‡_p` and `‡_*`, polar
  decomposition via the complex conjugate algebra (with `0 < z.re` guard for `arctan(y/x)`),
  bitwise-XOR action on the canonical idempotent basis, real exponentiation `perplexRpow` on
  strictly positive multiperplex elements (`IsStrictlyPositivePerplex x`, where `x_{\hat k}^a ∈ ℝ`
  and `(x^a)^b = x^{ab}` are well-defined for all `a, b ∈ ℝ`), the conjugate algebra
  `(‡, +, ∘)_x`, its `ℝ`-algebra isomorphism with `Multicomplex.multiperplex ℝ (n + 1)`, its
  Walsh–Hadamard diagonal basis, and the product factorization
  `∏ p, conjEval x (conjugateDiagBasis x p) = x`.
- **Source Discrepancies**: Six statement discrepancies and boundary-condition refinements in
  `arXiv:2509.23369v1` are documented with genuine-carrier counterexamples and amended statements in
  `## Formalization Notes` (`lam_eq_one_or_neg_one_counterexample_one`,
  `xor_diagBasis_item6_zmod2_counterexample`, `odd_choose_three_counterexample`,
  `not_isDiagBasis_principal_branch_bicomplex`, `complex_arg_ne_arctan_of_neg_one`,
  `neg_one_isUnit_and_not_exists_sq_multiperplex`, `no_real_pow_hom_neg_one`, and
  `no_real_pow_hom_of_not_isStrictlyPositivePerplex`).

## Module & Section Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`main.tex:75-129`) | `Papers/arxiv_2509_23369/MultIndex.lean` | `HasMultIndex`, `algEquivOfSameMultIndex`, `bin`, `val`, `binEquiv`, `bitXor`, `bitAnd`, `bitInner` |
| Section 2.1 (`main.tex:131-328`) | `Papers/arxiv_2509_23369/Examples.lean` | `complex_hasMultIndex_formula`, `splitComplex_hasMultIndex_formula`, `dualNumber_hasMultIndex_formula`, `quaternion_hasMultIndex`, `quatMult_eq_leviCivita`, `bicomplex_hasMultIndex_formula`, `cl11_hasMultIndex` |
| Section 3 (`main.tex:330-419`) | `Papers/arxiv_2509_23369/HypercomplexXOR.lean` | `HypercomplexBasis`, `ModelHypercomplex`, `HypercomplexBasis.lam_eq_one_or_neg_one`, `lam_eq_one_or_neg_one_counterexample_one`, `HypercomplexBasis.hasMultIndex_xor`, `HypercomplexBasis.hypercomplexMult_mem_negOne_zero_one` |
| Section 4 (`main.tex:421-549`) | `Papers/arxiv_2509_23369/DiagonalBasis.lean` | `IsDiagBasis`, `IsDiagBasis.exists_mul_eq_zero`, `diagBasis_coord_eq`, `xor_diagBasis_matrix_ne_zero`, `xor_diagBasis_conditions`, `xor_diagBasis_conditions_of_two_ne_zero`, `xor_diagBasis_item6_zmod2_counterexample` |
| Section 5 (`main.tex:556-578`) | `Papers/arxiv_2509_23369/CliffordDiagonal.lean` | `cliffordSignForm`, `cliffordHypercomplexBasis`, `cliffordComplexOneZeroRealEquiv`, `real_clifford_hasDiagBasis_iff`, `complex_clifford_hasDiagBasis_iff` |
| Section 5 (`main.tex:579-624`) | `Papers/arxiv_2509_23369/MulticomplexSpace.lean` | `PreMulticomplex`, `preMulticomplexComplexEquivReal`, `preMulticomplexRealEquivImag`, `preMulticomplexImagEquivComplex`, `odd_choose_three_counterexample`, `MultiperplexSpace`, `MulticomplexSpace` |
| Section 5.1 (`main.tex:626-762`) | `Papers/arxiv_2509_23369/SylvesterHadamard.lean` | `sylvesterHadamard`, `bitInner_orthogonality`, `hadamardSolutionMatrix_conjTranspose_mul_self`, `hadamardDiagBasis_isDiagBasis`, `exists_diagBasis_of_comm_hypercomplex_of_sqRoots`, `not_isDiagBasis_principal_branch_bicomplex` |
| Section 6 & 6.1 (`main.tex:764-917`) | `Papers/arxiv_2509_23369/ConjugateAlgebra.lean` | `perplexConjOp`, `complex_polar_conj_decomposition`, `perplexConjOp_multiperplexBasis`, `perplexRpow`, `ConjugateSystem`, `conjugateSystemAlgEquiv`, `conjugateDiagBasis_isDiagBasis`, `prod_conjEval_conjugateDiagBasis`, `no_real_pow_hom_of_not_isStrictlyPositivePerplex` |
