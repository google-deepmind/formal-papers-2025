# Structured Condition Number of Rational Matrix Functions (`arXiv:2509.21101`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Ritwik Prabin Kalita, Anshul Prajapati, and Punit Sharma,
*"On structured condition number of rational matrix functions"* (`arXiv:2509.21101v1`,
`RitPS25.tex`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The items below record minor constant, index, and boundary refinements encountered when formalizing
Ritwik Prabin Kalita, Anshul Prajapati, and Punit Sharma, *"On structured condition number of
rational matrix functions"*, `arXiv:2509.21101v1` (`RitPS25.tex`).
The constant and boundary counterexamples are formalized in
`Papers/arxiv_2509_21101/ErrataCounterexamples.lean`.

### 1. Lower-Bound Constant in Theorem 3.5 and Corollary 3.7

- **Source statement (`RitPS25.tex`, Theorem 3.5 & Corollary 3.7)**: For Hermitian, skew-Hermitian,
  $*$-even, and $*$-odd rational matrix functions, the lower bound is stated with factor
  $\frac{1}{\sqrt{2}}$ as
  $\frac{1}{\sqrt{2}} \kappa(\lambda, G) \le \kappa^{\mathbb{S}}(\lambda, G) \le \kappa(\lambda, G)$.
- **Observation**: In the proof of Theorem 3.5 (`RitPS25.tex:651-668`), two separate parameter
  tuples $s_1, s_2 \in S$ are chosen so that
  $\mathrm{Re}(H_{s_1}(\lambda)) = \sum_{k=0}^d |\lambda|^k |\cos(k\theta)| + \sum_{j=1}^m |w_j(\lambda)||\cos(\theta_j)|$
  and
  $\mathrm{Im}(H_{s_2}(\lambda)) = \sum_{k=0}^d |\lambda|^k |\sin(k\theta)| + \sum_{j=1}^m |w_j(\lambda)||\sin(\theta_j)|$,
  and from $\sup_{s \in S} |H_s(\lambda)| \ge \max\{\mathrm{Re}(H_{s_1}(\lambda)), \mathrm{Im}(H_{s_2}(\lambda))\}$
  the proof commutes $\max$ past $\sum$ to write
  $\max\{\mathrm{Re}(H_{s_1}(\lambda)), \mathrm{Im}(H_{s_2}(\lambda))\} \ge \sum_{k=0}^d |\lambda|^k \max\{|\cos(k\theta)|, |\sin(k\theta)|\} + \sum_{j=1}^m |w_j(\lambda)| \max\{|\cos(\theta_j)|, |\sin(\theta_j)|\}$.
  Because $s_1 \neq s_2$ and $\max$ does not commute with $\sum$ when $|\cos|$ and $|\sin|$ peak
  on different terms (for $\lambda \notin \mathbb{R}$), this bound fails. Choosing optimal signs
  over the complex circle via `exists_signs_norm_sum_ge_two_div_pi` yields the universal factor
  $\frac{2}{\pi}$ (and hence the weaker bound with factor $\frac{1}{2}$) rather than
  $\frac{1}{\sqrt{2}}$.
- **Counterexample (`counterexample_theorem35_herm_lower`)**: Consider the $1 \times 1$ Hermitian
  rational matrix function
  $$G(z) = \left[\frac{2}{3} + z + z^2 + \frac{1}{z^2 + z + 4}\right]$$
  at the simple eigenvalue $\lambda = -\frac{1}{2} + \frac{\sqrt{3}}{2}i$ (with $x = y = e_1$).
  Here the unstructured numerator is $1 + |\lambda| + |\lambda|^2 + |w_1(\lambda)| = \frac{10}{3}$
  and the sensitivity denominator is $|y^* G'(\lambda) x| = \frac{8\sqrt{3}}{9}$, while every
  Hermitian perturbation $\Delta G = (\Delta A_0, \Delta A_1, \Delta A_2, \Delta E_1)$ in the unit
  ball satisfies $\Delta A_k, \Delta E_1 \in [-1, 1]$ and
  $$|y^* \Delta G(\lambda) x| = \left|\Delta A_0 + \lambda \Delta A_1 + \lambda^2 \Delta A_2 + \frac{1}{3} \Delta E_1\right| \le 2 + \frac{1}{3} = \frac{7}{3},$$
  so $\kappa^{\mathrm{Herm}}(\lambda, G) \le \frac{7}{10}\kappa(\lambda, G) < \frac{1}{\sqrt{2}}\kappa(\lambda, G)$.
- **Formalization**: `two_div_pi_ucond_le_scond_herm` (with corollary `half_ucond_le_scond_herm`)
  for Theorem 3.5, and `two_div_pi_ucond_le_scond_sherm`, `two_div_pi_ucond_le_scond_starEven`,
  `two_div_pi_ucond_le_scond_starOdd` (with `half_ucond_le_scond_*` corollaries) for Corollary 3.7
  in `Papers/arxiv_2509_21101/HermitianStructures.lean` prove
  $\frac{2}{\pi} \kappa(\lambda, G) \le \kappa^{\mathbb{S}}(\lambda, G)$ and
  $\frac{1}{2} \kappa(\lambda, G) \le \kappa^{\mathbb{S}}(\lambda, G)$.

### 2. Equality Criteria for Skew-Hermitian, $*$-Even, and $*$-Odd RMFs in Corollary 3.7 (`RitPS25.tex:731-735`)

- **Source statement (`RitPS25.tex`, Corollary 3.7)**: Grouping
  $\mathbb{S} \in \{\mathbb{S}_e, \mathbb{S}_o, (\mathrm{SHerm})^{d+m+1}\}$ together, the corollary
  states that for $\lambda \neq 0$,
  $\kappa^{\mathbb{S}}(\lambda, G) = \kappa(\lambda, G) \iff x^* y = 0 \text{ or } \lambda \in i\mathbb{R}$,
  and at $\lambda = 0$,
  $\kappa^{\mathbb{S}}(0, G) = \kappa(0, G) \iff x^* y = 0 \text{ or } w_j(0) \in i\mathbb{R}$
  for $j = 1, \dots, m$.
- **Observation**:
  1. **Case $\lambda \neq 0$ for $\mathrm{SHerm}$**: Theorem 3.6(1) reduces
     $\kappa^{\mathrm{SHerm}}(\lambda, G)$ to $\kappa^{\mathrm{Herm}}(\lambda, iG)$ evaluated at
     $\lambda$ (rather than $\lambda / i$, which applies to $*$-even and $*$-odd). Applying
     Theorem 3.5 to $iG$ yields
     $\kappa^{\mathrm{SHerm}}(\lambda, G) = \kappa(\lambda, G) \iff x^* y = 0 \text{ or } \lambda \in \mathbb{R}$,
     rather than $\lambda \in i\mathbb{R}$.
  2. **Case $\lambda = 0$ across $\mathrm{SHerm}$, $*$-even, and $*$-odd**: Under the standard
     weight symmetries $(w_j(z))^* = w_j(\bar{z})$ (for $\mathrm{SHerm}$) and
     $(w_j(-z))^* = \pm w_j(\bar{z})$ (for $*$-even and $*$-odd), absorbing $i$ into the
     coefficient matrices $iA_k, iE_j$ preserves the scalar weights $w_j(z)$, whereas substituting
     $z \mapsto iz$ maps $w_j(0) \mapsto w_j(0)$ (and multiplying by $i$ in the $*$-odd
     reduction $iG(iz)$ reverses whether $E_j$ is Hermitian or skew-Hermitian). Consequently,
     $\kappa^{\mathbb{S}}(0, G) = \kappa(0, G)$ holds if and only if $x^* y = 0$ or every
     $w_j(0)$ lies in $\mathbb{R}$ (for $\mathrm{SHerm}$, for $*$-even with
     $(w_j(-z))^* = w_j(\bar{z})$, and for $*$-odd with $(w_j(-z))^* = w_j(\bar{z})$) or in
     $i\mathbb{R}$ (for $*$-even with $(w_j(-z))^* = -w_j(\bar{z})$ and for $*$-odd with
     $(w_j(-z))^* = -w_j(\bar{z})$).
- **Counterexamples (`counterexample_corollary37_sherm_nonzero` and `counterexample_corollary37_sherm_zero`)**:
  - For $\lambda \neq 0$, the $1 \times 1$ skew-Hermitian matrix pencil ($d = 1, m = 0$)
    $G(z) = [i + i z]$ at the simple eigenvalue $\lambda = -1 \in \mathbb{R} \setminus i\mathbb{R}$
    ($x = y = e_1$) satisfies $x^* y = 1 \neq 0$ and $\lambda = -1 \notin i\mathbb{R}$, yet
    $\kappa^{\mathrm{SHerm}}(-1, G) = \kappa(-1, G)$.
  - For $\lambda = 0$, the $1 \times 1$ skew-Hermitian RMF
    $G(z) = \left[-i + i z + \frac{i}{z^2 + 1}\right]$ with $w_1(z) = \frac{1}{z^2 + 1}$ and
    skew-Hermitian $E_1 = [i]$ at $\lambda = 0$ ($x = y = e_1$) satisfies $x^* y = 1 \neq 0$ and
    $w_1(0) = 1 \notin i\mathbb{R}$, yet $\kappa^{\mathrm{SHerm}}(0, G) = \kappa(0, G)$.
- **Formalization**: `scond_sherm_eq_ucond_iff`, `scond_sherm_zero_eq_ucond_iff`,
  `scond_starEven_zero_eq_ucond_iff`, and `scond_starOdd_zero_eq_ucond_iff` in
  `Papers/arxiv_2509_21101/HermitianStructures.lean` state the exact parity- and
  structure-specific criteria.

### 3. Boundary Criterion at $\lambda = 0$ and Even-$d$ / Parity Formulas in Theorems 3.8 and 3.9 (Eq. (3.24))

- **Source statement (`RitPS25.tex`, Theorems 3.8 & 3.9, and Eq. (3.24))**:
  1. For a $T$-odd RMF $G$ at $\lambda = 0$, Theorem 3.9 states that
     $\kappa^{\mathrm{odd}_T}(0, G) = \kappa(0, G)$ if and only if $x^T y = 0$ or $X_e = \emptyset$.
  2. In the even-$d$ formulas for $\beta$ (Theorem 3.8) and $\gamma$ (Theorem 3.9 and Eq. (3.24)),
     the polynomial sum starts at $k = 0$ (which double-counts the constant term and introduces
     $|\lambda|^{-1}$), and in Theorem 3.9 (Eq. (3.24)) the factor $c = \sqrt{1 - |x^T y|^2}$ is
     placed on odd powers of $|\lambda|$ rather than even powers.
- **Observation**:
  1. At $\lambda = 0$, the constant-term perturbation $\Delta A_0$ satisfies
     $\Delta A_0^T = (-1)^{0+1} \Delta A_0 = -\Delta A_0$ (skew-symmetric), so
     $\sup_{\|\Delta A_0\|_2 \le 1} |y^* \Delta A_0 x| = c = \sqrt{1 - |x^T y|^2}$, while each
     rational perturbation $\Delta E_j$ is symmetric for $j \in X_o$ and skew-symmetric for
     $j \in X_e$. Hence
     $$\kappa^{\mathrm{odd}_T}(0, G) =
       \frac{c + \sum_{j \in X_o} |w_j(0)| + c \sum_{j \in X_e} |w_j(0)|}
            {1 + \sum_{j=1}^m |w_j(0)|} \kappa(0, G),$$
     so $\kappa^{\mathrm{odd}_T}(0, G) = \kappa(0, G)$ holds if and only if $c = 1$, i.e.,
     $x^T y = 0$, even when $X_e = \emptyset$. When $X_e = \emptyset$ and $x^T y \neq 0$, $c < 1$
     and $\kappa^{\mathrm{odd}_T}(0, G) < \kappa(0, G)$.
  2. For even $d = 2q$, the polynomial sum in both $\beta$ (Theorem 3.8) and $\gamma$ (Theorem 3.9
     and Eq. (3.24)) must start at $k = 1$ (after separating out the $k = 0$ term $1$ in $\beta$
     and $c$ in $\gamma$), and in Theorem 3.9 (Eq. (3.24)) $c$ multiplies the even powers
     $|\lambda|^{2k}$ (since $\Delta A_{2k}$ is skew-symmetric and $\Delta A_{2k+1}$ is symmetric).
- **Counterexample (`counterexample_theorem39_tOdd_zero`)**: Consider the $3 \times 3$ $T$-odd
  matrix polynomial ($m = 0$, $X_e = \emptyset$)
  $$G(z) = \begin{bmatrix} 0 & 1 & 0 \\ -1 & 0 & 0 \\ 0 & 0 & z \end{bmatrix}$$
  at the simple eigenvalue $\lambda = 0$ with $x = y = e_3$. Here $X_e = \emptyset$ and
  $x^T y = 1 \neq 0$, so $c = 0$ and $\kappa^{\mathrm{odd}_T}(0, G) = 0 \neq \kappa(0, G)$.
- **Formalization**: `scond_tOdd_eq_ucond_iff` in `Papers/arxiv_2509_21101/TAlternating.lean`
  proves $\kappa^{\mathrm{odd}_T}(\lambda, G) = \kappa(\lambda, G) \iff x^T y = 0$ for all
  $\lambda \in \mathbb{C}$, including $\lambda = 0$. The corrected split-parity numerators for
  Theorems 3.8 and 3.9 are formalized in `tEvenNum_eq_odd`, `tEvenNum_eq_even`, `tOddNum_eq_odd`,
  and `tOddNum_eq_even`.

### 4. Lower-Bound Constant in Theorems 3.10 and 3.11

- **Source statement (`RitPS25.tex`, Theorems 3.10 & 3.11)**: For $T$-palindromic and
  $*$-palindromic rational matrix functions, the lower bound is stated with factor
  $\frac{1}{\sqrt{2}}$ as
  $\frac{1}{\sqrt{2}} \frac{B_1(\lambda)}{|y^* G'(\lambda) x|} \le \kappa^{\mathrm{pal}_T}(\lambda, G)$
  and
  $\frac{1}{\sqrt{2}} \frac{B_2(\lambda)}{|y^* G'(\lambda) x|} \le \kappa^{\mathrm{pal}_*}(\lambda, G)$.
- **Observation**: Pairing symmetric/Hermitian and skew-symmetric/skew-Hermitian degrees of
  freedom across $k$ and $d - k$ under the norm constraint $\|\Delta A_k\|_2 \le 1$ introduces a
  $\frac{1}{2}$ rescaling factor when forming $\frac{1}{2}(a_0 S + a_1 R)$ in the $T$-palindromic
  case (giving the universal factor $\frac{1}{2}$ rather than $\frac{1}{\sqrt{2}}$), and in the
  $*$-palindromic case additionally requires choosing signs over complex terms via
  `exists_signs_norm_sum_ge_two_div_pi` (giving the universal factor $\frac{1}{\pi}$, and hence
  the weaker $\frac{1}{4}$, rather than $\frac{1}{\sqrt{2}}$).
- **Counterexamples (`counterexample_theorem311_starPal_lower` and `counterexample_theorem310_tPal_lower`)**:
  Consider the $2 \times 2$ $*$-palindromic matrix pencil ($d = 1, m = 0$)
  $$G(z) = \begin{bmatrix} 0 & 1 + 2i z \\ -2i + z & 0 \end{bmatrix}$$
  at the simple eigenvalue $\lambda = 2i$ with $x = e_1$ and $y = e_2$ (and its $T$-palindromic
  counterpart at $\lambda = -2i$). Here $|y^* G'(\lambda) x| = 1$, $B_2(\lambda) = 2\sqrt{5}$,
  and every $*$-palindromic perturbation $\Delta A_0 + z \Delta A_1$ ($\Delta A_1 = \Delta A_0^*$)
  in the unit ball satisfies $|y^* (\Delta A_0 + 2i \Delta A_1) x| \le 3$, so
  $\kappa^{\mathrm{pal}_*}(2i, G) \le 3 < \sqrt{10} = \frac{1}{\sqrt{2}} \frac{B_2(2i)}{|y^* G'(2i) x|}$.
- **Formalization**: `scond_tPal_bounds` in `Papers/arxiv_2509_21101/TPalindromic.lean` proves
  the universal lower bound with factor $\frac{1}{2}$, and
  `one_div_pi_palB2_div_le_scond_starPal`, `scond_starPal_bounds`,
  `one_div_pi_ucond_le_scond_starPal` (along with the weaker `quarter_*` corollaries) in
  `Papers/arxiv_2509_21101/StarPalindromic.lean` prove the universal lower bound with factor
  $\frac{1}{\pi}$.

### 5. Degree Hypothesis $d \ge 1$ for $\lambda \neq 0$ Equality Criteria in Theorems 3.5, 3.8, 3.10, and Corollary 3.7

- **Observation**: The $\lambda \neq 0$ equality characterizations in Theorems 3.5, 3.8, 3.10, and
  Corollary 3.7 require $d \ge 1$ (`hd : 1 ≤ d`). When $d = 0$ (constant polynomial part), the
  $\lambda^k$ ($k \ge 1$) phase constraints are absent, so $\kappa^{\mathbb{S}}(\lambda, G) =
  \kappa(\lambda, G)$ can hold even when $\lambda \notin \mathbb{R}$ (or $x^T y \neq 0$).
- **Formalization**: `scond_herm_eq_ucond_iff`, `scond_sherm_eq_ucond_iff`,
  `scond_starEven_eq_ucond_iff`, `scond_starOdd_eq_ucond_iff`
  (`Papers/arxiv_2509_21101/HermitianStructures.lean`), `scond_tEven_eq_ucond_iff`
  (`Papers/arxiv_2509_21101/TAlternating.lean`), and `scond_tPal_eq_ucond_iff`
  (`Papers/arxiv_2509_21101/TPalindromic.lean`) include the explicit hypothesis `hd : 1 ≤ d`.

### 6. Cone, Subspace, and Unit-Ball Hypotheses in Eq. (2.7) and Lemma 3.1 (`RitPS25.tex:318-321, 397-403`)

- **Source statement (`RitPS25.tex`, Eq. (2.7) & Lemma 3.1)**:
  1. Equation (2.7) eliminates the $\varepsilon \to 0^+$ limit from Definition 2.2 for an
     arbitrary subset $\mathbb{S} \subseteq (\mathbb{C}^{n,n})^{d+m+1}$.
  2. Lemma 3.1 is stated for an arbitrary subset $\mathbb{S} \subseteq (\mathbb{C}^{n,n})^{d+m+1}$
     and omits the norm constraint $\|\Delta_{A_k}\|_2 \le 1$, $\|\Delta_{E_j}\|_2 \le 1$ from
     the lemma statement (while using it in the proof at `RitPS25.tex:423-424`).
- **Observation**:
  1. Eliminating $\varepsilon \to 0^+$ in Eq. (2.7) requires $\mathbb{S}$ to be a real cone
     ($0 \in \mathbb{S}$ and $r \cdot \mathbb{S} \subseteq \mathbb{S}$ for $r > 0$), which
     holds for `Set.univ` and every Table 1 structure class.
  2. In Lemma 3.1, both the $\mathbb{R}$-linear subspace hypothesis on $\mathbb{S}$ and the
     unit-ball bound $\|\Delta G\|_{2,\infty} \le 1$ (`dG.InUnitBall`) in the witness condition
     are mathematically necessary. Dropping the unit-ball constraint falsifies Lemma 3.1 even
     on a 1D real subspace: for $G(z) = \mathrm{diag}(z, 1)$ at $\lambda = 0$ with
     $x = y = e_1$ and $\mathbb{S} = \mathbb{R} \cdot \left(\begin{bmatrix} 1 & 2 \\ 0 & 0 \end{bmatrix}, 0\right)$,
     there exists $\Delta G \in \mathbb{S}$ with $\Delta A_0 x = y$ (namely $\|\Delta A_0\|_2 = \sqrt{5} > 1$),
     yet $\kappa^{\mathbb{S}}(0, G) = \frac{1}{\sqrt{5}} \neq 1 = \kappa(0, G)$.
- **Formalization**: `scond_eq_scondVar` (`Papers/arxiv_2509_21101/ImplicitReduction.lean`)
  assumes `IsRealCone S`, and `scond_eq_ucond_iff` and `scond_zero_eq_ucond_iff`
  (`Papers/arxiv_2509_21101/EqualAndSymmetric.lean`) assume `IsRealSubspace S` and include
  `dG.InUnitBall` on the right-hand side.

## Source & Attribution

- **Title**: On structured condition number of rational matrix functions
- **Authors**: Ritwik Prabin Kalita, Anshul Prajapati, Punit Sharma
- **Identifier**: `arXiv:2509.21101v1` (`arXiv:2509.21101`, <https://arxiv.org/abs/2509.21101>)
- **Copyright**: Copyright (c) 2025 the author(s).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranty Disclaimer**: Provided as-is without warranties of any kind under Section 5 of the
  CC BY 4.0 legal code.
- **Adaptation & Non-Endorsement**: This Lean 4 formalization is an independent adapted work
  translating the definitions, theorem statements, proofs, and repaired bounds of the source paper
  into Lean 4; no endorsement by the original authors is implied.

## Scope & Module Overview

All declarations live inside `namespace Papers.arxiv_2509_21101` across the modules in
`Papers/arxiv_2509_21101/`:

- **`Papers/arxiv_2509_21101/Basic.lean`**: Rational matrix functions
  $G(z) = \sum_{k=0}^d z^k A_k + \sum_{j=1}^m w_j(z) E_j$ (`RationalMatrixFunction`), evaluation and
  derivative (`RationalMatrixFunction.eval`, `RationalMatrixFunction.derivEval`), simple
  eigentriplets and standing assumption `SatisfiesAssumption` (Assumption 2.1), non-vanishing
  sensitivity denominator (`inner_derivEval_ne_zero_of_isSimpleEigenvalue`), all ten matrix symmetry
  structures from Table 1, and structured and unstructured normwise eigenvalue condition numbers
  (`scond`, `scondVar`, `ucond`, Definition 2.2).
- **`Papers/arxiv_2509_21101/StructuredMapping.lean`**: Structured rank-one mapping lemmas for
  symmetric, skew-symmetric, Hermitian, and skew-Hermitian matrices (Lemma 2.4), simultaneous
  transpose/conjugate-transpose mapping lemmas (Lemma 2.5), and the characterization of the
  structured bilinear image $\mathcal{M}_S(x, y)$ across all five matrix classes (Theorem 3.2).
- **`Papers/arxiv_2509_21101/ImplicitReduction.lean`**: Implicit-function reduction proving that
  the Definition 2.2 perturbed-eigenvalue limit `scond` equals the first-order variational formula
  `scondVar` on any real cone (`scond_eq_scondVar`), the universal comparison `scond_le_ucond`,
  the closed-form unstructured formula (`ucond_eq`, Theorem 2.3), and `ucond_pos`.
- **`Papers/arxiv_2509_21101/EqualAndSymmetric.lean`**: General equality criterion
  $\kappa^{\mathbb{S}}(\lambda, G) = \kappa(\lambda, G)$ for real-linear perturbation subspaces
  (Lemma 3.1), exact formula for symmetric RMFs (Theorem 3.3), exact formula and equality
  characterization for skew-symmetric RMFs (Theorem 3.4), and the $\frac{2}{\pi}$ complex-sign
  averaging lemma (`exists_signs_norm_sum_ge_two_div_pi`).
- **`Papers/arxiv_2509_21101/HermitianStructures.lean`**: Equality characterization and universal
  lower bound $\frac{2}{\pi}\kappa(\lambda, G) \le \kappa^{\mathrm{Herm}}(\lambda, G)$ (with
  $\frac{1}{2}$ corollary) for Hermitian RMFs (Theorem 3.5), exact formulas via the $iG$ and
  $z \mapsto iz$ reductions for skew-Hermitian, $*$-even, and $*$-odd RMFs (Theorem 3.6), and
  their equality criteria and $\frac{2}{\pi}$ (and $\frac{1}{2}$) lower bounds (Corollary 3.7).
- **`Papers/arxiv_2509_21101/TAlternating.lean`**: Exact formulas and equality criteria for
  $T$-even RMFs (Theorem 3.8) and $T$-odd RMFs (Theorem 3.9, including the full $\lambda = 0$
  characterization).
- **`Papers/arxiv_2509_21101/TPalindromic.lean`**: Equality criterion, $\lambda = 0$ formula, and
  two-sided bounds $\frac{1}{2} B_1(\lambda)/|y^* G'(\lambda) x| \le
  \kappa^{\mathrm{pal}_T}(\lambda, G) \le B_1(\lambda)/|y^* G'(\lambda) x|$ for $T$-palindromic
  RMFs (`scond_tPal_bounds`, Theorem 3.10), plus the weight comparison helper
  `unstrWeightSum_le_palB2` used in `StarPalindromic.lean`.
- **`Papers/arxiv_2509_21101/StarPalindromic.lean`**: Equality criterion and two-sided bounds
  $\frac{1}{\pi} B_2(\lambda)/|y^* G'(\lambda) x| \le \kappa^{\mathrm{pal}_*}(\lambda, G) \le
  B_2(\lambda)/|y^* G'(\lambda) x|$ (`one_div_pi_palB2_div_le_scond_starPal`,
  `scond_starPal_bounds`, Theorem 3.11) and $\frac{1}{\pi}\kappa(\lambda, G) \le
  \kappa^{\mathrm{pal}_*}(\lambda, G)$ (`one_div_pi_ucond_le_scond_starPal`, Remark 3.12), plus
  the weaker `quarter_*` corollaries.
- **`Papers/arxiv_2509_21101/ErrataCounterexamples.lean`**: Machine-checked counterexamples on
  canonical `RationalMatrixFunction` carriers witnessing the bound and boundary refinements
  documented in `## Formalization Notes`.
