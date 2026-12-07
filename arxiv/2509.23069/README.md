# Formalization of *Every cutoff profile is possible* (`arXiv:2509.23069`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lucas Teyssier, *"Every cutoff profile is possible"* (`arXiv:2509.23069`, *Electronic Journal of Probability*, 2026, DOI `https://doi.org/10.1214/26-ejp1541`), based on the compiled source `main.tex`.

## Scope

- **Axiomatic foundation**: Every proved lemma, proposition, theorem, and counterexample in `Papers/arxiv-2509.23069/` and `PaperLib/Probability/MixingCutoff/SeparationDistance.lean` is verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero megatheorems** and zero `sorry`s.
- **Coverage**: All definitions, remarks, lemmas, propositions, and theorems across Sections 1–4 of `main.tex` (including Proposition 4.2, whose proof is omitted in the paper, and the Section 4.2 conjugacy-invariant random walk on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$) are proved in `namespace Papers.arxiv_2509_23069`.
- **Open problems & conjectures (Section 5)**: The formal open problems on the separation distance of random transpositions on $\mathfrak{S}_n$ (Question 5.2 and Conjecture 5.3, `main.tex:927-949`) are defined as paper-independent `Prop` predicates (`ProbabilityTheory.RandomTranspositionMinLikelihoodConjecture`, `ProbabilityTheory.RandomTranspositionSeparationConjecture`, and `ProbabilityTheory.RandomTranspositionContSeparationConjecture`) in `PaperLib.Probability.MixingCutoff.SeparationDistance`, accompanied by unconditional $\mathfrak{S}_2$ evaluations, conditional minimum-likelihood reduction and cutoff consequences, and unconditional total-variation realizations of the Gumbel cutoff profile at the $\frac{1}{2} n (\log n + c)$ scale under standard Lean axioms. Qualitative commentary questions (Questions 5.1, 5.4, and 5.5, `main.tex:909-911, 953-959`) are documented in the source inventory below.
- **Statement notes**: Minor boundary-index and parameter-range discrepancies in intermediate statements (none affecting the main theorems) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Formalization Notes

The notes below record minor statement discrepancies, boundary-index conventions, and typographical slips encountered in `main.tex` (`arXiv:2509.23069`, Lucas Teyssier, *"Every cutoff profile is possible"*, *Electronic Journal of Probability*, 2026, DOI `10.1214/26-ejp1541`), together with compiling counterexamples on the paper's canonical carriers and the corresponding amended statements proved under standard Lean axioms inside `namespace Papers.arxiv_2509_23069`.

None of these items affect the main theorems of the paper (Theorems 1.6/3.11, 1.7/3.10, and 4.3, and Propositions 3.8 and 4.1), whose conclusions hold in full generality as stated.

---

### 1. Shift Parameter Sign in Scaling-Triplet Equivalence (Section 1.2, Remark 1.4, `main.tex:316-324`)

- **Source location**: Remark 1.4 (`main.tex`, lines 316–324, specifically lines 317–322).
- **Source statement**: Two continuous-time scaling triplets $((t_{1,n}), (w_{1,n}), p_1)$ and $((t_{2,n}), (w_{2,n}), p_2)$ are declared equivalent via "there exist $\alpha, \beta \in \mathbb{R}_+^*$ such that (1) $p_2(\alpha c + \beta) = p_1(c)$ for every $c \in \mathbb{R}$, (2) $w_{1,n} = (\alpha + o(1))w_{2,n}$, (3) $t_{1,n} = t_{2,n} + (\beta + o(1))w_{2,n}$ as $n \to \infty$."
- **Note**: Restricting the shift limit $\beta$ to $\mathbb{R}_+^* = (0, \infty)$ excludes $\beta = 0$ (needed for reflexivity, since $(t_{1,n} - t_{1,n}) / w_{1,n} = 0$) and $\beta < 0$ (needed for symmetry, since swapping the two triplets sends $\beta$ to $-\beta / \alpha < 0$).
- **Compiling counterexamples** ([`ScalingTriplets.lean`](Papers/arxiv_2509_23069/ScalingTriplets.lean)):
  - `Papers.arxiv_2509_23069.not_scalingTripletEquivPosShift_self`: for every $(t, w, p) \in \mathrm{CTST}$, the literal $\beta > 0$ relation `ScalingTripletEquivPosShift` fails reflexivity.
  - `Papers.arxiv_2509_23069.not_equivalence_scalingTripletEquivPosShift_on_ctst`: `ScalingTripletEquivPosShift` is not an equivalence relation on $\mathrm{CTST}$ (witnessed on `isContTimeScalingTriplet_logisticCutoffProfile`).
- **Formalized repair** ([`ScalingTriplets.lean`](Papers/arxiv_2509_23069/ScalingTriplets.lean)): Allowing $\alpha > 0$ and $\beta \in \mathbb{R}$ (`ScalingTripletEquiv`, i.e. $w_{1,n} / w_{2,n} \to \alpha$, $(t_{1,n} - t_{2,n}) / w_{2,n} \to \beta$, and $p_2(\alpha c + \beta) = p_1(c)$) defines an equivalence relation on $\mathrm{CTST}$ (`equivalence_scalingTripletEquiv_on_ctst`) that characterizes invariance and uniqueness of continuous-time cutoff profiles (`HasCTMCCutoffProfile.of_scalingTripletEquiv` and `HasCTMCCutoffProfile.scalingTripletEquiv`).

---

### 2. Boundary Case $\ell_1 = 1$ in Fruit Return Time and Stationary Concentration (Section 3.1, Proposition 3.2, `main.tex:523-551`)

- **Source location**: Proposition 3.2 (`main.tex`, lines 523–551; proof step at line 534).
- **Source statement**: For every $(k, \boldsymbol{\ell}, \boldsymbol{\rho}) \in \mathcal{P}$, there exists $\varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0)$, $\mathbb{E}_z(T_z^+) \le 1 + 2\varepsilon$, $\pi^{(\varepsilon)}(z) \ge 1 - 2\varepsilon$, $\mathbb{P}_z(X_t = z) \ge 1 - 4\varepsilon$, and $\mathbb{P}_x(X_t = z) \ge \mathbb{P}_x(T_z \le t) - 4\varepsilon$.
- **Note**: The parameter class $\mathcal{P}$ (`main.tex:399-401`) permits $\ell_1 = 1$. When $\ell_1 = 1$, branch $1$ has no internal vertices and transitions directly from $z$ to the top of the trunk $x_{\ell_0}$ with probability $\varepsilon \rho_1$ (`main.tex:445`), from which the chain climbs branch $i \ge 2$ of length $\ell_i \ge 2$ with probability $(1 - \varepsilon)\rho_i$, yielding $\mathbb{P}_z(T_z^+ = 1 + \ell_i) \ge \varepsilon \rho_1 (1 - \varepsilon)^{\ell_i} \rho_i$ rather than $\mathbb{P}_z(T_z^+ \ge 3) = \varepsilon^2$ (`main.tex:534`). Thus $\mathbb{E}_z(T_z^+) = 1 + \varepsilon (1 + \rho_1 \sum_{i=2}^k \rho_i \ell_i) + O(\varepsilon^2)$, whose linear coefficient exceeds $2$ whenever $\rho_1 \sum_{i=2}^k \rho_i \ell_i > 1$ (for instance $(k, \boldsymbol{\ell}, \boldsymbol{\rho}) = (2, (100, 1, 100), (1/2, 1/2)) \in \mathcal{P}$, where the coefficient is $26$).
- **Compiling counterexamples** ([`FITHitting.lean`](Papers/arxiv_2509_23069/FITHitting.lean)):
  - `Papers.arxiv_2509_23069.not_forall_isFITParams_fitMeanReturnFruit_le`
  - `Papers.arxiv_2509_23069.not_forall_isFITParams_fitStationary_fruit_ge`
  - `Papers.arxiv_2509_23069.not_forall_isFITParams_fitLaw_fruit_ge`
  - `Papers.arxiv_2509_23069.not_forall_isFITParams_fitLaw_fruit_ge_hit_sub`
- **Formalized repairs** ([`FITHitting.lean`](Papers/arxiv_2509_23069/FITHitting.lean)):
  1. Adding $2 \le \ell_1$ restores all four literal constants $1 + 2\varepsilon$, $1 - 2\varepsilon$, and $4\varepsilon$ (`exists_eps_fitReturn_and_stationary_of_two_le_ell_one`).
  2. Unconditionally for all weak/strict FIT parameters (including $\ell_1 = 1$) and all $\varepsilon \in (0, 1 / (8\ell_0 + 8))$, explicit linear-in-$\ell_0$ bounds with $(4\ell_0 + 2)\varepsilon$ and $(8\ell_0 + 4)\varepsilon$ hold (`fitMeanReturnFruit_le_linear`, `one_sub_linear_le_fitStationary_fruit`, `one_sub_linear_le_fitLaw_fruit`, `fitLaw_hit_sub_linear_le_fitLaw_fruit`), which suffice for all downstream mixing results since $\varepsilon \to 0$ at fixed $(k, \boldsymbol{\ell}, \boldsymbol{\rho})$.

---

### 3. Strict Equality $W(f) = L(f)$ in Bounded-Window Parameter Realization (Section 3.4, Lemma 3.7, `main.tex:699-713`)

- **Source location**: Lemma 3.7 (`main.tex`, lines 699–713).
- **Source statement**: For every $f \in \mathcal{B} = \{f \in \mathcal{A} \mid W(f) \le L(f)\}$, there exists $(k, \boldsymbol{\ell}, \boldsymbol{\rho}) \in \mathcal{P}$ such that $f = F_{(k, \boldsymbol{\ell}, \boldsymbol{\rho})}$.
- **Note**: For any $(k, \boldsymbol{\ell}, \boldsymbol{\rho}) \in \mathcal{P}$ (`main.tex:399-401`), $\ell_k \le \ell_0$ and $\ell_1 \ge 1$, while $F_{(k, \boldsymbol{\ell}, \boldsymbol{\rho})}$ has $L(F) = \ell_0 + \ell_1 - 1$ and $M(F) = \ell_0 + \ell_k - 1$, hence $W(F) = \ell_k - \ell_1 \le \ell_0 - 1 \le L(F) - 1$, i.e. $W(F) + 1 \le L(F)$. In the proof (`main.tex:703-707`), the first integer $t_k$ with $f(t_k) = 0$ is $M(f) + 1$, so setting $\ell_0 = L(f)$ and $\ell_k = t_k - L(f) = W(f) + 1$ yields $\ell_k = \ell_0 + 1 > \ell_0$ on the boundary $W(f) = L(f)$. For example, $f = (1, 1, 1/2, 0, 0, \dots)$ belongs to $\mathcal{B}$ with $L(f) = 1$, $M(f) = 2$, and $W(f) = 1$, yet cannot equal $F_{(k, \boldsymbol{\ell}, \boldsymbol{\rho})}$ for any $(k, \boldsymbol{\ell}, \boldsymbol{\rho}) \in \mathcal{P}$.
- **Compiling counterexamples** ([`BoundedWindow.lean`](Papers/arxiv_2509_23069/BoundedWindow.lean)):
  - `Papers.arxiv_2509_23069.windowLength_add_one_le_plateauEnd_of_isFITParams`
  - `Papers.arxiv_2509_23069.isBoundedWindowProfile_boundedWindowBoundaryCounterexample`
  - `Papers.arxiv_2509_23069.not_exists_isFITParams_boundedWindowBoundaryCounterexample`
  - `Papers.arxiv_2509_23069.not_forall_isBoundedWindowProfile_exists_isFITParams`
- **Formalized repairs** ([`BoundedWindow.lean`](Papers/arxiv_2509_23069/BoundedWindow.lean) and [`FITMixing.lean`](Papers/arxiv_2509_23069/FITMixing.lean)):
  1. Relaxing $\ell_i \le \ell_0$ by one step to $\ell_i \le \ell_0 + 1$ (`IsWeakFITParams`, under which the entire FIT chain and mixing theory holds verbatim) realizes every $f \in \mathcal{B}$ with $\ell_0 = L(f)$ (`exists_isWeakFITParams_fitTargetProfile_eq`), preserving Proposition 3.8 on all of $\mathcal{B}$ (`exists_markovChain_seq_natProfileSupDist_tendsto`, including `exists_markovChain_seq_boundedWindowBoundaryCounterexample`).
  2. Within the strict class $\mathcal{P}$ (`IsFITParams`), $f \in \mathcal{A}$ is realizable if and only if $W(f) + 1 \le L(f)$ (`exists_isFITParams_fitTargetProfile_eq_iff`).

---

### 4. Submultiplicativity Argument Typo in Remark 3.9 (Section 3.4, `main.tex:729-731`)

- **Source location**: Remark 3.9 (`main.tex`, line 730).
- **Source statement**: "by submultiplicativity of the distance to stationarity, we have $\mathrm{d}(t) \le 2 \mathrm{d}(t)^2$ for any $t \ge 0$, see [LP17, Section 4.7]."
- **Note**: The left-hand argument omits the factor $2$: Levin and Peres (*Markov Chains and Mixing Times*, 2nd ed., 2017, Lemma 4.11 / Eq. (4.20) in Section 4.7) establish $\bar{d}(s + t) \le \bar{d}(s)\bar{d}(t)$ where $\mathrm{d}(t) \le \bar{d}(t) \le 2\mathrm{d}(t)$, giving $\mathrm{d}(s + t) \le 2 \mathrm{d}(s)\mathrm{d}(t)$ and at $s = t$ the doubling bound $\mathrm{d}(2t) \le 2 \mathrm{d}(t)^2$. (Indeed, at any $t$ with $\mathrm{d}(t) \in (0, 1/2)$, $\mathrm{d}(t) > 2\mathrm{d}(t)^2$.)
- **Formalized statements** ([`FITMixing.lean`](Papers/arxiv_2509_23069/FITMixing.lean)): Both `maxTvDist_add_le_two_mul` ($\mathrm{d}(s + t) \le 2\mathrm{d}(s)\mathrm{d}(t)$) and `maxTvDist_two_mul_le_two_mul_sq` ($\mathrm{d}(2t) \le 2\mathrm{d}(t)^2$), together with the resulting exponential decay when $\mathrm{d}(t_0) < 1/2$ (`exists_pos_maxTvDist_le_exp_of_lt_half`) and the non-realizability witness refuting Proposition 3.8 without $W(f) \le L(f)$ (`not_exists_markovChain_seq_longLowPlateauCounterexample`).

---

### 5. Initial Index Threshold $n \ge 8$ vs. $n \ge 1619$ in Uncountable Windows (Section 4.1, `main.tex:812-815`)

- **Source location**: Section 4.1 (`main.tex`, lines 812 and 815).
- **Source statement**: For $n \ge 8$, set $\ell_0 = n$, $k^{(n)} = \lfloor \ln \ln n \rfloor$, $\ell_i = \lfloor n^{i/(k+1)} \rfloor$, and $\rho_i = 1/k$ for $1 \le i \le k$.
- **Note**: For $8 \le n \le 15$, $\ln \ln n < 1$ so $k^{(n)} = 0$ (making $1/k^{(n)}$ division by zero and leaving zero branches); for $16 \le n \le 1618$, $1 \le \ln \ln n < 2$ so $k^{(n)} = 1$, whereas $\mathcal{P}$ (`main.tex:399`) requires $k \ge 2$. Because $e^{e^2} \approx 1618.178$, the exact threshold for $k^{(n)} \ge 2$ (and strict monotonicity $\ell_1 < \dots < \ell_k \le n$) is $n \ge 1619$.
- **Compiling counterexamples and sharp threshold** ([`UncountableWindows.lean`](Papers/arxiv_2509_23069/UncountableWindows.lean)):
  - `Papers.arxiv_2509_23069.uncountableBranchCount_eight`, `not_isFITParams_uncountable_eight`
  - `Papers.arxiv_2509_23069.uncountableBranchCount_sixteen`, `not_isFITParams_uncountable_sixteen`
  - `Papers.arxiv_2509_23069.uncountableBranchCount_1618`, `not_isFITParams_uncountable_1618`
  - `Papers.arxiv_2509_23069.not_forall_ge_eight_isFITParams_uncountable`
  - `Papers.arxiv_2509_23069.isFITParams_uncountable` (proving $(k^{(n)}, \boldsymbol{\ell}^{(n)}, \boldsymbol{\rho}^{(n)}) \in \mathcal{P}$ for all $n \ge 1619$) and `tendsto_uncountableWindowTvDist` (proving Proposition 4.1 as $n \to \infty$).

---

### 6. Dyadic Block Specification, Step Normalization, and Variable Typo in Nested Windows (Section 4.3, `main.tex:851-868`)

- **Source location**: Section 4.3 (`main.tex`, lines 851–868).
- **Source statement**: With $L = \lfloor \ln \ln n \rfloor$ and $k = 2^{L+1}$, line 851 sets "For $2 \le q \le L$, and $L 2^{1-q} \le i \le L 2^{2-q}$ set $m_i = \lceil n^{1/q} 2^{1-q} \rceil$", and Proposition 4.2 (`main.tex:861-867`) states that $2^q(\mathrm{d}^{(n)}(\lfloor 3n + c n^{1/q} \rfloor) - 1/2)$ converges to $2$ ($c \le -1$), $(1 - x)$ ($-1 < c < 0$), $0$ ($c = 0$), $(-1 - x)$ ($0 < c < 1$), and $-2$ ($c \ge 1$).
- **Discrepancies**:
  1. *Block bounds $L 2^{1-q} \le i \le L 2^{2-q}$*: instead of partitioning $\{1, \dots, k/2\} = \{1, \dots, 2^L\}$ into dyadic blocks of size $2^{L+1-q}$, multiplying by $L$ instead of $2^L$ leaves $\{q \mid 2 \le q \le L\}$ empty when $L < 2$ ($8 \le n \le 1618$), leaves all indices $L < i \le 2^L$ uncovered for every $L \in \mathbb{N}$, and creates overlapping blocks with distinct step sizes (e.g. at $n = 2^{84}$ where $L = 4$, index $i = 2$ satisfies both $q = 2$ and $q = 3$).
  2. *Step normalization $2^{1-q}$ vs. $2^{q - L - 1}$*: on the dyadic block $B_q = (2^{L+1-q}, 2^{L+2-q}]$ of cardinality $|B_q| = 2^{L+1-q} = k \cdot 2^{-q}$, each step must have size $\lceil n^{1/q} / |B_q| \rceil = \lceil n^{1/q} 2^{q - L - 1} \rceil$ so that traversing $B_q$ spans $n^{1/q}$ steps; the unnormalized factor $2^{1-q}$ spans $\asymp 2^{L+2-2q} n^{1/q} \gg n^{1/q}$ steps as $L \to \infty$, changing the $q = 2, c = 1/2$ rescaled limit from $-3/2$ to $-1$.
  3. *Unbound variable $x$*: lines 863 and 865 write $(1 - x)$ and $(-1 - x)$ for $(1 - c)$ and $(-1 - c)$.
- **Compiling counterexamples and repaired proof** ([`NestedWindows.lean`](Papers/arxiv_2509_23069/NestedWindows.lean)):
  - Block-coverage and overlap counterexamples: `not_exists_inLiteralNestedBlock_of_lt_two`, `not_exists_inLiteralNestedBlock_two_pow`, `nestedLevel_two_pow_84`, `inLiteralNestedBlock_four_two_two`, `inLiteralNestedBlock_four_three_two`, `literalUnnormalizedStep_conflict_two_pow_84`.
  - Unnormalized-step counterexample: `not_tendsto_unnormalizedWindowTvDist_two_half`.
  - Repaired dyadic construction (`nestedStep`, `nestedLengths`, `nestedTargetLimit`): `isFITParams_nested` (valid in $\mathcal{P}$ for all $n \ge 8$) and `tendsto_nestedWindowTvDist` (complete proof of Proposition 4.2 for all $q \ge 2$ and $c \in \mathbb{R}$).

---

### 7. First Knot-Interval Index $i = 0$ in Piecewise-Affine Profiles (Section 4.4, Eq. (4.4), `main.tex:877-884`)

- **Source location**: Section 4.4, Eq. (4.4) (`main.tex`, lines 877–884).
- **Source statement**: For $\boldsymbol{q} = (q_0, q_1, \dots, q_k) \in \mathcal{E}_k$, Eq. (4.4) defines $a(x) = 1 - \frac{i}{k} - \frac{1}{k}\frac{x - q_i}{q_{i+1} - q_i}$ "if $q_i \le x < q_{i+1}$ for some $1 \le i \le k - 1$", and line 884 notes "$a(q_i) = 1 - i/k$ for $1 \le i \le k$."
- **Note**: Because the tuple starts at $q_0$, the subintervals partitioning $[q_0, q_k)$ are $[q_i, q_{i+1})$ for $0 \le i \le k - 1$; writing $1 \le i \le k - 1$ omits the first subinterval $[q_0, q_1)$ (where $a$ interpolates from $a(q_0) = 1$ to $a(q_1) = 1 - 1/k$, leaving $[q_0, q_1)$ uncovered by all three case guards and completely empty in the third branch when $k = 1$).
- **Compiling counterexamples and amended definition** ([`PiecewiseAffine.lean`](Papers/arxiv_2509_23069/PiecewiseAffine.lean)):
  - `Papers.arxiv_2509_23069.not_inLiteralPiecewiseCases_of_mem_first_Ico` and `not_inLiteralPiecewiseCases_knot_zero`: prove that for every $k \ge 1$ and $\boldsymbol{q} \in \mathcal{E}_k$, the literal $1 \le i \le k - 1$ case guards leave $[q_0, q_1)$ (and in particular $x = q_0$) uncovered.
  - `Papers.arxiv_2509_23069.not_continuous_literalOmittedZeroPiecewiseAffineProfile` and `not_isContCutoffProfile_literalOmittedZeroPiecewiseAffineProfile`: prove that evaluating the $1 \le i \le k - 1$ branch sum literally fails continuity at $x = q_0$ (hence membership in $\mathcal{D}$) for every $k \ge 1$ and $\boldsymbol{q} \in \mathcal{E}_k$.
  - `Papers.arxiv_2509_23069.ratPiecewiseAffineProfile`: indexes subintervals by `i : Fin k` ($0 \le i \le k - 1$, `ratPiecewiseAffineProfile_of_mem_Ico`) and knots by `j : Fin (k + 1)` ($0 \le j \le k$, `ratPiecewiseAffineProfile_knot`), ensuring continuity and membership in $\mathcal{D}$ for every $k \ge 1$ (`isContCutoffProfile_ratPiecewiseAffineProfile`).

---

### 8. Fixed-Index Step-$0$ Bound in Eq. (4.6) Before Interleaving (Section 4.4, `main.tex:890-893`)

- **Source location**: Section 4.4, Eq. (4.6) (`main.tex`, lines 890–893).
- **Source statement**: "By Theorem 1.7, for each $(m, n) \in (\mathbb{N}^*)^2$ there exists a Markov chain $(X_t^{(m, n)})_{t \ge 0}$ such that $\sup_{c \in \mathbb{R} : t_n + c w_n \in \mathbb{N}} |\mathrm{d}^{(m, n)}(t_n + c w_n) - a_m(c)| \le 2^{-(m + n)}$."
- **Note**: Theorem 1.7 is asymptotic as $n \to \infty$ (where $-t_n / w_n \to -\infty$ so $a_m(-t_n / w_n) \to 1$), whereas Eq. (4.6) quantifies universally over *every* $(m, n) \in (\mathbb{N}^*)^2$ at the original fixed scale $(t_n, w_n)$. At $c_1 = -t_1 / w_1$, we have $t_1 + c_1 w_1 = 0 \in \mathbb{N}$, and for *every* finite nonempty state space $S$, matrix $P$, and probability distribution $\pi$, the step-$0$ worst-case total-variation distance satisfies $\mathrm{d}(0) \in \{0\} \cup [1/2, 1]$. By uniform density of $\mathcal{L}$ in $\mathcal{D}$, any enumeration $(a_m)$ of $\mathcal{L}$ has infinitely many $m \ge 2$ with $a_m(-t_1 / w_1) \in (3/20, 7/20)$, forcing $|\mathrm{d}(0) - a_m(-t_1 / w_1)| \ge 3/20 > 1/8 \ge 2^{-(m+1)}$ at $n = 1$.
- **Compiling counterexamples and proof of Theorem 4.3** ([`UniversalChain.lean`](Papers/arxiv_2509_23069/UniversalChain.lean)):
  - `Papers.arxiv_2509_23069.maxTvDist_zero_eq_zero_or_half_le`: proves $\mathrm{d}(0) = 0 \vee 1/2 \le \mathrm{d}(0)$ for every finite nonempty Markov chain.
  - `Papers.arxiv_2509_23069.not_forall_exists_markovChain_scaledNatProfileSupDist_le_pow_at_fixed_index`: refutes Eq. (4.6) at a fixed index for every $(t_1, w_1)$ with $w_1 > 0$ and every enumeration of $\mathcal{L}$.
  - `Papers.arxiv_2509_23069.exists_universal_markovChain_seq_subseq_tendsto`: proves Theorem 4.3 (`main.tex:895-900`) verbatim without altering its statement by interleaving the per-profile asymptotic sequences $Y^{(m, N)}$ from Theorem 1.7 via $X^{(N)} := Y^{((N.\mathrm{unpair}).1, N)}$.

## Source & Attribution

- **Title**: *Every cutoff profile is possible*
- **Author(s)**: Lucas Teyssier
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2509.23069 (`arXiv:2509.23069v1`); DOI: https://doi.org/10.1214/26-ejp1541; *Electronic Journal of Probability* (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2509.23069.lean`](Papers/arxiv_2509_23069/) | Top-level umbrella re-exporting all 11 modules of `Papers.arxiv_2509_23069`. |
| [`ScalingTriplets.lean`](Papers/arxiv_2509_23069/ScalingTriplets.lean) | Sections 1.1–1.2 & 3.5 infrastructure: `HasDiscreteChainCutoff` (equivalence with `ProbabilityTheory.HasCutoff`), `IsCutoffProfile`, `IsContCutoffProfile`, `IsDiscTimeScalingTriplet`, `IsContTimeScalingTriplet`, `HasCTMCCutoffProfile`, `ScalingTripletEquiv` (equivalence relation, invariance, uniqueness, and Remark 1.4 positive-shift disproof), `IsErgodicGenerator`, and rate-$1$ Poisson uniformization (`P - 1`). |
| [`FITChain.lean`](Papers/arxiv_2509_23069/FITChain.lean) | Section 2: strict and weak FIT parameter tuples (`IsFITParams`, `IsWeakFITParams`), finite state space `FITState`, transition matrix `fitMatrix`, row-stochasticity, irreducibility, aperiodicity, primitivity, unique stationary probability distribution `fitStationary`, Markov kernel `fitKernel`, Dirac path law `fitLaw`, and fruit entrance/return times `fitHitFruit`, `fitReturnFruit`. |
| [`FITHitting.lean`](Papers/arxiv_2509_23069/FITHitting.lean) | Sections 3.1–3.2: Kac stationary-return formula, Lemma 3.1 (`exists_sup'_fitMeanHitFruit_le`), Proposition 3.2 ($\ell_1 = 1$ counterexamples, $2 \le \ell_1$ literal-constant theorem `exists_eps_fitReturn_and_stationary_of_two_le_ell_one`, and unconditional linear-in-$\ell_0$ bounds), and Lemma 3.4 (`exists_const_eps_fitHitFruit_bounds`). |
| [`BoundedWindow.lean`](Papers/arxiv_2509_23069/BoundedWindow.lean) | Sections 3.3–3.4: deterministic hitting PMF/CDF `fitHitPMF`, `fitHitCDF` and target profile `fitTargetProfile`, bounded-window classes `IsBoundedWindowCandidate` ($\mathcal{A}$) and `IsBoundedWindowProfile` ($\mathcal{B}$), guarded functionals `plateauEnd`, `supportEnd`, `windowLength`, and Lemma 3.7 (`W(f) = L(f) = 1` boundary counterexample and both `exists_isWeakFITParams_fitTargetProfile_eq` and `exists_isFITParams_fitTargetProfile_eq_iff`). |
| [`FITMixing.lean`](Papers/arxiv_2509_23069/FITMixing.lean) | Sections 3.3–3.4: Lemma 3.5 (`exists_const_eps_fitLaw_fruit_bounds`), Proposition 3.6 (`abs_fitMaxTvDist_sub_fitTargetProfile_le_linear`, `exists_const_eps_abs_fitMaxTvDist_sub_fitTargetProfile_le`), Proposition 3.8 (`exists_markovChain_seq_natProfileSupDist_tendsto`), and Remark 3.9 (`maxTvDist_add_le_two_mul`, `maxTvDist_two_mul_le_two_mul_sq`, `not_exists_markovChain_seq_longLowPlateauCounterexample`). |
| [`ProfileRealization.lean`](Papers/arxiv_2509_23069/ProfileRealization.lean) | Sections 1.3 & 3.5: guarded `scaledNatProfileSupDist`, explicit $3$-state rank-$1$-perturbation chain (`shortTimeMatrix`) for non-diverging $t_n = 1$, `truncatedDiscreteProfile`, Theorem 1.7 / Theorem 3.10 (`exists_markovChain_seq_scaledNatProfileSupDist_tendsto`), and Theorem 1.6 / Theorem 3.11 (`exists_ergodicCTMC_hasCTMCCutoffProfile`). |
| [`UncountableWindows.lean`](Papers/arxiv_2509_23069/UncountableWindows.lean) | Section 4.1: uncountable-window FIT family, exact parameter threshold $n \ge 1619$ (`isFITParams_uncountable`, with counterexamples at $8 \le n \le 1618$), and Proposition 4.1 (`tendsto_uncountableWindowTvDist`). |
| [`PseudoLaziness.lean`](Papers/arxiv_2509_23069/PseudoLaziness.lean) | Section 4.2: conjugacy-invariant random walk uniform on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$ (`pseudoLazyMatrix`), exact $t = 0$ and $t = 1$ TV distances, parity-projection bound `abs_pseudoLazyTvDist_sub_half_pow_le`, slow exponential decay `tendsto_pseudoLazyTvDist_floor_scale` at scale $|\mathfrak{A}_n| / |\mathcal{C}_2^{(n)}|$, and `not_hasCutoff_pseudoLazyTvDist`. |
| [`NestedWindows.lean`](Papers/arxiv_2509_23069/NestedWindows.lean) | Section 4.3: dyadic nested-window FIT family (`nestedStep`, `nestedLengths`, `isFITParams_nested` for all $n \ge 8$), disproofs of literal block bounds and unnormalized step sizes, and full proof of Proposition 4.2 (`tendsto_nestedWindowTvDist`). |
| [`PiecewiseAffine.lean`](Papers/arxiv_2509_23069/PiecewiseAffine.lean) | Section 4.4 (first half): rational knot tuples `ratIncreasingTuples` ($\mathcal{E}_k$), piecewise-affine profiles `ratPiecewiseAffineProfile` ($\mathcal{L}_k, \mathcal{L}$), omitted-$i = 0$ disproofs, uniform metric `supProfileDist` ($d_\infty$), uniform density `exists_mem_ratPiecewiseAffineUnion_supProfileDist_lt`, and enumeration `denseContCutoffProfileSeq`. |
| [`UniversalChain.lean`](Papers/arxiv_2509_23069/UniversalChain.lean) | Section 4.4 (second half) & Section 5 bridges: step-$0$ dichotomy `maxTvDist_zero_eq_zero_or_half_le` and fixed-index obstruction, Theorem 4.3 (`exists_universal_markovChain_seq_subseq_tendsto`), and Gumbel profile realizations (`isContCutoffProfile_gumbelCutoffProfile`, `exists_ergodicCTMC_gumbelCutoffProfile`, `exists_markovChain_seq_gumbelCutoffProfile`, `ctmcMaxTvDist_randomTransposition_le_of_minLikelihood`). |
| [`PaperLib/Probability/MixingCutoff/SeparationDistance.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MixingCutoff/SeparationDistance.lean) | Reusable separation-distance theory (`Matrix.separationDistFrom`, `Matrix.maxSepDist`, `Matrix.ctmcSeparationDistFrom`, `Matrix.ctmcMaxSepDist`), TV-vs-separation bounds, antitonicity, `ProbabilityTheory.gumbelCutoffProfile`, `ProbabilityTheory.randomTranspositionMatrix`, Question 5.2 & Conjecture 5.3 `Prop` definitions, conditional minimum-likelihood formula, and unconditional $\mathfrak{S}_2$ evaluations. |

## Source-to-Lean Correspondence (`main.tex`)

| Source item (`main.tex` lines) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Section 1.1 discrete cutoff (`288-294`) | `HasDiscreteChainCutoff`, `hasDiscreteChainCutoff_iff_hasCutoff` | Bridged to `ProbabilityTheory.HasCutoff`. |
| Section 1.2 $\mathcal{D}$, $\mathrm{CTST}$, CTMC cutoff profile (`304-315`) | `IsContCutoffProfile`, `IsContTimeScalingTriplet`, `IsErgodicGenerator`, `HasCTMCCutoffProfile`, `HasCTMCCutoffProfile.hasContCutoff` | Bridged to `Matrix.ctmcMaxTvDist` and `ProbabilityTheory.HasContCutoff`. |
| Remarks 1.4 & 1.5 (`316-328`) | `ScalingTripletEquiv`, `equivalence_scalingTripletEquiv_on_ctst`, `HasCTMCCutoffProfile.of_scalingTripletEquiv`, `HasCTMCCutoffProfile.scalingTripletEquiv`, `not_equivalence_scalingTripletEquivPosShift_on_ctst` | Repaired $\beta \in \mathbb{R}$ (`## Formalization Notes` §1); oscillating scales $(t_n), (w_n)$ allowed without asymptotic-equivalence restrictions. |
| Theorem 1.6 / Theorem 3.11 (`370-375`, `780-803`) | `exists_ergodicCTMC_hasCTMCCutoffProfile`, `exists_ergodicCTMC_logisticCutoffProfile` | Proved via rate-$1$ FIT Poissonization. |
| Theorem 1.7 / Theorem 3.10 (`383-388`, `739-776`) | `IsCutoffProfile`, `IsDiscTimeScalingTriplet`, `scaledNatProfileSupDist`, `exists_markovChain_seq_scaledNatProfileSupDist_tendsto`, `IsDiscTimeScalingTriplet.exists_markovChain_seq_tendsto` | Covers discontinuous $p$ and non-diverging $t_n \ge 1$ or $w_n > 0$. |
| Section 2 parameter set $\mathcal{P}$, Definitions 2.1–2.3 & Remark 2.4 (`399-500`) | `IsFITParams`, `IsWeakFITParams`, `FITState`, `fitMatrix`, `isStochasticMatrix_fitMatrix`, `isPrimitive_fitMatrix`, `fitStationary`, `fitKernel`, `fitLaw`, `fitHitFruit`, `fitReturnFruit` | Connected to `ProbabilityTheory.Kernel` and Kac's formula. |
| Lemma 3.1 (`513-521`) | `exists_fitMeanHitFruit_le`, `exists_sup'_fitMeanHitFruit_le`, `fitMeanHitFruit_le_linear` | Uniform geometric block bound $\mathbb{E}_x(T_z) \le 4\ell_0$ for small $\varepsilon$. |
| Proposition 3.2 (`523-551`) | `exists_eps_fitReturn_and_stationary_of_two_le_ell_one`, `fitMeanReturnFruit_le_linear`, `one_sub_linear_le_fitStationary_fruit`, `one_sub_linear_le_fitLaw_fruit`, `fitLaw_hit_sub_linear_le_fitLaw_fruit` | Literal $2\varepsilon, 4\varepsilon$ for $\ell_1 \ge 2$ + unconditional linear bounds (`## Formalization Notes` §2). |
| Lemma 3.4 (`560-597`) | `exists_const_eps_fitHitFruit_bounds` | Quantitative branch and root exact-time hitting bounds. |
| Section 3.3 $g, G, F$ & Lemma 3.5 (`605-658`) | `fitHitPMF`, `fitHitCDF`, `fitTargetProfile`, `exists_const_eps_fitLaw_fruit_bounds` | Branch and trunk fruit-occupancy bounds at time $t$. |
| Proposition 3.6 (`662-687`) | `abs_fitMaxTvDist_sub_fitTargetProfile_le_linear`, `exists_const_eps_abs_fitMaxTvDist_sub_fitTargetProfile_le` | Explicit bound $\lvert \mathrm{d}^{(\varepsilon)}(t) - F(t) \rvert \le (16\ell_0 + 8)\varepsilon$. |
| Section 3.4 $\mathcal{A}, \mathcal{B}, L, M, W$ & Lemma 3.7 (`691-713`) | `IsBoundedWindowCandidate`, `IsBoundedWindowProfile`, `plateauEnd`, `supportEnd`, `windowLength`, `exists_isWeakFITParams_fitTargetProfile_eq`, `exists_isFITParams_fitTargetProfile_eq_iff` | Weak realization on all of $\mathcal{B}$ and strict $\mathcal{P}$ iff $W + 1 \le L$ (`## Formalization Notes` §3). |
| Proposition 3.8 & Remark 3.9 (`715-731`) | `natProfileSupDist`, `exists_markovChain_seq_natProfileSupDist_tendsto`, `maxTvDist_add_le_two_mul`, `maxTvDist_two_mul_le_two_mul_sq`, `not_exists_markovChain_seq_longLowPlateauCounterexample` | Bounded-window realization and submultiplicativity necessity (`## Formalization Notes` §4). |
| Section 4.1 & Proposition 4.1 (`810-829`) | `uncountableBranchCount`, `uncountableLengths`, `isFITParams_uncountable`, `tendsto_uncountableWindowTvDist` | Threshold $n \ge 1619$ for $\mathcal{P}$; full limit for $\alpha \in (0, 1), c \in \mathbb{R}$ (`## Formalization Notes` §5). |
| Section 4.2 Cayley-graph pseudo-laziness (`831-843`) | `pseudoLazyMatrix`, `pseudoLazyTvDist_zero`, `pseudoLazyTvDist_one`, `abs_pseudoLazyTvDist_sub_half_pow_le`, `tendsto_pseudoLazyTvDist_floor_scale`, `not_hasCutoff_pseudoLazyTvDist` | Full proof for the uniform walk on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$ (`837`); `839` is an informal comparison with $\mathcal{C}_5^{(n)} \cup \mathcal{C}_2^{(n)}$. |
| Section 4.3 & Proposition 4.2 (`845-869`) | `nestedStep`, `nestedLengths`, `isFITParams_nested`, `nestedTargetLimit`, `tendsto_nestedWindowTvDist` | Repaired dyadic step sizes and full proof of the 5-regime limit (`## Formalization Notes` §6). |
| Section 4.4 $\mathcal{E}_k, \mathcal{L}_k, \mathcal{L}, d_\infty$ & Theorem 4.3 (`872-900`) | `ratPiecewiseAffineProfile`, `not_inLiteralPiecewiseCases_of_mem_first_Ico`, `not_continuous_literalOmittedZeroPiecewiseAffineProfile`, `supProfileDist`, `exists_mem_ratPiecewiseAffineUnion_supProfileDist_lt`, `exists_universal_markovChain_seq_subseq_tendsto` | Uniform density in $\mathcal{D}$ and universal subsequential chain (`## Formalization Notes` §§7–8). |
| Section 5 separation distance, Question 5.2 & Conjecture 5.3 (`922-949`) | `Matrix.separationDistFrom`, `Matrix.maxSepDist`, `Matrix.ctmcMaxSepDist`, `ProbabilityTheory.gumbelCutoffProfile`, `ProbabilityTheory.RandomTranspositionMinLikelihoodConjecture`, `ProbabilityTheory.RandomTranspositionSeparationConjecture`, `ProbabilityTheory.RandomTranspositionContSeparationConjecture`, `ProbabilityTheory.ctmcMaxSepDist_randomTransposition_of_minLikelihood`, `ProbabilityTheory.minLikelihood_randomTranspositions_two`, `exists_ergodicCTMC_gumbelCutoffProfile` | Open problems formalized as `Prop` predicates in `PaperLib` + $\mathfrak{S}_2$ proofs and Gumbel realizations. |
| Questions 5.1, 5.4 & 5.5 (`909-911`, `953-959`) | Qualitative open research questions (not theorem claims) | Open qualitative questions on compact symmetric spaces and restricted/vertex-transitive families. |
