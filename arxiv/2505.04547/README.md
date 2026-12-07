# Birkhoff Normal Form via Decorated Trees (`arXiv:2505.04547v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference version: Jacob Armstrong-Goodall and Yvain Bruned, *Birkhoff normal form via decorated trees*, `arXiv:2505.04547v1` (`Birkhoff_paper.tex`). Each item below identifies a mathematical formula or hypothesis in the preprint whose literal statement admits a counterexample, documents the compiling Lean counterexample, and states the sharp amended form formalized in `Papers/arxiv_2505_04547/`.

1. **Hamiltonian Taylor Integral Remainder Kernel** (`Birkhoff_paper.tex:847-852`, Section 2, Definition *Hamiltonian Taylor Expansion*)
   - *Source statement*: After expanding $g \circ F$ up to order $N$, the remainder is written with kernel $(1 - s)^{n+1} / (n+1)!$ (and upper index/shift mismatch $R_n(t)$ vs $R_{N+1}$):
     $$R_n(t) = \int_0^1 \frac{\{f, H\}^{n+1}}{(n+1)!}(1 - s)^{n+1}\,ds.$$
   - *Discrepancy*: Integrating by parts $N$ times yields the remainder kernel $(1 - s)^N / N!$ rather than $(1 - s)^{N+1} / (N+1)!$.
   - *Counterexample*: `hamiltonian_taylor_literal_remainder_counterexample` in [HamiltonianFlow.lean](Papers/arxiv_2505_04547/HamiltonianFlow.lean) on $(\mathbb{R} \times \mathbb{R}, dq \wedge dp)$ with $g(q, p) = p^2$, $F(q, p) = q$, $\gamma(s) = (0, -s)$, and $N = 1$ gives $g(\gamma(1)) - \text{poly}_1 = 1$, whereas $\int_0^1 \frac{(1-s)^2}{2!}\{g, F\}^2(\gamma(s))\,ds = \frac{1}{3} \neq 1$.
   - *Formalized repair*: `banach_hamiltonian_taylor_expansion` and `hamiltonian_taylor_expansion` in [HamiltonianFlow.lean](Papers/arxiv_2505_04547/HamiltonianFlow.lean) use remainder $\int_0^1 \frac{(1 - s)^N}{N!}\{g, F\}^{N+1}(\gamma(s))\,ds$.

2. **Sign of $F_1$ and Leading Factor $i$ in the Fourier Poisson Bracket** (`Birkhoff_paper.tex:829, 955, 978`, Sections 2–3, Poisson bracket definition and $F_1$ definition)
   - *Source statement*: The canonical Poisson bracket definition (`Birkhoff_paper.tex:829`, Section 2) writes $\{f, g\} = i \sum_{k \in \mathbb{Z}^d} (\partial_{u_k} f \partial_{\bar{u}_k} g - \partial_{u_k} g \partial_{\bar{u}_k} f)$, whereas the explicit homological computation (`Birkhoff_paper.tex:978`) omits the leading factor $i$ (aside from an extraneous sign in line 978's intermediate display that cancels against `Birkhoff_paper.tex:955`), and the $F_1$ definition (`Birkhoff_paper.tex:955`, Section 3) writes $F_1 := -H_{1,\Phi}^{\text{non-res}} = -\sum_{\mathbf{k} \in (\mathbb{Z}^d)^4} \mathcal{F}_{2,N}(\mathbf{k}) u_{k_1}\bar{u}_{k_2}u_{k_3}\bar{u}_{k_4}$.
   - *Discrepancy*: With $H_0 = \frac{i}{2}\sum_k |k|^2 |u_k|^2$, the unscaled Fourier Poisson bracket without leading $i$ (`fourierPoissonBracket`, used in `Birkhoff_paper.tex:978` and throughout Sections 3–4) satisfies $\{H_0, u_k\}_{\mathrm{Four}} = -\frac{i}{2}|k|^2 u_k$ and $\{H_0, \bar{u}_k\}_{\mathrm{Four}} = +\frac{i}{2}|k|^2 \bar{u}_k$, so $\{H_0, +H_{1,\Phi}^{\text{non-res}}\}_{\mathrm{Four}} = -H_1^{\text{non-res}}$ (matching `Birkhoff_paper.tex:983, 1024, 1185, 1547, 1828`, where $F_1 = +H_{1,\Phi}^{\text{non-res}}$), whereas `-H_{1,\Phi}^{\text{non-res}}` gives `+H_1^{\text{non-res}}`. Under the Section 2 bracket with leading $i$ (`canonicalPoissonBracket`), $\{H_0, u_k\}_{\mathrm{can}} = +\frac{1}{2}|k|^2 u_k$ and $\{H_0, \bar{u}_k\}_{\mathrm{can}} = -\frac{1}{2}|k|^2 \bar{u}_k$, giving a real result differing by factor $\pm i$ from `-H_1^{\text{non-res}}`.
   - *Counterexamples*: `eq_F1_literal_minus_sign_counterexample` (`{H_0, -H_{1,\Phi}^{\text{non-res}}}_{m_4} = i/2 \neq -i/2 = (-H_1^{\text{non-res}})_{m_4}`) and `canonicalPoissonBracket_nlsH0_counterexample` (`canonicalPoissonBracket (nlsH0 1) (±H_{1,\Phi}^{\text{non-res}})_{m_4} = ±1/2 \neq -i/2`) in [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean), both evaluated at `d = 1, N = 0` on `m4 = u₁ u_{-1} ū₀²`.
   - *Formalized repair*: [HamiltonianFlow.lean](Papers/arxiv_2505_04547/HamiltonianFlow.lean) provides both `canonicalPoissonBracket` (matching `L829`) and `fourierPoissonBracket` (matching `L978` and Sections 3–4), and [CubicNLS.lean](Papers/arxiv_2505_04547/CubicNLS.lean) establishes `{H_0, F_1} = -H_1^{\text{non-res}}` for `F_1 = +H_{1,\Phi}^{\text{non-res}}` (`nlsFirstGenerator_eq_nonResPhaseFilter`, `fourierPoissonBracket_nlsH0_nlsFirstGenerator`).

3. **Critical Sobolev Exponent $p \geq \frac{1}{2}$ in Kuksin–Pöschel Algebra Estimate** (`Birkhoff_paper.tex:994`, Section 3, Lemma 3.2 citing `[KP96, Lemma 2]`)
   - *Source statement*: States that $\ell^{a,p}_b$ is a Hilbert algebra under discrete convolution for $a \geq 0$ and $p \geq \frac{1}{2}$ (in general spatial dimension $d$).
   - *Discrepancy*: The discrete convolution bound requires $\sum_{k \in \mathbb{Z}^d \setminus \{0\}} |k|^{-2p} < \infty$, which holds iff $p > d / 2$ (and in `[KP96, Lemma 2]` itself the statement has $d = 1$ and strict inequality $p > \frac{1}{2}$). Already at $d = 1$, $a = 0$, $p = \frac{1}{2}$, the reciprocal-weight series diverges and the convolution algebra inequality fails.
   - *Counterexample*: `not_summable_sobolevWeight_inv_sq_half` and `sobolevSeq_endpoint_half_unbounded` in [SobolevConvolution.lean](Papers/arxiv_2505_04547/SobolevConvolution.lean) prove divergence of $\sum_{k \in \mathbb{Z}} w_{0,1/2}(k)^{-2}$ and construct truncated harmonic sequences in `SobolevSeq 1 0 (1/2)` showing no constant $c$ satisfies $\|u \star u\|_{0,1/2} \leq c \|u\|_{0,1/2}^2$.
   - *Formalized repair*: `sobolevSeq_hilbert_algebra_bound` and `sobolevSeq_hilbert_algebra_bound_dim_one` in [SobolevConvolution.lean](Papers/arxiv_2505_04547/SobolevConvolution.lean) assume $a \geq 0$ and $p > d / 2$.

4. **Omitted Degree-6 and Degree-8 Terms in the Expansion of $\mathscr{H}_2$** (`Birkhoff_paper.tex:1032`, Section 3)
   - *Source statement*: Writes $\mathscr{H}_2 = H_0 + H_1^{\text{res}} + \{H_1, F_1\}^{\text{res}} + \frac{1}{2}\{\{H_1, F_1\}, F_1\} + \{H_1^{\text{res}}, F_2\} + \mathcal{O}(\|u\|_{a,p}^{10})$.
   - *Discrepancy*: Using $\{H_0, F_2\} = -\{H_1, F_1\}^{\text{non-res}} - \frac{1}{2}\{\{H_0, F_1\}, F_1\}^{\text{non-res}}$ and $\{H_0, F_1\} = -H_1^{\text{non-res}}$, the reduced $\mathscr{H}_2^4$ retains both $\frac{1}{2}\{\{H_0, F_1\}, F_1\}^{\text{res}}$ at degree $6$ and $\frac{1}{6}\{\{\{H_0, F_1\}, F_1\}, F_1\}$ at degree $8$. (The later tree expansion in Section 4 at lines `1610-1611, 1684-1702` includes these terms.)
   - *Counterexample*: `hamiltonian_H2_literal_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean) evaluates `bnfHamiltonian 1 0 2 4` vs `literalH2` on `m_res6 = u₀² u₁ ū₀² ū₁` (`-i/4 ≠ -i/2`) and `m_res8 = u₀² u₁² ū₀² ū₁²` (`i/4 ≠ i/2`).
   - *Formalized repair*: `bnfHamiltonian_two_four` in [NormalFormReduction.lean](Papers/arxiv_2505_04547/NormalFormReduction.lean) retains all seven terms matching Theorem 4.3.

5. **Lower Summation Index in the Truncated Normal Form Definition** (`Birkhoff_paper.tex:1068`, Section 3, Definition *Truncated Normal Form*)
   - *Source statement*: Writes $\mathscr{H}_n^\ell = \mathscr{H}_n^{\text{res}} + \sum_{m=n+1}^\ell (R_n^m(H_0) + R_n^m(H_1))$ (interpreting $R_n^m(H) = R_n^m(H_0) + R_n^m(H_1)$ at uniform index $m$).
   - *Discrepancy*: Since $H_0$ has degree $2$ and $H_1$ has degree $4$, the degree-$(2k)$ homogeneous piece ($k \geq n + 2$) of $\mathscr{H}_n$ is $R_n^{k-1}(H_0) + R_n^{k-2}(H_1)$. Writing $\sum_{m=n+1}^\ell (R_n^m(H_0) + R_n^m(H_1))$ omits $R_n^n(H_1)$ at degree $2n + 4$ (and shifts the $H_1$ truncation index by $1$).
   - *Counterexample*: `bnf_definition_index_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean) checks $(d, N, n, \ell) = (1, 0, 1, 3)$ on `m_nr6 = u₀³ ū_{-1} ū₀ ū₁`, where `bnfHamiltonian 1 0 1 3` has coefficient `-i/2` while the unshifted literal sum evaluates to `0`.
   - *Formalized repair*: `bnfHamiltonian_eq_bnfResonantPart_add_sum` in [NormalFormReduction.lean](Papers/arxiv_2505_04547/NormalFormReduction.lean) sums $R_n^{k-1}(H_0) + R_n^{k-2}(H_1)$ over $k \in [n + 2, \ell]$.

6. **Sign, Factor of $4$, and Missing $1 / i$ Multiplier in the Recursive Formula for $F_n$** (`Birkhoff_paper.tex:1073`, Section 3)
   - *Source statement*: Writes $F_n = -\mathcal{F}_{n+1,N}(\mathbf{k})\bigl(R_{n-1}^n(H_0) + R_{n-1}^{n-1}(H_1)\bigr)$, where $\mathcal{F}_{n+1,N}(\mathbf{k}) = \mathbf{1}_{\mathcal{R}_{n+1}^c}(\mathbf{k}) / (2\Phi_{n+1}(\mathbf{k}))$ is real (`Birkhoff_paper.tex:923`).
   - *Discrepancy*: Under `fourierPoissonBracket` (where $\{H_0, g\}_m = -(i/2)\Phi(m) g_m$), solving $\{H_0, F_n\} = -(R_{n-1}^n(H_0) + R_{n-1}^{n-1}(H_1))^{\text{non-res}}$ divides each non-resonant monomial coefficient of $R_{n-1}^n(H_0) + R_{n-1}^{n-1}(H_1)$ by $+(i/2)\Phi(m)$, i.e., multiplies by $+\frac{2}{i \Phi_{n+1}(\mathbf{k})}\mathbf{1}_{\mathcal{R}_{n+1}^c}(\mathbf{k}) = \frac{4}{i}\mathcal{F}_{n+1,N}(\mathbf{k})$. The literal expression $-\mathcal{F}_{n+1,N}(\mathbf{k}) = -\frac{1}{2\Phi_{n+1}(\mathbf{k})}\mathbf{1}_{\mathcal{R}_{n+1}^c}(\mathbf{k})$ matches the prefactor $\frac{i}{4}$ already absorbed into $H_1$ at $n = 1$, but for $R_{n-1}^n(H_0) + R_{n-1}^{n-1}(H_1)$ it carries an opposite sign, omits $1 / i$, and differs by factor $4$ (overall factor $-i / 4$).
   - *Counterexample*: `bnfGenerator_two_literal_1073_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean) evaluates `n = 2, d = 1, N = 0` on `m_nr6 = u₀³ ū_{-1} ū₀ ū₁` ($\Phi = -2$, where $R_1^2(H_0) + R_1^1(H_1)$ has coefficient $-i / 2$), yielding `-(Complex.I / 8) ≠ 1 / 2`.
   - *Formalized repair*: `bnfGenerator_eq_nonResPhaseFilter_truncationTerm` in [NormalFormReduction.lean](Papers/arxiv_2505_04547/NormalFormReduction.lean) applies `nonResPhaseFilter N` (monomialwise division by `(i / 2) Φ`) to `R_{n-1}^n(H_0) + R_{n-1}^{n-1}(H_1)`.

7. **Uncancelled $\{\{H_0, F_1\}, F_2\}_\Phi^{\text{non-res}}$ Term in the First $F_3$ Display** (`Birkhoff_paper.tex:1077-1078`, Section 3)
   - *Source statement*: Includes $+\{\{H_0, F_1\}, F_2\}_\Phi^{\text{non-res}}$ alongside $\{H_1^{\text{res}}, F_2\}_\Phi^{\text{non-res}}$ in $F_3$.
   - *Discrepancy*: Because $\{H_1, F_2\} + \{\{H_0, F_1\}, F_2\} = \{H_1 - H_1^{\text{non-res}}, F_2\} = \{H_1^{\text{res}}, F_2\}$, retaining $\{\{H_0, F_1\}, F_2\}_\Phi^{\text{non-res}}$ double-counts the cancelled non-resonant part of $H_1$.
   - *Counterexample*: `generator_F3_literal_1077_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean) evaluates `d = 1, N = 0` on `m8_l = u₁⁴ ū₀³ ū₄`, yielding `-23 / 864 ≠ -19 / 432`.
   - *Formalized repair*: `bnfGenerator_three` in [NormalFormReduction.lean](Papers/arxiv_2505_04547/NormalFormReduction.lean) drops the cancelled $\{\{H_0, F_1\}, F_2\}_\Phi^{\text{non-res}}$ term.

8. **Incomplete Substitution of $F_2$ in the Second $F_3$ Display** (`Birkhoff_paper.tex:1082-1084`, Section 3)
   - *Source statement*: Substitutes only $\{H_1, H_{1,\Phi}^{\text{non-res}}\}_\Phi^{\text{non-res}}$ for $F_2$ (omitting $\frac{1}{2}\{\{H_0, F_1\}, F_1\}_\Phi^{\text{non-res}}$) while keeping the cancelled $\{\{H_0, F_1\}, F_2\}_\Phi^{\text{non-res}}$ bracket.
   - *Discrepancy*: Both the dropped half of $F_2$ and the extra $\{\{H_0, F_1\}, \cdot\}$ bracket alter the degree-8 coefficient of $F_3$.
   - *Counterexample*: `generator_F3_literal_1082_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean) shows the literal formula gives `-1 / 108 ≠ -19 / 432` on `m8_l = u₁⁴ ū₀³ ū₄`.
   - *Formalized repair*: `bnfGenerator_three_substituted` in [NormalFormReduction.lean](Papers/arxiv_2505_04547/NormalFormReduction.lean) expands the full $\{H_1^{\text{res}}, F_2\}_\Phi^{\text{non-res}}$ using both summands of $F_2$.

9. **Reversed Inner Tree-Degree Inequality in Assumption 1(i)** (`Birkhoff_paper.tex:1141`, Section 4, Assumption 1)
   - *Source statement*: When $T_1$ has root $j$ and children $T_4, T_3$, Assumption 1(i) requires $|T_3| \geq |T_2|$.
   - *Discrepancy*: Left-growing Birkhoff flow chains add larger-degree generators on the right ($|T_3| \leq |T_2|$). Writing $|T_3| \geq |T_2|$ admits trees with a `k`-leaf above two non-decreasing subtrees while rejecting the canonical step-2 tree `{{H₁, F₁}, F₂}` (`T_3` of degree `4`, `T_2` of degree `6`, matching the paper's own proof text at line `1977` which explicitly states `$|T_3| \leq |T_2|$`).
   - *Counterexample*: `badLiteralTree_comparison` and `goodStepTwoTree_comparison` in [DecoratedTrees.lean](Papers/arxiv_2505_04547/DecoratedTrees.lean) exhibit `badLiteralTree` (degree `8`, accepted by `IsLiteralAdmissibleTree`, invalid under `IsAdmissibleTree`) and `goodStepTwoTree` (valid second-step tree, rejected by `IsLiteralAdmissibleTree`).
   - *Formalized repair*: `IsSubtreeValid` in [DecoratedTrees.lean](Papers/arxiv_2505_04547/DecoratedTrees.lean) enforces $|T_1| \geq |T_2|$ and $|T_3| \leq |T_2|$ (for $j = \circ$).

10. **Resetting $S^j$ at $n$ and $r$ Branch Nodes** (`Birkhoff_paper.tex:1255-1273`, Section 4, recursive definition of $S$)
    - *Source statement*: Sets $S^j(\text{branch } d\,T_1\,T_2) = (j + 1) S^0(T_1) S^0(T_2)$ unconditionally whenever the root decoration $d$ is $n$ or $r$.
    - *Discrepancy*: As the paper's own worked example at `Birkhoff_paper.tex:1291-1307` computes ($S(\bar{T}) = 2! = 2$ for $\bar{T} = r(\circ(k, n), n)$), the same repeated-right-degree check when $T_1$ is a $\circ$-branch with $|T_4| = |T_2|$ must propagate $S^{j+1}(T_1)$ regardless of whether the parent branch is decorated by $\circ$, $n$, or $r$. Resetting unconditionally at $r$ gives $S(\bar{T}) = 1 \neq 2$.
    - *Counterexample*: `literalSymmFactorAux_exampleTreeBar` in [DecoratedTrees.lean](Papers/arxiv_2505_04547/DecoratedTrees.lean) verifies `literalSymmFactorAux 0 exampleTreeBar = 1 ≠ 2 = symmFactor exampleTreeBar`.
    - *Formalized repair*: `symmFactorAux` in [DecoratedTrees.lean](Papers/arxiv_2505_04547/DecoratedTrees.lean) applies the repeated-degree rule at all branch decorations $d \in \{\circ, n, r, k\}$.

11. **Factorial Index, Equal-Degree, and Non-Merging Stem Hypotheses in Proposition 4.1** (`Birkhoff_paper.tex:1324-1425`, Section 4, Proposition 4.1)
    - *Source statement*: For arbitrary decorated trees $T_1, \dots, T_p$, states unconditionally
      $$\frac{1}{p!} \{\{\Pi T_1 / S(T_1), \Pi T_2 / S(T_2)\}, \dots, \Pi T_p / S(T_p)\} = \frac{\Pi T}{S(T)}, \qquad S(T) = p! \prod_{i=1}^p S(T_i),$$
      where $T$ is the left $\circ$-comb grafting $p - 1$ right branches $T_2, \dots, T_p$ onto the stem $T_1$.
    - *Discrepancy*: Three distinct issues occur in the literal statement:
      (a) **Factorial index ($p!$ vs $(p-1)!$):** Grafting $p - 1$ right branches $T_2, \dots, T_p$ onto $T_1$ gives $p - 1$ equal-degree $\circ$-links (matching the $(p-1)!$ factor used in the paper's Taylor expansion proof at `Birkhoff_paper.tex:1936-1944`), not $p!$.
      (b) **Equal right-branch degrees:** The proof (`Birkhoff_paper.tex:1405`) invokes $|T_p| = |T_{p+1}|$, i.e., all attached right branches $T_2, \dots, T_p$ share a common degree $s$; if right-branch degrees differ, the factorial collapses.
      (c) **Non-merging $\circ$-stem on $T_1$:** Even with $(p-1)!$ and common degree $s$, if $T_1$ itself ends in a $\circ$-branch whose right child has degree $s$, the repeated-degree counter of `symmFactorAux` increments at $T_1$'s root and multiplies by $(j_0 + p - 1)!/j_0!$ rather than $(p-1)!$.
    - *Counterexamples*: In [DecoratedTrees.lean](Papers/arxiv_2505_04547/DecoratedTrees.lean):
      - `prop_iterated_bracket_literal_counterexample`: on `T₁ = .leaf .circ, T₂ = .leaf .n` (`p = 2`, `T = exampleTreeT`, satisfying both equal right-branch degree and non-merging stem), $2! \, S(\circ) \, S(n) = 2 \neq 1 = S(T)$ (whereas $(p - 1)! = 1! = 1$).
      - `prop_iterated_bracket_stem_counterexample`: on `T₀ = ∘(∘(k, n), n)` (`S(T₀) = 2`) with `Bs = [n]` (`|n| = 4`), `S(combTree T₀ Bs) = 6`, disagreeing with both `1! · S(T₀) · S(n) = 2` and `2! · S(T₀) · S(n) = 4`.
      - `prop_iterated_bracket_unequal_deg_counterexample`: on `T₀ = .leaf .k` with unequal-degree `Bs = [n, n(∘, n)]` (`|B₁| = 4, |B₂| = 6`), `S(combTree T₀ Bs) = 1 ≠ 2 = 2! · S(T₀) · S(B₁) · S(B₂)`.
    - *Formalized repair*: `prop_iterated_bracket` in [DecoratedTrees.lean](Papers/arxiv_2505_04547/DecoratedTrees.lean) uses `(Bs.length)!`, requires `∀ B ∈ Bs, treeDeg B = s`, and assumes `¬ ∃ U V, T₀ = .branch .circ U V ∧ treeDeg V = s`.

12. **Lower Truncation Bound in Theorem 4.3** (`Birkhoff_paper.tex:1820`, Section 4, Theorem 4.3)
    - *Source statement*: States the expansion of $\mathscr{H}_m^\ell$ for $m, \ell \in \mathbb{N}^*$ satisfying $m < \ell$.
    - *Discrepancy*: For $\ell = m + 1$ (permitted by $m < \ell$), $\mathscr{H}_m^{m+1}$ is truncated at polynomial degree $2m + 2$, whereas every tree in $\mathcal{T}_\circ^{m+2}$ has degree $2m + 4$. Thus the $\mathcal{T}_\circ^{m+2}$ sum does not appear in $\mathscr{H}_m^{m+1}$.
    - *Counterexample*: `main_theorem_boundary_succ_counterexample` in [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean) proves at $(d, N, m, \ell) = (1, 0, 1, 2)$ that `bnfHamiltonian 1 0 1 2` has degree-6 coefficient `0` on `m_res6 = u₀² u₁ ū₀² ū₁`, whereas the literal Theorem 4.3 right-hand side equals `-i/4`.
    - *Formalized repair*: `main_theorem_hamiltonian` and `main_theorem` in [MainTheorem.lean](Papers/arxiv_2505_04547/MainTheorem.lean) require $m + 2 \leq \ell$, while `main_theorem_hamiltonian_at_succ` proves the exact $\ell = m + 1$ identity $\mathscr{H}_m^{m+1} = H_0 + \sum_{T \in \mathcal{T}_r^{< m + 2}} \Pi T / S(T)$.

## Source & Attribution

- **Title**: *Birkhoff normal form via decorated trees*
- **Author(s)**: Jacob Armstrong-Goodall, Yvain Bruned
- **Copyright**: Copyright © 2025 Jacob Armstrong-Goodall, Yvain Bruned (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.04547 (`arXiv:2505.04547v1`); arXiv math.AP (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, proposition, and main theorem of Jacob Armstrong-Goodall and Yvain Bruned, *Birkhoff normal form via decorated trees* (`arXiv:2505.04547v1`), in Lean 4 on top of `Mathlib`, `TauCeti`, and `PaperLib`.

All declarations live in `namespace Papers.arxiv_2505_04547` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [HamiltonianFlow.lean](Papers/arxiv_2505_04547/HamiltonianFlow.lean) — Symplectic Darboux basis evenness (`TauCeti.SymplecticForm`), Banach and symplectic Hamiltonian vector fields, Poisson brackets, iterated brackets, exact integral-remainder Taylor expansion along Hamiltonian flows, and the formal Fourier power-series Poisson algebra (`FourierSeries`, `homogPart`, `truncDeg`, `fourierPoissonBracket`, `canonicalPoissonBracket`).
- [CubicNLS.lean](Papers/arxiv_2505_04547/CubicNLS.lean) — Cubic nonlinear Schrödinger equation on $\mathbb{T}^d$, Fourier `L²` mass, four-wave momentum integral, dispersion phase `Φ_n`, near-resonant locus `ℛ_{n; N}`, filter function `ℱ_{n, N}`, resonant/non-resonant projections, homological cancellation `{H₀, P_Φ^{non-res}} = -P^{non-res}`, and nonlinear plane-wave trajectories satisfying Hamilton's equations.
- [SobolevConvolution.lean](Papers/arxiv_2505_04547/SobolevConvolution.lean) — Weighted analytic-Sobolev sequence Hilbert space `SobolevSeq` (Definition 3.1 via `PaperLib.Analysis.SequenceSpace.WeightedLp`), lattice `p`-series convergence, Kuksin–Pöschel discrete-convolution Hilbert algebra bound for `a ≥ 0` and `p > d / 2` with `a`-independent constant (Lemma 3.2), quartic NLS bound, and the critical endpoint `p = 1 / 2` unboundedness counterexample in `d = 1, a = 0`.
- [NormalFormReduction.lean](Papers/arxiv_2505_04547/NormalFormReduction.lean) — Formal flow composition chains, Birkhoff truncation sequences `s_n^m` and operators `R_n^m`, recursive generators `F_i` and iterated Hamiltonians `\mathscr{H}_m^\ell`, resonant elimination for degrees `≤ 2m + 2`, degree-aligned decompositions, and closed-form expressions for `F_1, F_2, F_3`, `\mathscr{H}_1^3`, and `\mathscr{H}_2^4`.
- [DecoratedTrees.lean](Papers/arxiv_2505_04547/DecoratedTrees.lean) — Decorated planar binary trees with `{∘, k, n, r}` labels, degree `|T|`, admissibility (`Assumption 1`), interpretation map `Π`, combinatorial symmetry factor `S(T)`, left-comb iterated bracket identity (`Proposition 4.1`), finite tree subspaces (`𝒯_r^{< m}`, `𝒯_∘^m`, `𝒯_n^m`, `𝒯_∘^{m, ℓ}`), and low-degree tree enumerations.
- [TreeBijection.lean](Papers/arxiv_2505_04547/TreeBijection.lean) — Left-comb peeling decomposition `peelRightOfDeg` and bijective tree-sum identities bridging truncated flow compositions and admissible decorated-tree sets.
- [MainTheorem.lean](Papers/arxiv_2505_04547/MainTheorem.lean) — Full inductive proof of Theorem 4.3 (`main_theorem`, for `1 ≤ m`, `m + 2 ≤ ℓ`, `1 ≤ i`, `0 ≤ N`) together with the boundary case `ℓ = m + 1` (`main_theorem_hamiltonian_at_succ`).
- [MonomialEval.lean](Papers/arxiv_2505_04547/MonomialEval.lean) — Exact rational coefficient evaluators for `H₀`, `H₁`, `F₁`, `F₂`, `F₃`, and iterated Poisson brackets on `d = 1` Fourier monomials.
- [ConcreteEval.lean](Papers/arxiv_2505_04547/ConcreteEval.lean) — Verified rational evaluations of low-order brackets, `F₁`, `F₂`, `F₃`, and `\mathscr{H}_2^4` on explicit quartic, sextic, and octic `d = 1` monomials.
- [ErrataWitnesses.lean](Papers/arxiv_2505_04547/ErrataWitnesses.lean) — Joint non-vacuity theorem `cubicNLS_main_theorem_nonvacuous` instantiating Theorem 4.3 on concrete non-vanishing `d = 1, N = 0` Fourier coefficients, plus compiling counterexamples for formalization notes.
- [../arxiv_2505_04547.lean](Papers/arxiv_2505_04547/) — Root module re-exporting all submodules.
- `## Formalization Notes` — Mathematical discrepancies identified in `arXiv:2505.04547v1` with compiling counterexamples and amended statements.

## Scope & Verification

- **Scope**: Complete formalization of Sections 2, 2.1, 3, and 4 of `arXiv:2505.04547v1` (every compiled definition, lemma, proposition, and theorem, including both the analytic-Sobolev sequence-space estimate and the combinatorial Birkhoff normal form theorem). Formal Poisson series use graded `MvPowerSeries` in infinitely many Fourier variables `(u_k, ū_k)_{k ∈ ℤ^d}`, while analytic convergence bounds are proved separately in `SobolevSeq`; Section 1 historical motivation and purely expository remarks without mathematical claims are not turned into separate theorems.
- **Axioms**: Verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms and no `sorry`.
