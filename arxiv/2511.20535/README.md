# Backward Julia sets for a class of p-adic Hénon like maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Jéfferson L. R. Bastos, Danilo Caprio, and Oyran Raizzaro, *"Backward
Julia sets for a class of p-adic Hénon like maps"* (`arXiv:2511.20535v1`).

## Formalization Notes

All citations refer to the compiled LaTeX source
(`artigo_24_11_2025.tex`, strictly before `\end{document}`) of
Jéfferson L. R. Bastos, Danilo Caprio, and Oyran Raizzaro, *"Backward Julia sets for a class of
p-adic Hénon like maps"*, `arXiv:2511.20535v1`.

### Discrepancies and Repaired Statements

#### 1. Remark 3 (`c = 1/p`, `(1, 1) ∈ C_0 ∩ K⁻`) (`artigo_24_11_2025.tex`, lines 280–298, `arXiv:2511.20535v1`)

- **Compiled claim**: For any odd prime $p$ (`artigo_24_11_2025.tex`, line 209) and $c = 1/p$,
  Remark 3 (`lines 294–297`) states that $(1, 1) \in \mathsf{C}_0 \cap \mathcal{K}^-$ with
  $\|(x_{-n}, y_{-n})\|_p \le p$ for all $n \ge 0$.
- **Note**:
  - At $p = 3$ with $c = 1/3$, the backward iterates of $(1, 1)$ are $(1, 2/3)$, $(2/3, 1)$,
    $(1, 1/3)$, $(1/3, 2)$, and $(2, 0)$. Because $y_{-5} = 0$, $(1, 1) \notin \mathsf{Q}$ and
    hence $(1, 1) \notin \mathsf{C}_0$ and $(1, 1) \notin \mathcal{K}^-$.
  - At $p = 7$ with $c = 1/7$, $(1, 1) \in \mathsf{C}_0$, but after $21$ backward steps the orbit
    enters $\mathsf{F}$, reaches $\|(x_{-22}, y_{-22})\|_7 = 7^2 > 7$, and diverges to $+\infty$,
    so $(1, 1) \notin \mathcal{K}^-$.
  - At $p = 5$ with $c = 1/5$, the claim holds: $(1, 1) \in \mathsf{C}_0 \cap \mathcal{K}^-$ and
    $\|(x_{-n}, y_{-n})\|_5 \le 5$ for all $n \ge 0$.
- **Counterexamples & repaired witnesses (`Errata.lean`)**: `remark2_three_notMem_backwardDomain`,
  `remark2_seven_counterexample`, `remark2_five_witness`, and the universal witness
  `remark2_general_bounded_repair` showing that for every prime $p$ and every $c \in \mathbb{Q}_p$
  with $|c|_p > 1$, the $3$-cycle basepoint $(-1, -1)$ lies in $\mathsf{C}_0 \cap \mathcal{K}^-$.

#### 2. Unguarded forward iterates in Theorem 3.2(a) and Lemma 5.4 (`artigo_24_11_2025.tex`, lines 265 and 675, `arXiv:2511.20535v1`)

- **Compiled statement**: Theorem 3.2(a) and Lemma 5.4 state that for $|c|_p > 1$,
  $\bigcup_{n=0}^{+\infty} f^n(\mathsf{J}_0) \subset \mathcal{K}^-$.
- **Note**: While $f^{-1}(\mathsf{Q}) \subseteq \mathsf{Q}$, forward iterates $f^n$ do not
  preserve $\mathsf{Q}$: whenever $|c|_p > p$, the point $w = (0, p^{-1})$ lies in
  $\mathsf{J}_0 \subseteq \mathsf{Q}$, whereas $f(w) = (c, 0)$ has second coordinate $0$ and thus
  lies outside $\mathsf{Q}$ and outside $\mathcal{K}^-$.
- **Counterexample witness (`Errata.lean`)**: `theorem2a_forward_iterate_not_subset_backwardDomain`.
- **Amended theorems (`LargeParam.lean`)**: `backwardJuliaSet_of_one_lt_norm_union` proves
  `largeParamJUnion c ⊆ backwardJuliaSet c` and
  `backwardJuliaSet c ⊆ largeParamC c ∪ largeParamJUnion c` (matching the slice-union form in
  Section 5), while `backwardJuliaSet_of_one_lt_norm` (together with
  `largeParamJUnion_subset_iUnion_iterate_inter` and `iUnion_iterate_inter_subset_backwardJuliaSet`)
  states the forward-iterate inclusion as
  $\bigcup_{n \in \mathbb{N}} ((f_c^{[n]} '' \mathsf{J}_0) \cap \mathsf{Q}) \subseteq \mathcal{K}^-$
  (and $\mathcal{K}^- \subseteq \mathsf{C} \cup \bigcup_{n \in \mathbb{N}} ((f_c^{[n]} '' \mathsf{J}_0) \cap \mathsf{Q})$).

#### 3. Missing `H` term in `f^{-1}(M_2) ⊂ M_1` (`artigo_24_11_2025.tex`, line 750 vs. line 767, `arXiv:2511.20535v1`)

- **Compiled statement**: Lemma 5.6 at line 750 states $f^{-1}(\mathsf{M}_2) \subset \mathsf{M}_1$,
  whereas its proof at line 767 derives $f^{-1}(\mathsf{M}_2) \subset \mathsf{H} \cup \mathsf{M}_1$.
- **Note**: For every prime $p$ and every $c \in \mathbb{Q}_p$ with $|c|_p > 1$, the point
  $(c^2, c^2)$ belongs to $\mathsf{M}_2$, while $f^{-1}(c^2, c^2) = (c^2, 1 - c^{-1})$ has
  $|c^2|_p > |c|_p$ and $|1 - c^{-1}|_p = 1$, so it lies in $\mathsf{H} \setminus \mathsf{M}_1$.
- **Counterexample witness (`Errata.lean`)**: `largeParamM_two_not_mapsTo_one`.
- **Amended lemma (`LargeParam.lean`)**: `backwardStep_largeParamM_subset` proves
  $f_c^{-1}(\mathsf{M}_2) \subseteq \mathsf{H} \cup \mathsf{M}_1$, which still implies
  $\mathsf{M} \subseteq \mathsf{Q} \setminus \mathcal{K}^-$ since
  $\mathsf{H} \subseteq \mathsf{Q} \setminus \mathcal{K}^-$.

#### 4. Boundary case `|c| = p^2` and sphere Haar measure in the proof of Theorem 3.2(c) (`artigo_24_11_2025.tex`, lines 839–856, `arXiv:2511.20535v1`)

- **Compiled proof claims**: For $|c|_p = p^k$ with $k \ge 2$ and
  $\mathsf{T}_n = \{(x, y) \in \mathbb{Q}_p^2 : |x|_p = p^{(k-1)F_{n+1}},\, |y|_p = p^{(k-1)F_n}\}$,
  line 840 asserts that $f^{-1}(\mathsf{T}_n) \subset \mathsf{T}_{n-1}$ for all $n \ge 1$ because
  $|x|_p > |c|_p = p^k$, and line 854 writes
  $\mu_2(\mathsf{T}_n) = \mu(\overline{B}(0, p^{(k-1)F_{n+1}})) \cdot \mu(\overline{B}(0, p^{(k-1)F_n})) = p^{(k-1)F_{n+2}}$.
- **Note**:
  - For $k = 2$ ($|c|_p = p^2$) and $n = 1$, $F_2 = 2$, so $(x, y) \in \mathsf{T}_1$ satisfies
    $|x|_p = p^{(2-1)F_2} = p^2 = |c|_p$ rather than $|x|_p > |c|_p$; in particular,
    $(c, p^{-1}) \in \mathsf{T}_1$ maps under $f^{-1}$ to $(p^{-1}, 0) \notin \mathsf{T}_0 \cup \mathsf{Q}$.
  - Each factor of $\mathsf{T}_n$ is a $p$-adic norm sphere $\{t : |t|_p = p^m\}$ of Haar measure
    $(p - 1) p^{m - 1}$ rather than a closed ball of measure $p^m$, so
    $\mu_2(\mathsf{T}_n) = ((p - 1)/p)^2 p^{(k-1)F_{n+2}} < p^{(k-1)F_{n+2}}$.
- **Counterexample witnesses (`Errata.lean`)**: `theorem2c_proof_T1_counterexample` and
  `padicPlaneHaar_largeParamT_lt_closedBall_prod`.
- **Amended proof (`LargeParamMeasure.lean`)**: `padicPlaneHaar_backwardJuliaSet_eq_top` proves
  $\mu_2(\mathcal{K}^-) = +\infty$ for all $|c|_p > p$ ($k \ge 2$) by using
  `largeParamT_subset_backwardJuliaSet` when $k \ge 3$ and, when $k = 2$, constructing the
  positive-measure seed `largeParamSeedTwo c = {x | |x|_p = p} ×ˢ Metric.closedBall (c + p⁻¹) 1`
  inside $\{(x, y) : |x|_p = p,\, |y|_p = p^2\}$ whose second backward iterate lies in
  $\mathsf{J}_0 \subseteq \mathcal{K}^-$ (and third backward iterate lands in
  $\mathsf{T}_0 = \{(x, y) : |x|_p = p,\, |y|_p = p\} \subseteq \mathcal{K}^-$) and whose
  forward iterates $(f_c^{[n]} '' \mathsf{largeParamSeedTwo}\,c)$ are pairwise disjoint subsets
  of $\mathcal{K}^-$ with strictly increasing first-coordinate norm $p^{\text{lucasTwoSeq}(n)}$ and
  measure $\ge p - 1$.

#### 5. Range `|c|_p > 1` vs. `|c|_p > p` for unboundedness and infinite Haar measure (`artigo_24_11_2025.tex`, lines 98, 141, 277, and 953, `arXiv:2511.20535v1`)

- **Compiled claims**: The Abstract (`line 98`), Section 1 (`line 141`), and Section 7 (`line 953`)
  state that $\mathcal{K}^-$ is unbounded and satisfies $\mu_2(\mathcal{K}^-) = +\infty$ whenever
  $|c|_p > 1$, whereas Theorem 3.2(c) (`line 277`) and its proof (`lines 835–857`) assume
  $|c|_p > p$, leaving the boundary case $|c|_p = p$ unproved in the manuscript.
- **Formalized statements (`LargeParamMeasure.lean`, `Errata.lean`, `LargeParam.lean`)**:
  `padicPlaneHaar_backwardJuliaSet_eq_top` and `not_isBounded_backwardJuliaSet_of_prime_lt_norm`
  prove $\mu_2(\mathcal{K}^-) = +\infty$ and unboundedness under the Theorem 3.2(c) hypothesis
  $|c|_p > p$, while `backwardJuliaSet_of_norm_eq_prime` proves `largeParamJ0 c = ∅` and
  `backwardJuliaSet c ⊆ largeParamC c` when $|c|_p = p$ (Theorem 3.2(b)).

### Additional Proof-Step Notes

- **Nonemptiness of `R ∩ K⁻` (`artigo_24_11_2025.tex`, line 341)**: For $|c|_p < 1$,
  $R = \{(x, y) \in \mathsf{Q} : |x|_p = |y|_p = |c|_p\}$ is empty when $c = 0$
  (`paramSphereSet_zero_eq_empty` in `Errata.lean`); `paramSphereSet_inter_backwardJuliaSet_nonempty`
  in `SmallParam.lean` includes the necessary hypothesis `c ≠ 0`.
- **Second backward iterate of `A_5` (`artigo_24_11_2025.tex`, line 375, Lemma 4.1)**: For
  $|c|_p < 1$, the proof of Lemma 4.1 writes $f^{-2}(A_5) \subset A_2$; at $c = p^3$ and
  $(1, p) \in A_5$, $f^{-2}(1, p) = (p^{-1} - p^2,\, p^2(1 - p^2)/(1 - p^3))$ has coordinate norms
  $(|x_{-2}|_p, |y_{-2}|_p) = (p, p^{-2})$ and thus lies in $A_5$ rather than $A_2$
  (`smallParamA5_iterate_two_not_subset_A2` in `Errata.lean`). `smallParamA5_iterate_two_mapsTo`
  proves $f^{-2}(A_5) \subseteq A_2 \cup A_5$, which establishes escape in `tendsto_norm_smallParamA`.
- **Exponent range in `G` (`artigo_24_11_2025.tex`, line 709, Lemma 5.5)**: For $(x, y) \in \mathsf{G}$ with
  $|x|_p \le |c|_p$, $|x|_p$ can be $0$ or $p^a$ with $a < 0$ (witnessed by $(0, p^{-2})$ and
  $(p, p^{-2})$ at $c = p^{-1}$ in `largeParamG_norm_fst_lt_one_witness`); the escape proof
  `tendsto_norm_largeParamG` uses only $b > d \ge 1$.
- **Residue characteristic `p = 2` in Remark 4 (`artigo_24_11_2025.tex`, line 310)**: Section 3
  specifies that $p$ is an odd prime (`line 209`). For $c = 1$ and $p = 2$, $|-2|_2 = 1/2 \neq 1$, so
  `remark3_escape_witness` in `SmallParam.lean` explicitly takes `p ≠ 2`.

## Source & Attribution

- **Title**: Backward Julia sets for a class of p-adic Hénon like maps
- **Authors**: Jéfferson L. R. Bastos, Danilo Caprio, Oyran Raizzaro
- **Copyright**: Copyright © 2025 Jéfferson L. R. Bastos, Danilo Caprio, Oyran Raizzaro (retained
  under the Creative Commons Attribution 4.0 International license; no separate verbatim copyright
  notice appears in the compiled LaTeX source).
- **Source**: <https://arxiv.org/abs/2511.20535> (`arXiv:2511.20535v1`, 2025-11-25)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The source work is provided as-is and without warranties as set
  forth in Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (all Lean modules under
  `Papers/arxiv_2511_20535/`, together with `README.md` and `## Formalization Notes`) is an
  AI-generated adapted work translating and formalizing the mathematical statements and proofs of
  `arXiv:2511.20535v1` in Lean 4, with explicit statement repairs and counterexample witnesses
  documented in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or
  copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2511.20535v1` (all compiled content strictly before
  `\end{document}` in `artigo_24_11_2025.tex`).
- **Discrepancies and repairs**: Five compiled-source discrepancies in `arXiv:2511.20535v1` are
  documented in `## Formalization Notes` and formalized in amended form alongside explicit
  counterexamples and witnesses in [Errata.lean](Papers/arxiv_2511_20535/Errata.lean):
  1. **Remark 3 (`c = 1/p`, `(1, 1)` for `|c| > 1`)**: At `p = 3`, the 5th backward iterate of
     `(1, 1)` under `c = 1/3` reaches `(2, 0)`, so `(1, 1) ∉ Q`, `(1, 1) ∉ C_0`, and
     `(1, 1) ∉ K⁻`. At `p = 7`, the backward orbit of `(1, 1)` under `c = 1/7` escapes to
     infinity (`‖f^{-22}(1, 1)‖ = 7^2 > 7`). At `p = 5`, `(1, 1) ∈ C_0 ∩ K⁻` holds, and for every
     prime `p` and every `c` with `|c| > 1`, the `3`-cycle point `(-1, -1)` lies in `C_0 ∩ K⁻`.
  2. **Theorem 3.2(a) & Lemma 5.4 (`⋃_{n=0}^∞ f^n(J_0) ⊂ K⁻`)**: Since `f` does not preserve
     `Q`, for every `c` with `|c| > p` the point `(0, p⁻¹) ∈ J_0` satisfies
     `f(0, p⁻¹) = (c, 0) ∉ Q ∪ K⁻`. Theorem 3.2(a) is formalized in amended form with
     `⋃ n, (f^[n] '' J_0 ∩ Q) ⊆ K⁻`.
  3. **Lemma 5.6 (`f^{-1}(M_2) ⊂ M_1`)**: For every prime `p` and `|c| > 1`,
     `(c^2, c^2) ∈ M_2` satisfies `f^{-1}(c^2, c^2) = (c^2, 1 - c⁻¹) ∈ H \ M_1`, matching the
     proof's derivation `f^{-1}(M_2) ⊆ H ∪ M_1`.
  4. **Proof of Theorem 3.2(c) (`|c| = p^k > p`)**: When `k = 2` (`|c| = p^2`), `(c, p⁻¹) ∈ T_1`
     has `|c| = p^2` (not `> |c|`) and `f^{-1}(c, p⁻¹) = (p⁻¹, 0) ∉ T_0 ∪ Q`, and the exact
     product Haar measure of `T_n` is `((p - 1)/p)^2 p^{(k - 1) F_{n + 2}}`. Theorem 3.2(c)
     (`μ_2(K⁻) = +∞` for `|c| > p`) is proved unconditionally for all `k ≥ 2` using a separate
     positive-measure seed for `k = 2` and `T_n` for `k ≥ 3`.
  5. **Abstract, Section 1, & Section 7 (`|c| > 1`) vs. Theorem 3.2(c) (`|c| > p`)**: The
     unboundedness and infinite-Haar-measure statements are formalized under Theorem 3.2(c)'s
     hypothesis `|c| > p`, leaving `|c| = p` within Theorem 3.2(b) (`K⁻ ⊆ C`).
- **Open problems**: Section 7 poses four open questions without claims; these
  are not formalized as theorems.

## Module Structure & Source Correspondence

| Module | Paper sections & results | Key declarations |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2511_20535/Defs.lean) | Secs. 1–6: `f_c`, fixed points, `3`-cycle, `Q`, `K⁻`, Haar measures `μ`, `μ_2`, shifted Fibonacci, golden ratio, partition sets | `henonLikeMap`, `forwardJuliaSet`, `backwardStep`, `backwardDomain`, `backwardJuliaSet`, `padicHaar`, `padicPlaneHaar`, `paperFib`, `unitSphereSet`, `paramSphereSet`, `smallParamA`, `smallParamB`, `smallParamP`, `largeParamJ0`, `largeParamJ`, `largeParamC`, `largeParamF`, `largeParamG`, `largeParamH`, `largeParamM`, `unitParamC0`, `unitParamM` |
| [SmallParam.lean](Papers/arxiv_2511_20535/SmallParam.lean) | Sec. 3 (Thms. 3.1 & 3.3, Rmks. 2 & 4), Sec. 4 (`\|c\| < 1`, Lems. 4.1–4.3, inner escape, Hensel root), Sec. 6 (`\|c\| = 1`, Lems. 6.1–6.2, Rmk. 8) | `backwardJuliaSet_of_norm_lt_one`, `paramSphereSet_inter_backwardJuliaSet_nonempty`, `tendsto_norm_smallParamA`, `tendsto_norm_smallParamB`, `tendsto_norm_smallParamP`, `remark1_escape_witness`, `remark1_bounded_witness`, `backwardJuliaSet_subset_of_norm_eq_one`, `unitParamFGH_disjoint_backwardJuliaSet`, `unitParamMUnion_disjoint_backwardJuliaSet`, `remark3_escape_witness`, `remark3_bounded_witness` |
| [LargeParam.lean](Papers/arxiv_2511_20535/LargeParam.lean) | Sec. 1 (absorption into `C_0 ∪ J_0`), Sec. 3 (Thm. 3.2(a)–(b), Rmk. 3), Sec. 5 (`\|c\| > 1`, Lems. 5.1–5.6) | `backwardJuliaSet_of_one_lt_norm`, `backwardJuliaSet_of_norm_eq_prime`, `largeParamJ_odd_eq_union_largeParamBSlice`, `largeParamJ_even_eq_union_largeParamASlice`, `backwardStep_largeParamJ_subset`, `largeParamFGH_subset_sdiff_backwardJuliaSet`, `backwardStep_largeParamM_subset`, `eventually_mem_largeParamC0_union_largeParamJ0_of_mem_backwardJuliaSet`, `remark2_escape_witness` |
| [LargeParamMeasure.lean](Papers/arxiv_2511_20535/LargeParamMeasure.lean) | Sec. 5, proof of Theorem 3.2(c) (`μ_2(K⁻) = +∞` for `\|c\| > p`) | `padicHaar_image_mul`, `measurableSet_henonLikeMap_image`, `padicPlaneHaar_le_henonLikeMap_image`, `largeParamT`, `padicPlaneHaar_largeParamT`, `largeParamT_subset_backwardJuliaSet`, `largeParamSeedTwo`, `padicPlaneHaar_backwardJuliaSet_eq_top` |
| [Errata.lean](Papers/arxiv_2511_20535/Errata.lean) | Abstract boundedness/unboundedness corollaries, counterexamples, and repaired witnesses | `backwardJuliaSet_subset_closedBall_one_of_norm_le_one`, `isBounded_backwardJuliaSet_of_norm_le_one`, `not_isBounded_backwardJuliaSet_of_prime_lt_norm`, `remark2_three_notMem_backwardDomain`, `remark2_seven_counterexample`, `remark2_five_witness`, `remark2_general_bounded_repair`, `theorem2a_forward_iterate_not_subset_backwardDomain`, `largeParamM_two_not_mapsTo_one`, `theorem2c_proof_T1_counterexample`, `padicPlaneHaar_largeParamT_lt_closedBall_prod` |
