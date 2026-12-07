# Computing the Elementary Symmetric Polynomials in Positive Characteristics

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Ian Orzel, *Computing the Elementary Symmetric Polynomials in
Positive Characteristics* (`arXiv:2509.05009v3`), verified unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero custom axioms, and zero
megatheorem axioms.

## Source & Attribution

- **Title**: *Computing the Elementary Symmetric Polynomials in Positive Characteristics*
- **Author(s)**: Ian Orzel
- **Copyright**: Copyright © 2025 Ian Orzel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.05009v3 (`arXiv:2509.05009v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations live in `namespace Papers.arxiv_2509_05009` across ten standalone modules under
`Papers/arxiv_2509_05009/`:

- `Papers/arxiv_2509_05009/Defs.lean`: Core definitions for algebraic formulas (reusing
  `Cslib.Circuits.Formula` and `Cslib.Circuits.arithSignature`), formal degree, the order-two
  singular ideal and zero space $V_2(f)$, partition subspaces, symmetric and depth-three models
  ($\mathrm{Sym}$, $\Sigma^{[k]}\mathrm{Sym}$, $\Sigma^{[k]}\Pi\Sigma$), border approximation over
  `RatFunc F`, and elementary symmetric polynomial / Newton identities.
- `Papers/arxiv_2509_05009/AffineDim.lean`: Affine and Krull dimension infrastructure over
  `MvPolynomial (Fin n) F`, base-change invariance (`orderTwoDim_map_eq`,
  `orderTwoDim_eq_affineDim_algebraicClosure`), Nullstellensatz bridge
  (`affineDim_orderTwoZeroSet_eq_orderTwoDim`), specialization lower bound
  (`ringKrullDim_spec_zero_ge`, including CKSV22 Lemma 5.8), and Lemma 1.5 (`kumar_lemma`).
- `Papers/arxiv_2509_05009/FormulaLowerBound.lean`: Formal-degree reduction (Appendix B), Lemma 2.1
  (`formula_lower_bound` and `formula_lower_bound_affineDim`), the counterexample showing
  homogeneity is needed in Lemma 2.1, and the algebraic-closure necessity Note 1.6
  (`main.tex:235–239`).
- `Papers/arxiv_2509_05009/OrderTwoEsymm.lean`: Claim 2.2, Example 2.3, Lemma 2.4 and its inductive
  sub-claim (Claim 2.5), Lucas's theorem recall (Theorem 2.7), and Proposition 2.6 together with
  counterexamples at $d = 1$ and prime powers $d = p^r$.
- `Papers/arxiv_2509_05009/OrderTwoEsymmUpper.lean`: Claims 2.8, 2.9, and 2.10, Lemma 1.7
  (`order_two_esp`), Conjecture 2.11 (literal refutation and repaired statement), and
  **Theorem 1.1** (`alg_formulas_esymm_lower_bound`).
- `Papers/arxiv_2509_05009/OrderTwoConjecture.lean`: Complete unconditional proof of the
  intermediate positive-characteristic regime $p \mid (n - d + 1)$ and
  $p^{\lfloor\log_p d\rfloor + 1} \nmid (n - d + 1)$ (`orderTwoDim_esymm_eq_of_not_pow_dvd`),
  resolving the repaired **Conjecture 2.11** (`orderTwoEsymmDimConjectureRepaired_holds`) and
  establishing the full characteristic-free dichotomy `order_two_esp_iff`.
- `Papers/arxiv_2509_05009/SymmetricModel.lean`: Lemma 3.1 (`powers_free`, `powers_free_border`),
  Claims 3.2 and 3.7 (proved over arbitrary fields of characteristic 2 or $p$, without needing
  algebraic closure), Claim 3.3 (proved over any field of characteristic 2 in which $z^3 + 1$
  splits, without needing algebraic closure), Corollary 3.4 (with $1 \le k$ and
  `[IsAlgClosed F]`), Lemma 3.10 (`border_shift_linear_factor`), and Theorem 3.9
  (`border_depth_three_to_border_sum_sym`).
- `Papers/arxiv_2509_05009/Metapolynomial.lean`: Multilinear partition-metapolynomial framework
  (including the general $m$-reducible bound $m(p-1) < \ell$ in `pos_char_not_border_sum_reducibles`)
  and the characteristic-2 border lower bounds for disjoint blocks (Claims 3.5 and 3.6).
- `Papers/arxiv_2509_05009/BorderLowerBound.lean`: Formal Hessian-rank and Krull-dimension border
  lower bound for odd primes $p \ge 3$, establishing the exact unmodified Claim 3.8 bound
  $k(p-1) < \ell$ (`pos_char_not_in_border_sum_sym`) for all primes $p$.
- `Papers/arxiv_2509_05009/MainTheorems.lean`: Quantitative and asymptotic $k = o(n)$ forms of
  **Theorem 1.2** (`esm_rep_lower_bound`, `esm_rep_not_littleO`) and **Theorem 1.3**
  (`border_depth_three_lower_bound`, `border_depth_three_not_littleO`), plus unconditional
  non-vacuity witnesses in characteristics 2 and 3.

## Statement Mapping

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2509_05009.*`) | Notes |
|---|---|---|
| Theorem 1.1 (`thm:alg_formulas`, L172–174) | `alg_formulas_esymm_lower_bound` | Exact bound $d(n-d) \le 6\,\mathrm{leafSize}(\Phi)$ over any field |
| Theorem 1.2 (`thm:esm_rep`, L179–186) | `esm_rep_lower_bound`, `esm_rep_not_littleO` | Both quantitative $k(p-1) < \lfloor n/(p+1)\rfloor$ and $k = o(n)$ |
| Theorem 1.3 (`thm:main`, L191–193) | `border_depth_three_lower_bound`, `border_depth_three_not_littleO` | Both quantitative and $k = o(n)$ forms |
| Lemma 1.5 (`lem:kumar_lemma`, L220–227) | `kumar_lemma`, `kumar_lemma_affineDim` | Proved via homogenization and specialization (`ringKrullDim_spec_zero_ge`) |
| Note 1.6 (L235–239) | `note_algClosed_necessary_real`, `note_algClosed_necessary_complex` | Algebraic closure necessity for $f = (x_1^2 + \dots + x_n^2)^2$ |
| Lemma 1.7 (`lem:order_two_esp`, L249–264) | `order_two_esp`, `order_two_esp_iff`, `order_two_esp_second_half_counterexample` | Sharp repairs plus complete iff dichotomy from `OrderTwoConjecture.lean` |
| Lemma 2.1 (`lem:formula_lower_bound`, L337–342) | `formula_lower_bound`, `formula_lower_bound_affineDim`, `formula_lower_bound_real`, `formula_lower_bound_counterexample_nonhomogeneous` | Adds homogeneity hypothesis and provides `affineDim` bridge; see Formalization Notes |
| Claim 2.2 (`clm:char_zero_esp_sing`, L344–348) | `orderTwoZeroSet_esymm_charZero`, `orderTwoDim_esymm_charZero`, `char_zero_esp_sing_literal_counterexample` | Corrects `i ∈ I` to `i ∉ I`; see Formalization Notes |
| Example 2.3 (L354–361) | `example_esymm_five_two_char_two` | Constant-vector line in $V_2(e_2^5)$ in char 2 |
| Lemma 2.4 (`lem:esp_sing_nonzero`, L375–377) | `orderTwoDim_esymm_le`, `affineDim_orderTwoZeroSet_esymm_le` | $\dim V_2(e_d^n) \le d - 1$ over any field |
| Claim 2.5 (L397–403) | `card_image_le_of_sum_esymm_erase_eq_zero`, `mem_distinctCoordSet_of_card_image_le` | Distinct coordinate bound inside Lemma 2.4 |
| Proposition 2.6 (`prop:esp_sing_lower`, L440–442) | `orderTwoDim_esymm_ge_sub_one`, `esp_sing_lower_counterexample_d_eq_one`, `esp_sing_lower_counterexample_prime_pow` | Sharp $2 \le d$ and $p^{\lfloor\log_p d\rfloor + 1}$ repair; see Formalization Notes |
| Theorem 2.7 (Lucas's Theorem, L474–480) | `lucas_theorem_recall` | Direct recall of Mathlib's `Choose.choose_modEq_prod_range_choose_nat` |
| Claim 2.8 (L507–509) | `orderTwoDim_esymm_eq_of_not_dvd` | $\dim V_2(e_d^n) = d - 2$ when $(n - d + 1 : F) \ne 0$ |
| Claim 2.9 (L564–566) | `orderTwoDim_esymm_eq_of_lt_two_mul` | $\dim V_2(e_d^n) = d - 2$ when $d \le n < 2d - 1$ |
| Claim 2.10 (L595–597) | `partition_singletons_ge` | Block-size bound $L_i \le N + 2$ |
| Conjecture 2.11 (L610–618) | `orderTwoEsymmDimConjectureLiteral`, `not_orderTwoEsymmDimConjectureLiteral`, `orderTwoEsymmDimConjectureRepaired`, `orderTwoEsymmDimConjectureRepaired_holds`, `orderTwoDim_esymm_eq_of_not_pow_dvd` | Refutation of literal $\lceil \log_p d \rceil$ form and complete unconditional proof of repaired dichotomy |
| Lemma 3.1 (`lem:powers_free`, L730–733) | `powers_free`, `powers_free_border` | Exact and border forms |
| Claim 3.2 (`clm:char_two_deg_two`, L767–769) | `char_two_deg_two_in_sym` | Valid over arbitrary fields of characteristic 2 |
| Claim 3.3 (`clm:char_two_esp_to_reduc`, L785–790) | `char_two_deg_three_in_sym_iff` | Exact characterization of degree-3 forms in $\mathrm{Sym}$ in char 2 (assuming $z^3 + 1$ splits in $F$); see Formalization Notes |
| Corollary 3.4 (`cor:esp_sums_to_reduce`, L812–817) | `char_two_deg_three_in_sum_sym_iff` | Adds tacit $1 \le k$ hypothesis; see Formalization Notes |
| Claim 3.5 (`clm:char_two_sym`, L836–838) | `char_two_not_in_border_sym` | $x_1y_1z_1 + x_2y_2z_2 \notin \overline{\mathrm{Sym}}_3$ in char 2 |
| Claim 3.6 (`clm:sum_char_two`, L889–891) | `char_two_not_in_border_sum_sym` | $\sum_{i=1}^\ell x_iy_iz_i \notin \overline{\Sigma^{[k]}\mathrm{Sym}}_3$ for $k < \ell$ |
| Claim 3.7 (`clm:esr_to_reduce`, L926–931) | `pos_char_sym_to_reducibles` | Degree-$(p+1)$ $\mathrm{Sym}$ decomposition into $(p-1)$ reducibles + linear powers |
| Claim 3.8 (L949–956) | `pos_char_not_in_border_sum_sym` | Exact unmodified bound $k(p-1) < \ell$ for all primes $p$ |
| Theorem 3.9 (`thm:depth_three_to_sym`, L1007–1009) | `border_depth_three_to_border_sum_sym` | Reduction $\overline{\Sigma^{[k]}\Pi\Sigma} \subseteq \overline{\Sigma^{[k]}\mathrm{Sym}}_d$ |
| Lemma 3.10 (L1023–1025) | `border_shift_linear_factor` | Border shifting of a constant-term linear factor |
| Proposition B.1 (`prop:formula_vertex_pick`, L1115–1119) | `formula_vertex_pick` | Subformula peeling at formal degree in $[t, 2t - 1]$ |
| Proposition B.2 (`prop:formal_dgree_reduce`, L1136–1144) | `formal_degree_reduce` | Formula decomposition with $\le 3s/d'$ products |
| Non-vacuity witnesses | `nonvacuity_witness_char_three`, `nonvacuity_witness_char_two` | Unconditional joint-hypothesis witnesses over $\mathbb{F}_3$ and $\mathbb{F}_2$ |

## Formalization Notes

During formalization of `arXiv:2509.05009v3` (`main.tex`), the following minor statement adjustments
and extensions were identified and verified with machine-checked counterexamples, sharp repairs, and
complete proofs:

1. **Scheme-theoretic dimension `orderTwoDim` vs. `affineDim` (`main.tex` Section 2, Lemma 2.1)**:
   Over non-algebraically closed fields (such as $\mathbb{F}_p$ or $\mathbb{R}$), the set of
   $F$-rational points `orderTwoZeroSet f` can collapse (e.g., Note 1.6 at `main.tex:235–239` over
   $\mathbb{R}$, or $V_2(e_2^3)$ over $\mathbb{F}_2$). Defining
   `orderTwoDim f := ringKrullDim (MvPolynomial (Fin n) F ⧸ orderTwoIdeal f)` faithfully captures
   the algebraic dimension of $V_2(f)$ over every field `F`: it is invariant under field extensions
   (`orderTwoDim_map_eq`), equals `affineDim` of the zero locus over `AlgebraicClosure F`
   (`orderTwoDim_eq_affineDim_algebraicClosure`), and coincides directly with
   `affineDim (orderTwoZeroSet f)` whenever `IsAlgClosed F` (`affineDim_orderTwoZeroSet_eq_orderTwoDim`,
   giving the affine-locus version `formula_lower_bound_affineDim`).
2. **Homogeneity hypothesis in Lemma 2.1 (`main.tex:337–342`, `arXiv:2509.05009v3`)**: The stated
   formula lower bound omits the assumption that $f$ is homogeneous of degree $d$. Without
   homogeneity, $f = x_0^{18} + \sum_{i=1}^{16} x_i^2 \in \mathbb{C}[x_0,\dots,x_{16}]$ has total
   degree $d = 18 \ge 3$, $V_2(f) = \{0\}$ ($\dim V_2(f) = 0$), and an algebraic formula of leaf
   size $50$, violating $d(n - \dim V_2(f)) \le 6|\Phi|$ since $18 \cdot 17 = 306 > 300 = 6 \cdot 50$
   (`formula_lower_bound_counterexample_nonhomogeneous`). Adding `hf : f.IsHomogeneous d` makes
   Lemma 2.1 hold unconditionally (`formula_lower_bound`), and all downstream uses apply it to
   homogeneous elementary symmetric polynomials $e_d^n$.
3. **Quantifier complement typo in Claim 2.2 (`main.tex:347`, `arXiv:2509.05009v3`)**: The text writes
   `∃ I, |I| = d - 2 ∧ ∀ i ∈ I, a_i = 0` instead of `∃ I, |I| = d - 2 ∧ ∀ i ∉ I, a_i = 0` (at most
   $d - 2$ nonzero coordinates). The literal statement is refuted at $n = 3, d = 2$ by
   `a = (1, 1, 1)` (`char_zero_esp_sing_literal_counterexample`), and the repaired characterization
   is proved in `orderTwoZeroSet_esymm_charZero`.
4. **Boundary cases $d = 1$ and $d = p^r$ in Proposition 2.6 (`main.tex:440–442`), Lemma 1.7
   (`main.tex:249–256`), and Conjecture 2.11 (`main.tex:610–618`, `arXiv:2509.05009v3`)**:
   - At $d = 1$, $e_1^n = \sum_i x_i$ has $\partial_i e_1^n = 1$, so $V_2(e_1^n) = \emptyset$ and
     $\dim V_2(e_1^n) = \bot \ne 0 = d - 1$ (`esp_sing_lower_counterexample_d_eq_one`).
   - When $d = p^r$ is a prime power, $\lceil \log_p d \rceil = r$ does not force the $(r+1)$-st
     base-$p$ digit of $n - d + 1$ to vanish; at $p = 2, d = 2, n = 3$, we have
     $2^{\lceil\log_2 2\rceil} = 2 \mid (3 - 2 + 1)$ and $n \ge 2d - 1$, yet $V_2(e_2^3) = \{0\}$
     has dimension $0 \ne 1$ (`esp_sing_lower_counterexample_prime_pow`,
     `not_orderTwoEsymmDimConjectureLiteral`).
   - Replacing $1 \le d$ by $2 \le d$ and $p^{\lceil\log_p d\rceil}$ by
     $p^{\lfloor\log_p d\rfloor + 1} = p^{\lceil\log_p(d+1)\rceil}$ (which agrees with
     $p^{\lceil\log_p d\rceil}$ whenever $d$ is not a power of $p$) restores Proposition 2.6
     (`orderTwoDim_esymm_ge_sub_one`), Lemma 1.7 (`order_two_esp`), and Conjecture 2.11
     (`orderTwoEsymmDimConjectureRepaired`).
   - Moreover, `OrderTwoConjecture.lean` proves the intermediate positive-characteristic regime
     $p \mid (n - d + 1)$ and $p^{\lfloor\log_p d\rfloor + 1} \nmid (n - d + 1)$
     (`orderTwoDim_esymm_eq_of_not_pow_dvd`), thereby proving repaired Conjecture 2.11
     unconditionally (`orderTwoEsymmDimConjectureRepaired_holds`) and establishing the complete
     dichotomy `order_two_esp_iff` across all fields.
5. **Congruence typo in the second half of Lemma 1.7 (`main.tex:260`, `arXiv:2509.05009v3`)**: The
   bullet prints $n - d + 1 \equiv 0 \pmod p$ instead of $n - d + 1 \not\equiv 0 \pmod p$ (compare
   Claim 2.8 at `main.tex:508`). At $p = 2, d = 2, n = 5$, we have $2 \mid (5 - 2 + 1)$ yet
   $\dim V_2(e_2^5) = 1 \ne 0$ (`order_two_esp_second_half_counterexample`); the corrected condition
   $\neg(p \mid n - d + 1)$ is formalized in `order_two_esp` and `orderTwoDim_esymm_eq_of_not_dvd`.
6. **Nonzero summand count in Corollary 3.4 (`main.tex:812–817`, `arXiv:2509.05009v3`)**: The
   characterization of $\Sigma^{[k]}\mathrm{Sym}$ for degree-3 homogeneous polynomials in
   characteristic 2 implicitly assumes $1 \le k$ (together with algebraic closure of $\mathbb{F}$,
   per Note 1.8). When $k = 0$, $\Sigma^{[0]}\mathrm{Sym} = \{0\}$, whereas the right-hand side
   still allows nonzero sums of cubes $q_1^3 + \dots + q_\ell^3$. Adding `hk : 1 ≤ k` (and
   `[IsAlgClosed F]`) restores the exact equivalence in `char_two_deg_three_in_sum_sym_iff`.
7. **Polynomial splitting in Lemma 3.1 and Claim 3.3 (`main.tex:730–733, 785–809`, `arXiv:2509.05009v3`)**:
   While Claims 3.2 (`char_two_deg_two_in_sym`) and 3.7 (`pos_char_sym_to_reducibles`) hold over
   arbitrary fields of characteristic $2$ or $p$, Lemma 3.1 (`powers_free`, `powers_free_border`)
   requires $z^d + 1$ to split in $F$, and Claim 3.3 (`char_two_deg_three_in_sym_iff`, whose proof
   invokes Lemma 3.1 at $d = 3$) accordingly requires $z^3 + 1$ to split into three linear factors
   over $F$ (automatic when `IsAlgClosed F`, though not satisfied over $\mathbb{F}_2$ itself).
