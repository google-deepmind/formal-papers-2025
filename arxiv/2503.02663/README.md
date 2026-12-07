# Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All notes below refer to compiled text in `main.tex` (`arXiv:2503.02663v1`, 2025-03-04).

1. **Lower summation index in the intermediate `I(s)` formula (`main.tex` line 295)**
   - **Note**: In the intermediate equation for $I(s)$ on line 295, the inner convolution sum is printed starting at $k = 1$,
     $$I(s) = 1 + \frac{1}{2} \sum_{n=1}^{\infty} \sum_{k=1}^{2n} B_{2n-k} B_k s^n + \frac{1}{2} \sum_{n=1}^{\infty} B_n s^n,$$
     omitting the $k = 0$ term $B_{2n} B_0$ (which is present in the recurrence on line 194, in line 243, and in the subsequent derivation on line 314).
   - **Counterexample and formalization**: Evaluating the $s^1$ coefficient gives $[s^1] I(s) = B_3 = 2$, whereas starting the inner sum at $k = 1$ yields $\frac{1}{2}(B_1 B_1 + B_0 B_2) + \frac{1}{2} B_1 = \frac{1}{2}(1 + 1) + \frac{1}{2} = \frac{3}{2} \neq 2$ (`coeff_one_oddNonIsoBinaryTreeSeries_ne_Icc_one` and `oddNonIsoBinaryTreeSeries_ne_Icc_one_series` in `CombinatorialBridges.lean`). Restoring the lower index $k = 0$ recovers the exact expansion (`coeff_oddNonIsoBinaryTreeSeries_of_pos`, `oddNonIsoBinaryTreeSeries_eq_one_add_mk`).

2. **Missing factor $y$ in the eliminated common denominator for $P_0(x, y)$ and $P_1(x, y)$ (`main.tex` lines 596–598)**
   - **Note**: Eliminating $P_0(x, y)$ and $P_1(x, y)$ from the linear system on lines 588–590,
     $$(1 - x y R(x,y)) P_0(x,y) = 1 + x y Q(x,y) P_1(x,y), \qquad (1 - x y R(x,y)) P_1(x,y) = x Q(x,y) P_0(x,y),$$
     gives common denominator $(1 - x y R(x, y))^2 - x^2 y Q(x, y)^2$, whereas lines 596–598 omit the factor $y$ on $x^2 Q(x, y)^2$ and print $(1 - x y R(x, y))^2 - x^2 Q(x, y)^2$.
   - **Counterexample and formalization**: The printed unweighted denominator disagrees with $P_0(x, y)$ at $[x^2 y^0]$ ($0 \neq 1$, since $K_{4,0} = 0$ while the unweighted ratio yields $Q(0,0)^2 = 1$) and with $P_1(x, y)$ at $[x^3 y^0]$ ($0 \neq 1$, since $K_{6,1} = 0$ while the unweighted ratio yields $K_{5,0} + Q(0,0)^3 = 1$) (`coeff_siblingEvenEvenSeries_ne_unweighted_denom_at_two_zero` and `coeff_siblingEvenOddSeries_ne_unweighted_denom_at_three_zero` in `SiblingParamElimination.lean`). The repaired formal-inverse identities with $(1 - x y R(x, y))^2 - x^2 y Q(x, y)^2$ are proved in `siblingEvenEvenSeries_eq_elim_div` and `siblingEvenOddSeries_eq_elim_div`.

3. **Missing factor $x$ on $2 Q(x, y) R(x, y)$ in the unnumbered $R(x, y) - \frac{1}{2} M(x, y)$ display (`main.tex` lines 857–859)**
   - **Note**: Lines 857–859 omit the factor $x$ in the cross term $2 x Q(x, y) R(x, y)$ (printing $2 Q(x, y) R(x, y)$ instead; the factor $x$ is present in Eq. (11) on line 878).
   - **Counterexample and formalization**: Evaluating the constant coefficient gives $\frac{1}{2}$ on the left-hand side ($R(0,0) - \frac{1}{2} M(0,0) = 1 - \frac{1}{2} = \frac{1}{2}$) versus $\frac{3}{2}$ on the right-hand side (`twoColorOddOddSeries_not_literal_unnumbered_display` in `TwoColorSeries.lean`). Restoring $x$ yields the true identity `twoColorOddOddSeries_sub_half_nonIso_eq`.

4. **Missing factors of $2$ in the quadratic equations Eq. (12), Eq. (13) and square-root formulas Eq. (17), Eq. (18) (`main.tex` lines 886–890 and 910–914)**
   - **Note**: Rearranging Eq. (10) and Eq. (11) multiplies the constant-term blocks by $2$ without multiplying the quadratic and linear terms $\frac{x}{2} Q^2 - (1 - x y R) Q$ and $\frac{x y}{2} R^2 - (1 - x Q) R$ by $2$. Subsequently, Eq. (17) and Eq. (18) apply the quadratic formula with leading coefficient $x$ (resp. $x y$) rather than $\frac{x}{2}$ (resp. $\frac{x y}{2}$), introducing an extra factor of $2$ in the denominator and $4$ in the discriminant; the subsequent rearrangement back to $M(x, y)$ on lines 920–964 restores the correct coefficients.
   - **Counterexample and formalization**: On the genuine series, both literal quadratics Eq. (12) and Eq. (13) fail at the constant coefficient ($1 \neq 0$; `twoColorOddEvenSeries_not_literal_quadratic`, `twoColorOddOddSeries_not_literal_quadratic` in `TwoColorElimination.lean`), and both branches of the literal cleared displays Eq. (17) and Eq. (18) fail (`twoColorOddEvenSeries_not_literal_mvPosSqrt_sub`, `twoColorOddEvenSeries_not_literal_mvPosSqrt_add`, `twoColorOddOddSeries_not_literal_mvPosSqrt_sub`, `twoColorOddOddSeries_not_literal_mvPosSqrt_add`). The repaired quadratics (`twoColorOddEvenSeries_quadratic_eq`, `twoColorOddOddSeries_quadratic_eq`, and their half-scaled variants) and positive-branch `mvPosSqrt` identities (`twoColorOddEvenSeries_mvPosSqrt_eq`, `twoColorOddOddSeries_mvPosSqrt_eq`) are proved in `TwoColorElimination.lean`.

5. **Unsubstituted factor $y$ in the displayed specializations of Eq. (56) at $y = 1$ and $(y, z) = (1, 0)$ (`main.tex` lines 1294 and 1300)**
   - **Note**: While the surrounding prose states that setting $y = 1$ in Eq. (56) yields Eq. (53) (line 1291) and setting $(y, z) = (1, 0)$ yields Eq. (2) (line 1297), the displayed formulas on lines 1294 and 1300 retain an unsubstituted symbol $y$ multiplying $S(x, 1, z)^2$ and $S(x, 1, 0)^2$.
   - **Counterexample and formalization**: Interpreting $y$ as a free indeterminate, the literal displayed equations fail at $[x^1 y^0 z^0]$ ($1 \neq \frac{1}{2}$) and $[x^1 y^0]$ ($1 \neq \frac{1}{2}$) respectively (`threeParamSeriesAtYOne_unsubstituted_y_ne` and `threeParamSeriesAtYOneZZero_unsubstituted_y_ne` in `ThreeParamSeries.lean`). With $y$ substituted to $1$, both specialized functional equations hold (`threeParamSeriesAtYOne_functional_eq`, `threeParamSeriesAtYOneZZero_functional_eq`, and `threeParamSeriesAtYOneZZero_eq_nonIsoBinaryTreeSeries`).

## Source & Attribution

- **Title**: *Equivalence Classes Induced by Binary Tree Isomorphism -- Generating Functions*
- **Author(s)**: David Serena, William J Buchanan
- **Copyright**: Copyright © 2025 David Serena, William J Buchanan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.02663 (`arXiv:2503.02663`, formalized from `arXiv:2503.02663v1`, 2025-03-04); arXiv math.CO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalized completely in Lean 4 (`v4.36.0`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) across all compiled sections of `main.tex` (`arXiv:2503.02663v1`), using canonical carriers (`BinaryTree α`, `Sym2 α`, `Quotient (flipSetoid α)`, `PowerSeries ℚ`, `MvPowerSeries (Fin 2) ℚ`, `MvPowerSeries (Fin 3) ℚ`, and `PowerSeries.posSqrt` from `PaperLib.RingTheory.PowerSeries.Sqrt`). All mathematical claims, recurrences, generating-function equations, algebraic eliminations, parameter specializations, and explicit tables (Tables 1–3 and the degree-`≤ 15` expansions of `G(s)` and `G(s)^2`) are proved cleanly with zero `sorry`s and zero extra axioms; minor typographical slips in intermediate source displays are repaired and documented with explicit counterexamples in `## Formalization Notes`.

*(Note on figures: all five figures (Figures 1–5: `Etherington`, `isonumnonisosiblings`, `2colorParam`, `3ParamBTree`, `3ParamBTree2` in the source archive) were inspected directly and match the `BinaryTree.nil` (`n = 0`) convention, root-preserving flip equivalence `Quotient (flipSetoid α)`, and Tables 1–3; harmless figure-overlay label typos appear in `2colorParam.pdf_t` line 29, which repeats `(n, k) = (3, 1)` on the `(3, 2)` row, and `3ParamBTree2.pdf_t` line 21, which duplicates the `(4, 2, 0) & (4, 2, 4)` label.)*

## Module Map

| Module | Mathematical Content |
|:--- |:--- |
| `Papers/arxiv_2503_02663.lean` | Public entry point re-exporting all formalization modules |
| `Papers/arxiv_2503_02663/Defs.lean` | Flip-isomorphism `FlipIso` on `BinaryTree α`, `flipIsoDecide`, `numNonIsoSiblings`, `countLabel`, class cardinality `2 ^ t.numNonIsoSiblings`, two-colored tree sets, and `Quotient (flipSetoid α)` API |
| `Papers/arxiv_2503_02663/OrderedTrees.lean` | Ordered binary trees, Catalan numbers `C_n` and `F(z)`, Wedderburn-Etherington numbers `B_n`, `Quotient (flipSetoid Unit)` cardinality, coupled series `H(s), I(s)`, and Etherington's equation `G(s) = 1 + (s/2)(G(s)^2 + G(s^2))` |
| `Papers/arxiv_2503_02663/MvSeries.lean` | Degree-`≤ 15` expansions of `G(s)` and `G(s)^2`, multivariate formal square root `mvPosSqrt`, and row-finite embeddings `embedPolyPowerSeries` / `embedMvPolyPowerSeries` |
| `Papers/arxiv_2503_02663/SiblingParam.lean` | Two-parameter sibling counts `K_{n,ℓ}`, `Quotient (flipSetoid Unit)` cardinality bridge, base cases, Table 1 (`0 ≤ n ≤ 11`), `C_n` and `B_n` row sums, and tightened summation bounds |
| `Papers/arxiv_2503_02663/SiblingParamSeries.lean` | Bivariate series `L(x, y)`, parity components `P, Q, R, P₀, P₁`, parity decompositions, and the coupled functional system |
| `Papers/arxiv_2503_02663/SiblingParamElimination.lean` | Formal-inverse and `mvPosSqrt` elimination, denominator formalization note witness, main bivariate functional equation Eq. (7), uniqueness, and `y = 1, 2` specializations |
| `Papers/arxiv_2503_02663/TwoColorTrees.lean` | Two-colored counts `B_{n,k}`, parity recurrences, `Quotient (flipSetoid Bool)` bridge, color-flip symmetry, Table 2 (`0 ≤ n ≤ 10`), and tightened summation bounds |
| `Papers/arxiv_2503_02663/TwoColorSeries.lean` | Bivariate two-color series `M(x, y)`, parity components, `y = 0` specializations, and coupled equations (with line 857–859 formalization note witness) |
| `Papers/arxiv_2503_02663/TwoColorElimination.lean` | Quadratic and `mvPosSqrt` elimination (with factor-of-2 formalization note witnesses), formal-inverse formulas, full elimination chain, Eq. (53), and uniqueness |
| `Papers/arxiv_2503_02663/ThreeParamTrees.lean` | Three-parameter counts `K_{n,ℓ,c}`, `p, q, r` parity recurrences, `Quotient (flipSetoid Bool)` bridge, symmetry, weighted row sum, and Table 3 (`0 ≤ n ≤ 8`) |
| `Papers/arxiv_2503_02663/ThreeParamSeries.lean` | Trivariate series `S(x, y, z)`, 8-octant decomposition, Eq. (56), Eq. (55), uniqueness, and `z = 0`, `y = 1`, `(y, z) = (1, 0)` specializations (with line 1294/1300 formalization notes witnesses) |
| `Papers/arxiv_2503_02663/CombinatorialBridges.lean` | Manifestation lower bounds (`B_n ≥ 2` for `n > 2`), `H(s)`/`I(s)` expansions (with line 295 formalization note witness), and `K_{n,ℓ,0} = K_{n,ℓ}`, `∑_ℓ K_{n,ℓ,c} = B_{n,c}` |
| `Papers/arxiv_2503_02663/SeriesBridges.lean` | Cross-section generating-function bridges `S(x, y, 0) = L(x, y)` and `S(x, 1, z) = M(x, z)` |
| `## Formalization Notes` | Statement discrepancies and formalization notes with compiling counterexamples |
