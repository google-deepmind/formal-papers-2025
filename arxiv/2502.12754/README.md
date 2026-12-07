# Density of Shapes of Periodic Tori in the Cubic Case (`arXiv:2502.12754`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nguyen-Thi Dang, Nihar Gargava, and Jialun Li, *Density of shapes of
periodic tori in the cubic case* (`arXiv:2502.12754v1`), proved end-to-end **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized theorems or
conjecture axioms. All compiled definitions, lemmas, propositions, and main theorems (including
Dirichlet's unit theorem for orders, Cusick's cubic regulator bound, and Margulis's banana trick)
are formalized from first principles on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.
Three localized statement discrepancies discovered during formalization are proved false via
explicit standard-Lean-axioms counterexamples and repaired cleanly in
[Formalization Notes](#formalization-notes), leaving every downstream theorem intact.

## Formalization Notes

1. **Definition of $h_y$ in Section 2.2 (lines 381–383)**: Prints $\det B_y = \mathrm{disc}(\mathcal{O})$ and scales by
   $\mathrm{disc}(\mathcal{O})^{-1/3}$ instead of $\mathrm{disc}(\mathcal{O})^{-1/6}$, yielding
   determinant $\mathrm{disc}(\mathcal{O})^{-1/2} < 1$ (`errata_eq_def_hy_det_ne_one`).
2. **Lemma 4.2 (lines 808–843)**: Fails as stated at $p = 2, c = 1$
   (`errata_lemma_4_2_counterexample_p_two`); repaired cleanly for odd primes, $c \ge 2$, and
   non-degenerate $p = 2$ (verified on the universal orders).
3. **Section 5.4, Lemma 5.3 (lines 1335–1339)**: Omits the Proposition 4.3 congruences on $(a_1, a_2)$
   (`errata_lemma_5_3_requires_congruence_hypothesis`); repaired in
   `duke_suborder235_pos_unit_shape_eq`.

Notes documenting statement discrepancies found while formalizing Nguyen-Thi Dang, Nihar Gargava,
and Jialun Li, *Density of shapes of periodic tori in the cubic case*
(`arXiv:2502.12754v1`, compiled source `shape-density-periodic-tori.tex`).
Every discrepancy below admits a localized repair preserving all downstream theorems of the paper.
Each disproof / counterexample and amended statement is formalized and proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Determinant and Scaling of $h_y$ in Section 2.2

- **Source location**: `shape-density-periodic-tori.tex:381-383`, Section 2.2 (definition of $h_y$),
  `arXiv:2502.12754v1`.
- **Original statement**: For an oriented $\mathbb{Z}$-basis $y = (y_1, y_2, y_3)$ of an order
  $\mathcal{O}$ in a totally real cubic field $K$, line 383 states
  $\det(\sigma(y_1), \sigma(y_2), \sigma(y_3)) = \mathrm{disc}(\mathcal{O})$ and line 381 defines
  $h_y = \mathrm{disc}(\mathcal{O})^{-1/3} (\sigma(y_1), \sigma(y_2), \sigma(y_3)) \in
  \mathrm{SL}(3, \mathbb{R})$.
- **Note**: Letting $B_y = (\sigma(y_1), \sigma(y_2), \sigma(y_3))$, the discriminant equals
  $\mathrm{disc}(\mathcal{O}) = (\det B_y)^2$ (`det_orderBasisMatrix_sq`). Since every totally real
  cubic order satisfies $\mathrm{disc}(\mathcal{O}) \ge 21$ (`twenty_one_le_discr_of_cubic`), an
  oriented basis ($\det B_y > 0$) has $\det B_y = \sqrt{\mathrm{disc}(\mathcal{O})}$, so
  $$\det\bigl(\mathrm{disc}(\mathcal{O})^{-1/3} B_y\bigr) = \mathrm{disc}(\mathcal{O})^{-1} \det B_y = \mathrm{disc}(\mathcal{O})^{-1/2} < 1 \neq 1.$$
- **Lean witness (`PeriodicTori.lean`)**:
  - `Papers.arxiv_2502_12754.errata_eq_def_hy_det_lt_one`
  - `Papers.arxiv_2502_12754.errata_eq_def_hy_det_ne_one`
- **Formalization**: Define $h_y = (\det B_y)^{-1/3} B_y = \mathrm{disc}(\mathcal{O})^{-1/6} B_y$
  (`Papers.arxiv_2502_12754.orderBasisSL3`, `orderBasisSL3_coe_eq_det_rpow`), which satisfies
  $\det h_y = 1$. Since $h_y$ only differs from $B_y$ by a nonzero scalar, conjugation
  $h_y^{-1} \Psi(x) h_y = B_y^{-1} \Psi(x) B_y$ and all downstream results in Section 2.2 onward
  hold verbatim.

---

### 2. Exceptional $p = 2, c = 1$ Case in Lemma 4.2

- **Source location**: `shape-density-periodic-tori.tex:808-843`, Section 4, Lemma 4.2,
  `arXiv:2502.12754v1`.
- **Original statement**: For any non-torsion unit $b \in \mathcal{O}^\times$ and any prime $p$,
  there exist integers $l_1, l_2 \ge 1$ such that for all $c \ge 1$,
  $$b^n \in \mathbb{Z} + p^c \mathcal{O} \iff l_1 p^{\max(c - l_2, 0)} \mid n.$$
- **Note**: The inductive proof uses
  $(a + p^c y)^m \equiv a^m + m a^{m-1} p^c y \pmod{p^{c+1}\mathcal{O}}$, which holds when
  $p \ne 2$ or $c \ge 2$, but fails when $p = 2$ and $c = 1$: the $k = 2$ binomial term gives
  $(a + 2y)^2 = a^2 + 4(a y + y^2)$, so even if $b^{l_1} = a + 2y \notin \mathbb{Z} + 4\mathcal{O}$,
  it can happen that $a y + y^2 \in \mathbb{Z} + 2\mathcal{O}$ and therefore
  $b^{2 l_1} \in \mathbb{Z} + 8\mathcal{O}$. In that situation $l_2 = 1$ forces the minimal positive
  period to jump from $l_1$ at $c = 1$ to $2 l_1$ at $c = 2$ while remaining $2 l_1$ at $c = 3$,
  contradicting $l_1 2^{\max(c - l_2, 0)}$ for any $l_1, l_2 \ge 1$.
- **Lean witness (`SuborderCongruence.lean`)**:
  - `Papers.arxiv_2502_12754.errata_lemma_4_2_counterexample_p_two`: constructs the monogenic
    totally real cubic order $\mathcal{O} = \mathbb{Z}[\theta]$ for $f(X) = X^3 - 2X^2 - 6X - 1$
    ($\mathrm{disc}(f) = 733$) and non-torsion unit $b = \theta$, proves $\theta \notin \mathbb{Z} +
    2\mathcal{O}$, $\theta^2 \notin \mathbb{Z} + 2\mathcal{O}$, $\theta^3 \in \mathbb{Z} + 2\mathcal{O}$,
    $\theta^3 \notin \mathbb{Z} + 4\mathcal{O}$, and $\theta^6 \in \mathbb{Z} + 8\mathcal{O}$, and
    deduces that no $l_1, l_2 \ge 1$ satisfy the equivalence for all $c \ge 1$.
- **Formalization**: Formalized in three sharp versions in `SuborderCongruence.lean`:
  1. `Papers.arxiv_2502_12754.unit_pow_mem_intAddSmulOrder_prime_pow_of_odd`: holds as stated for
     every odd prime $p \ne 2$ and all $c \ge 1$.
  2. `Papers.arxiv_2502_12754.unit_pow_mem_intAddSmulOrder_prime_pow_of_two_le`: holds for every
     prime $p$ (including $p = 2$) with $l_2 \ge 2$ and all $c \ge 2$.
  3. `Papers.arxiv_2502_12754.unit_pow_mem_intAddSmulOrder_two_pow`: holds at $p = 2$ for all
     $c \ge 1$ under the non-degeneracy hypothesis
     $b^{l_1} \in \mathbb{Z} + 4\mathcal{O} \lor b^{2 l_1} \notin \mathbb{Z} + 8\mathcal{O}$.
  In `UniversalSuborders.lean` (`univ1Unit_period_prime`, `univ3Unit_period_prime`), this
  non-degeneracy condition is verified for both universal orders at $p = 2$, so Proposition 4.3
  (`dukeOrder_suborder_units_iff`) holds unconditionally for all distinct primes including $2$.

---

### 3. Omitted Congruence Hypotheses in Section 5.4, Lemma 5.3

- **Source location**: `shape-density-periodic-tori.tex:1335-1339`, Section 5.4, Lemma 5.3,
  `arXiv:2502.12754v1`.
- **Original statement**: Let $\mathcal{O}_{c,d,r}$ be as defined in Section 4 with
  $(p_1, p_2, p_3) = (2, 3, 5)$; then
  $[\psi(\mathcal{O}_{c,d,r}^\times)] = [\psi(\mathcal{O}_{c,d,r}^{\times,+})]$ in
  $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$.
- **Note**: The proof invokes the $(l_1, l_2, l_3) = (7, 8, 24)$ congruence description from
  Section 5.1 (defining display for $L_{c,d,r}$, line 949), which holds only when $(a_1, a_2)$
  satisfies the Proposition 4.3 congruence hypotheses modulo $(2^c, 3^d, 5^r)$ (as well as
  $a_1, a_2 - a_1 > C$). Without those congruences, the index-$2$ positive-unit sublattice can have
  a strictly different shape in $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$.
- **Lean witness (`SuborderEval235.lean`)**:
  - `Papers.arxiv_2502_12754.errata_lemma_5_3_requires_congruence_hypothesis`: exhibits
    $(a_1, a_2) = (30 \cdot 2^{150}, 60 \cdot 2^{150})$ (above `dukeThreshold`, divisible by $30$)
    and $c = d = r = 1$ ($M = 30$), showing that
    $\mathcal{O}_{1,1,1}^\times = \{\pm b_1^m b_2^n \mid 3 \mid m + n\}$ while
    $\mathcal{O}_{1,1,1}^{\times,+} = \{b_1^m b_2^n \mid 3 \mid m + n \land 2 \mid n\}$, and proves
    `cubicOrderUnitShape σ O₁ ≠ cubicOrderPosUnitShape σ O₁`.
- **Formalization**: Formalized in `Papers.arxiv_2502_12754.duke_suborder235_pos_unit_shape_eq` by
  explicitly including $c, d, r \ge 1$, the threshold bounds on $a_1, a_2 - a_1$, and the six
  $(2^c, 3^d, 5^r)$ congruence conditions from Proposition 4.3, all of which hold for the CRT
  sequence (`crtA1`, `crtA2`) used in the proof of Theorem 1.2 / Section 5.4.

---

### 4. Minor Typographical and Indexing Notes

1. **Section 3 determinant expansion (`shape-density-periodic-tori.tex:591`)**: Prints
   $\det \begin{smallmatrix} y_1 + y_2 & y_1 \\ y_1 & y_1 + y_3 \end{smallmatrix} = y_1 y_2 + y_2 y_3 + y_2 y_3$
   instead of $y_1 y_2 + y_2 y_3 + y_3 y_1$. Subsequent calculations (lines 643–667) use the true
   value (`duke_leading_det_eq` in `CubicFamily.lean`).
2. **Section 4, Proposition 4.3 (`shape-density-periodic-tori.tex:849`)**: Writes $c, d, r \in
   \mathbb{N}$, following the positive-integer convention ($c \ge 1$ in Lemma 4.2, line 812); at
   $c = 0$, $\mathbb{Z} + p_1^0 \mathcal{O} = \mathcal{O}$ gives trivial congruence condition $1 \mid n$
   rather than $l_1 \mid n$. The formalization `dukeOrder_suborder_units_iff` assumes $c, d, r \ge 1$.
3. **Section 5.1 period notation (`shape-density-periodic-tori.tex:936`)**: Writes "$l_3 = 1$" as a
   typo for "$j_3 = 1$"; line 939 and the defining display for $L_{c,d,r}$ (Section 5.1, line 949)
   use the computed value $(l_1, l_2, l_3) = (7, 8, 24)$ (`univ3Unit_period_five` in
   `UniversalSuborders.lean`).
4. **Section 5.1, Lemma 5.1 (`shape-density-periodic-tori.tex:1019`)**: States
   $V = \begin{pmatrix} 1 & 1 \\ 0 & -1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})$, whereas
   $\det V = -1$ ($V \in \mathrm{GL}(2, \mathbb{Z})$). Since
   $\det \begin{pmatrix} -1 & 1 \\ 2 & -1 \end{pmatrix} = -1$ as well, $\det g = 192 > 0$
   (`det_smithMatrixG_pos`) and $L_{c,d,r} = g \Lambda_{c,d,r}$ holds unchanged (in fact for all
   $c \ge 4$, $d \ge 2$, and $r \ge 1$ in `congruenceSublattice235_eq_map_auxLattice235`).
5. **Section 5.2, Proposition 5.2 (`shape-density-periodic-tori.tex:1201-1267`)**: Reuses $c \ge 3$ to
   index $7 \cdot 2^c$ (corresponding to $k = c - 4 \ge 3$, i.e. $c \ge 7$, in the defining display
   for $L_{c,d,r}$ in Section 5.1, line 949, while lines 1241–1256 still print $7 \cdot 2^{c-4}$)
   and writes $d_n, r_n$ in place of $d_n - 2, r_n - 1$ in the diagonal matrix exponents
   (`fivePowersMod` and `sl2UpperHorocycle_mem_closure_auxLatticeShape235` in `LatticeDensity.lean`).

## Source & Attribution

- **Title**: *Density of shapes of periodic tori in the cubic case*
- **Author(s)**: Nguyen-Thi Dang, Nihar Gargava, Jialun Li
- **Copyright**: Copyright © 2025 Nguyen-Thi Dang, Nihar Gargava, Jialun Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.12754 (`arXiv:2502.12754v1`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Foundations

- **Axioms**: Every declaration in `Papers.arxiv_2502_12754` and its `PaperLib` dependencies
  uses strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers reused**:
  - `PaperLib.Dynamics.Homogeneous.BananaTrick` (reusing `Dynamics.specialLinearIntSubgroup`
    from `PaperLib.Dynamics.HomogeneousTeichmullerRigidity.UnimodularLattice` and
    `Dynamics.sl2UpperHorocycle` from `PaperLib.Dynamics.Homogeneous.Mautner`):
    $\mathrm{SL}(2, \mathbb{R}) / \mathrm{SL}(2, \mathbb{Z})$, `Dynamics.planarLatticeShape`,
    `Dynamics.ModularCurveQuot` ($\mathrm{SL}(2, \mathbb{Z}) \backslash \mathbb{H}$),
    `Dynamics.toModularCurve`, and Margulis's horospherical–diagonal density criterion
    (`Dynamics.dense_of_dilation_smul_mem_closure_of_unitInterval_horocycle`).
  - `PaperLib.NumberTheory.NumberField.OrderRegulator`: `TauCeti.GlobalNumberFields.NumberFieldOrder`
    (`unitSubgroup`, `logUnitLattice`, `euclideanLogUnitLattice`, `regulator`,
    `cubicUnitsMulEquiv`, `exists_cubic_fundamental_units`, `covolume_euclideanLogUnitLattice_of_cubic`,
    `regOfFamily_cubic_eq_abs_sub`, `closure_eq_top_of_regOfFamily_lt_two_mul_regulator`, and
    Cusick's cubic regulator bound `cusick_regulator_bound`).
- **Figures (the source archive)**: Figure 1 (`arc_points_5_200_4000.pdf` and
  `Hecke_density_cusped_10-10-10.pdf`) illustrates numerical sample points of shapes from Lemma 3.5
  and Lemma 5.1 in a fundamental domain of $\mathrm{SL}(2, \mathbb{Z}) \backslash \mathbb{H}$; no
  definitions or proofs in the paper rely on the plotted data.

## Module Map

- `Papers/arxiv_2502_12754.lean`: Top-level umbrella re-exporting all paper modules.
- `Papers/arxiv_2502_12754/Defs.lean`: Quotient spaces `SL3Quotient` and `WeylChamberSpace`,
  diagonal subgroups `posDiagSubgroup` ($A$) and `signDiagSubgroup` ($M$, $|M| = 4$), Cartan
  subspace `CartanSubspace`, `cartanExp`, `cartanToEuclidean2`, `cartanToPlane`, and
  `cartanLatticeShape`.
- `Papers/arxiv_2502_12754/CubicOrders.lean`: Diagonal/logarithmic embeddings `cubicDiagEmbed` and
  `cubicLogEmbed`, unit-lattice shapes `cubicOrderUnitShape` and `cubicOrderPosUnitShape`,
  `monogenicOrder` (Example 2.1), Dirichlet's unit theorem (`dirichlet_unit_theorem_cubic_order`),
  and Cusick's bound (`cusick_cubic_order_regulator_bound`).
- `Papers/arxiv_2502_12754/PeriodicTori.lean`: Periodic tori (`IsPeriodicWeylTorus`,
  `IsPeriodicSL3Torus`), compactness equivalence, oriented bases `orderBasisSL3`, `orderUnitGL3`,
  Lemma 2.5 (`order_gamma_inter_sl3`), Lemma 2.6 (`weylTorusShape_cubicOrderWeylOrbit`),
  Remark 2.7(4) (`sl3TorusShape_cubicOrderSL3Orbit`), and Section 2.2 $h_y$ scaling witness
  (`errata_eq_def_hy_det_ne_one`).
- `Papers/arxiv_2502_12754/CubicFamily.lean`: Cubic family $X(X - a_1)(X - a_2) - 1$, root bounds
  (Lemma 3.1), regulator and discriminant asymptotics (Lemmas 3.2–3.3), unit generators above
  threshold (Proposition 3.4), and positive-unit generation
  (`duke_totallyPosOrderUnits_generated_above_threshold`).
- `Papers/arxiv_2502_12754/CubicFamilyArc.lean`: Rescaled shape basis `dukeShapeGL2` and
  approximation (Lemma 3.5), plus geodesic arc closure in $\mathrm{SL}(2, \mathbb{Z}) \backslash
  \mathbb{H}$ (Proposition 3.6).
- `Papers/arxiv_2502_12754/Suborders.lean`: Suborders $\mathbb{Z} + m\mathcal{O}$ (`intAddSmulOrder`)
  and prime-power intersection (Lemma 4.1).
- `Papers/arxiv_2502_12754/SuborderCongruence.lean`: Repaired prime-power unit periodicity
  theorems (Lemma 4.2 for odd $p$, $c \ge 2$, and non-degenerate $p = 2$) plus the explicit
  $p = 2, c = 1$ counterexample (`errata_lemma_4_2_counterexample_p_two`).
- `Papers/arxiv_2502_12754/UniversalSuborders.lean`: Monogenic congruence transfer and exact
  $(2, 3, 5)$ and all-prime periods on the universal cubic orders $X^3 - X^2 - 1$ and
  $X(X - 1)^2 - 1$.
- `Papers/arxiv_2502_12754/LatticeDensity.lean`: $(2, 3, 5)$ congruence lattices, Smith normal form
  factorization $L_{c,d,r} = g \Lambda_{c,d,r}$ (Lemma 5.1), and density of $\{[\Lambda_{c,d,r}]\}$
  (Proposition 5.2).
- `Papers/arxiv_2502_12754/SuborderEval235.lean`: Proposition 4.3 (`dukeOrder_suborder_units_iff`),
  $(2, 3, 5)$ suborder shapes (`cubicOrderUnitShape_dukeOrder_suborder235`), Section 5.4 Lemma 5.3
  (`duke_suborder235_pos_unit_shape_eq`), and omitted-congruence counterexample
  (`errata_lemma_5_3_requires_congruence_hypothesis`).
- `Papers/arxiv_2502_12754/MainTheorems.lean`: CRT sequence (`crtA1`, `crtA2`), Section 5.3
  suborder shape density (`dense_dukeSuborder235_unit_shapes`), Theorems 1.1 and 1.2 / 5.4, and an
  explicit intended-domain witness (`exists_dukeSuborder235_periodicTori_witness`).
- [Formalization Notes](#formalization-notes): Details of the three formalized statement
  discrepancies and minor typographical notes.

## Source Correspondence

| Source item (`shape-density-periodic-tori.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| §1, Theorem 1.1 (L188–192) | `dense_periodicWeylTorus_shapes` | Density of periodic torus shapes in $M \backslash \mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ |
| §1, Theorem 1.2 (L203–205) | `dense_periodicSL3Torus_shapes` | Density of periodic torus shapes in $\mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ |
| §2.1, Example 2.1 (L310–319) | `monogenicOrder`, `monogenicOrder_discr_eq_poly_discr`, `monogenicCubicOrder_discr_eq_prod_sub_sq` | Monogenic cubic order discriminant and Vandermonde product |
| §2.1, Theorem 2.2 (L323–331) | `dirichlet_unit_theorem_cubic_order` | Dirichlet's unit theorem for cubic orders (`OrderRegulator`) |
| §2.1, Definition 2.3 (L333–351) | `cubicLogEmbed`, `cubicOrderCartanLattice`, `covolume_cubicOrderCartanLattice`, `cubicOrderUnitShape` | Regulator covolume $\sqrt{3}\, R(\mathcal{O})$ and unit shape |
| §2.1, Theorem 2.4 (L354–362) | `cusick_cubic_order_regulator_bound` | $R(\mathcal{O}) \ge \frac{1}{16}\log^2(\mathrm{disc}(\mathcal{O})/4)$ (`OrderRegulator`) |
| §2.2, Definition of $h_y$ (L379–387) | `orderBasisSL3`, `errata_eq_def_hy_det_ne_one` | Repaired scaling $\mathrm{disc}(\mathcal{O})^{-1/6}$ (Formalization Notes §1) |
| §2.2, Lemma 2.5 (L390–409) | `order_gamma_inter_sl3` | $h_b \gamma h_b^{-1} \in M A \iff \gamma \in \gamma_b(\mathcal{O}^\times)$ |
| §2.2, Lemma 2.6 (L414–423) | `isPeriodicWeylTorus_cubicOrderWeylOrbit`, `weylOrbitPeriods_cubicOrderWeylOrbit`, `weylTorusShape_cubicOrderWeylOrbit` | Period lattice $\psi(\mathcal{O}^\times)$ and shape of $F_{\mathcal{O}}$ |
| §2.2, Remark 2.7(4) (L437–442) | `isPeriodicSL3Torus_cubicOrderSL3Orbit`, `sl3OrbitPeriods_cubicOrderSL3Orbit`, `sl3TorusShape_cubicOrderSL3Orbit` | Positive-unit period lattice $\psi(\mathcal{O}^{\times,+})$ and shape of $F^+_{\mathcal{O}}$ |
| §3, Lemma 3.1 (L461–479) | `duke_roots_bounds` | Localization of the three real roots of $X(X - a_1)(X - a_2) - 1$ |
| §3, Lemma 3.2 (L491–581) | `duke_units_regulator_approx`, `duke_leading_det_eq` | Covolume / regulator approximation for $\langle \alpha, \alpha - a_1 \rangle$ |
| §3, Lemma 3.3 (L595–619) | `duke_discriminant_approx` | Approximation $\frac{1}{2}\log(\mathrm{disc}(\mathcal{O})/4) = y_1 + y_2 + y_3 + \varepsilon$ |
| §3, Proposition 3.4 (L622–673) | `duke_units_generated_above_threshold`, `duke_totallyPosOrderUnits_generated_above_threshold` | Explicit unit and positive-unit generators above `dukeThreshold` |
| §3, Lemma 3.5 (L685–707) | `dukeShapeGL2`, `duke_shape_basis_approx` | Rescaled period basis convergence to $(-1-\lambda, \lambda, 1), (\lambda, -1-\lambda, 1)$ |
| §3, Proposition 3.6 (L729–743) | `unitCircleArc`, `duke_bounded_shapes_closure_contains_arc` | Closure contains the modular geodesic arc $\mathrm{SL}(2, \mathbb{Z}) \cdot B_0$ |
| §4, Lemma 4.1 (L754–780) | `intAddSmulOrder_prime_powers_inter` | Prime-power suborder intersection identity |
| §4, Lemma 4.2 (L808–843) | `unit_pow_mem_intAddSmulOrder_prime_pow_of_odd`, `unit_pow_mem_intAddSmulOrder_prime_pow_of_two_le`, `unit_pow_mem_intAddSmulOrder_two_pow`, `errata_lemma_4_2_counterexample_p_two` | Repaired for odd $p$, $c \ge 2$, and non-degenerate $p = 2$; counterexample at $p = 2, c = 1$ (Formalization Notes §2) |
| §4, Proposition 4.3 (L845–907) | `dukeOrder_suborder_units_iff` | Matrix congruence system for $\mathcal{O}_{c,d,r}^\times$ ($c, d, r \ge 1$) |
| §5.1, $(2, 3, 5)$ periods and $L_{c,d,r}$ (L923–951) | `univ1Unit_period_two`, `univ1Unit_period_three`, `univ3Unit_period_five`, `dukeOrder_suborder235_units_iff` | Exact parameters $(l_1, l_2, l_3) = (7, 8, 24)$, $(j_1, j_2, j_3) = (1, 1, 1)$ |
| §5.1, Lemma 5.1 (L956–1103) | `smithMatrixG`, `congruenceSublattice235_eq_map_auxLattice235`, `planarLatticeShape_congruenceSublattice235` | Factorization $L_{c,d,r} = g \Lambda_{c,d,r}$ and shape equivariance |
| §5.2, Proposition 5.2 (L1120–1284) | `dense_auxLatticeShape235_ge_four_two_two`, `dense_auxLatticeShape235` | Density of $\{[\Lambda_{c,d,r}]\}$ via diagonal invariance, horocycle piece, and banana trick |
| §5.3, Proof of Theorem 1.1 (L1287–1313) | `crtA1`, `crtA2`, `dense_dukeSuborder235_unit_shapes`, `dense_cubicOrderUnitShape` | CRT sequence and density of unit-lattice shapes |
| §5.4, Lemma 5.3 (L1335–1339) | `duke_suborder235_pos_unit_shape_eq`, `errata_lemma_5_3_requires_congruence_hypothesis` | Repaired with Proposition 4.3 congruences; counterexample without them (Formalization Notes §3) |
| §5.4, Theorem 5.4 (L1362–1364) | `dense_cubicOrderPosUnitShape`, `dense_periodicSL3Torus_shapes`, `exists_dukeSuborder235_periodicTori_witness` | Density of positive-unit shapes and periodic tori in $\mathrm{SL}(3, \mathbb{R}) / \mathrm{SL}(3, \mathbb{Z})$ |
