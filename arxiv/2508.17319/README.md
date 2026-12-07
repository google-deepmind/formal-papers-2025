# Lean 4 Formalization of *Leibniz Rings: some basic and structural results* (`arXiv:2508.17319v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the preprint *"Leibniz Rings: some basic and
structural results"* by L. A. Kurdachenko, O. O. Pypka, and M. M. Semko (`arXiv:2508.17319v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
external axioms.

## Formalization Notes

The notes below record statement discrepancies and omitted classification branches encountered while
formalizing L. A. Kurdachenko, O. O. Pypka, and M. M. Semko, *"Leibniz Rings: some basic and
structural results"*, `arXiv:2508.17319v1` (`LRings.tex`), together
with the corresponding Lean 4 repairs and compiling counterexamples in
`namespace Papers.arxiv_2508_17319` proved under standard Lean axioms.

---

### 1. Corollary 15 (`\label{C15}`, `LRings.tex:377–379`) — 2-Torsion in Symmetric Perfect Leibniz Rings

- **Source statement (`arXiv:2508.17319v1`, lines 377–379)**:
  > *"Let $L$ be a symmetric Leibniz ring. Then the anticenter of $L$ contains $[L,L]$. In
  > particular, if $L=[L,L]$, then $L$ is a Lie ring."*
- **Discussion**:
  The first assertion $[L, L] \le \alpha(L)$ holds unconditionally (`cor15_derivedIdeal_le_anticenter`).
  When $L = [L, L]$, every $a \in L$ belongs to $\alpha(L)$, which gives $[a, a] = -[a, a]$, i.e.
  $2[a, a] = 0$. When $(L, +)$ has no $2$-torsion, this forces $[a, a] = 0$ so $L$ is a Lie ring.
  When $(L, +)$ has $2$-torsion, however, $2[a, a] = 0$ does not imply $[a, a] = 0$.
  Indeed, let $L = (\mathbb{Z}/2\mathbb{Z})^4$ with basis $e_1, e_2, e_3, e_4$ and symmetric bracket
  $$[e_1, e_2] = [e_2, e_1] = e_3,\quad [e_2, e_3] = [e_3, e_2] = e_1,\quad
    [e_3, e_1] = [e_1, e_3] = e_2,$$
  $$[e_1, e_1] = [e_2, e_2] = e_4,\quad [e_3, e_3] = 0,\quad [e_4, -] = [-, e_4] = 0.$$
  Over $\mathbb{Z}/2\mathbb{Z}$, the cross-product on $\langle e_1, e_2, e_3 \rangle$ is a simple
  perfect Lie algebra, and the symmetric bilinear form $(x, y) \mapsto x_1 y_1 + x_2 y_2$ is a
  Leibniz $2$-cocycle because $x_1 (y_2 z_3 + y_3 z_2) + x_2 (y_3 z_1 + y_1 z_3)$ is symmetric in
  $(x, y)$ modulo $2$. Thus $L$ is a symmetric Leibniz ring with $[L, L] = L$, yet
  $[e_1, e_1] = e_4 \ne 0$.
- **Lean formalization (`IdealsAndSeries.lean`)**:
  - Unconditional first part: `cor15_derivedIdeal_le_anticenter`.
  - Repaired second part (assuming `(∀ x : L, 2 • x = 0 → x = 0)`):
    `cor15_lie_of_derivedIdeal_eq_top_of_two_torsionFree`.
  - Counterexample: `CounterexampleC15`, `CounterexampleC15.instLeftLeibnizRing`,
    `counterexampleC15_isSymmetricLeibniz`, `counterexampleC15_derivedIdeal_eq_top`,
    `counterexampleC15_exists_lie_self_ne_zero`, and `counterexampleC15_not_lieRing`.

---

### 2. Section 3 — Right Center of $L_3$ (`LRings.tex:515`)

- **Source statement (`arXiv:2508.17319v1`, line 515)**:
  For $L_3 = \langle c \rangle \oplus \langle d \rangle \cong C_p \oplus C_p$ with
  $[c, c] = [c, d] = d$ and $[d, c] = [d, d] = 0$, line 515 writes
  $$\zeta^{\mathrm{right}}(L_3) = \zeta(L_3) = \langle 0 \rangle.$$
- **Discussion**:
  For any $x = u c + v d \in L_3$, $[x, c - d] = u([c, c] - [c, d]) = u(d - d) = 0$. Hence
  $c - d \in \zeta^{\mathrm{right}}(L_3)$ is an element of order $p$, giving
  $\zeta^{\mathrm{right}}(L_3) = \langle c - d \rangle \ne \langle 0 \rangle$. Since
  $\zeta^{\mathrm{left}}(L_3) = \langle d \rangle$ and $\langle d \rangle \cap \langle c - d \rangle = \langle 0 \rangle$,
  the two-sided center $\zeta(L_3) = \langle 0 \rangle$ remains trivial.
- **Lean formalization (`CyclicAndPrimeSq.lean`)**:
  `L₃.mem_rightCenter_one_neg_one`, `L₃.one_neg_one_ne_zero`, `L₃.rightCenter_eq`,
  `L₃.rightCenter_ne_bot`, and `L₃.center_eq`.

---

### 3. Section 4 — Centers of $L_4$ and $L_5$ (`LRings.tex:536, 551`)

- **Source statement (`arXiv:2508.17319v1`, lines 536 and 551)**:
  On $C_{p^2} \oplus C_p$:
  - Line 536 writes $\zeta^{\mathrm{left}}(L_4) = \zeta^{\mathrm{right}}(L_4) = \zeta(L_4) = \langle b \rangle$.
  - Line 551 writes $\zeta^{\mathrm{left}}(L_5) = \langle d \rangle$ and
    $\zeta^{\mathrm{right}}(L_5) = \zeta(L_5) = \langle 0 \rangle$.
- **Discussion**:
  Because $[L_4, L_4] = \langle b \rangle$ and $[L_5, L_5] = \langle d \rangle$ have exponent $p$,
  multiplication by $p$ annihilates all brackets in both rings: $[p a, x] = p[a, x] = 0$ and
  $[x, p a] = p[x, a] = 0$. Consequently:
  - In $L_4$, $p a$ is nonzero of order $p$ and central, so
    $\zeta^{\mathrm{left}}(L_4) = \zeta^{\mathrm{right}}(L_4) = \zeta(L_4) = \langle p a \rangle \oplus \langle b \rangle$
    (order $p^2$).
  - In $L_5$, $p c \in \zeta(L_5)$ has order $p$, and $[x, c - d] = 0$ for all $x \in L_5$ with
    $p(c - d) = p c \ne 0$. Hence
    $\zeta^{\mathrm{left}}(L_5) = \langle p c \rangle \oplus \langle d \rangle$ (order $p^2$),
    $\zeta^{\mathrm{right}}(L_5) = \langle c - d \rangle$ (cyclic of order $p^2$), and
    $\zeta(L_5) = \langle p c \rangle$ (order $p$).
- **Lean formalization (`PrimeCubeModels.lean`)**:
  `L₄.pa_mem_center_and_ne_zero`, `L₄.leftCenter_eq`, `L₄.rightCenter_eq`, `L₄.center_eq`;
  `L₅.center_and_rightCenter_witnesses`, `L₅.leftCenter_eq`, `L₅.rightCenter_eq`, `L₅.center_eq`.

---

### 4. Section 4 — Omitted Branches in the $C_{p^2} \oplus C_p$ Classification (`LRings.tex:523–530, 608–621`)

- **Source context (`arXiv:2508.17319v1`, Section 4)**:
  When classifying non-Lie left Leibniz rings on $L = \langle a \rangle \oplus \langle b \rangle \cong C_{p^2} \oplus C_p$
  with $K = \mathrm{Leib}(L)$:
  1. **Order-$p$ kernel $K = \langle p a \rangle = p L$ (lines 523–526)**: Writing $K = \langle u \rangle$,
     every element of order $p$ has the form $t_1(p a) + t_2 b$. Lines 524–526 treat $t_2 \ne 0$
     (giving $L_4$ and $L_5$), leaving out $t_2 = 0$, i.e. $K = \langle p a \rangle = p L$. When
     $K = \langle p a \rangle$, $L / K \cong C_p \oplus C_p$ may be either an abelian or the
     non-abelian $2$-dimensional $\mathbb{F}_p$-Lie algebra (for instance $[a, a] = p a$ with all
     other basis brackets zero, or $[a, a] = p a, [a, b] = b, [b, a] = -b, [b, b] = 0$). Neither is
     isomorphic to $L_4$ or $L_5$ because $\mathrm{Leib}(L_4) \ne p L_4$ and
     $\mathrm{Leib}(L_5) \ne p L_5$.
  2. **Order-$p^2$ kernel with $\beta = 0$ (line 608)**: For $K = \langle p a \rangle \oplus \langle b \rangle$
     and $c = p a$, lines 598–606 show $[a, b] \ne 0$, and line 608 writes
     $[a, b] = \beta b + \gamma c$ assuming $0 < \beta < p$. However, $\beta = 0$ and
     $\gamma \not\equiv 0 \pmod p$ is realized by $[a, a] = b$, $[a, b] = \alpha(p a)$
     ($\alpha \in (\mathbb{Z}/p\mathbb{Z})^\times$), $[b, a] = [b, b] = 0$, which is a class-$3$
     nilpotent left Leibniz ring with $\mathrm{Leib}(L) = \langle p a, b \rangle$ (since
     $[a, a] = b$ and $[a + b, a + b] - [a, a] = \alpha(p a)$).
  3. **Scaling parameter $k \in (\mathbb{Z}/p\mathbb{Z})^\times$ in $L_6$ for $p \ge 3$
     (lines 608–621)**: Normalizing $[a_1, a_1] = p a_1$ fixes the generator $a_1$ modulo
     $K = \langle p a_1, a_2 \rangle$, because scaling $a_1 \mapsto r a_1$ multiplies $[a_1, a_1]$
     by $r^2$ while multiplying $p a_1$ by $r$. The eigenvalue $k \in (\mathbb{Z}/p\mathbb{Z})^\times$
     in $[a_1, a_2] = k a_2$ is therefore an isomorphism invariant; for $p \ge 3$ (e.g. $p = 3$,
     $k = 2$), $L_{6, 2}$ is not isomorphic to $L_6 = L_{6, 1}$.
- **Lean formalization (`PrimeCubeModels.lean`, `PrimeCube.lean`)**:
  - Families and non-isomorphism theorems: `LpK`, `LpK.leibnizKernel_eq_pa`,
    `LpK_zero_not_equiv_L₄_and_L₅`, `LpK_one_not_equiv_L₄_and_L₅`; `Lnilp`,
    `Lnilp.leibnizKernel_eq`, `Lnilp.not_nilpotent_two`, `Lnilp.not_equiv_L₆`; `L₆`,
    `L₆.not_equiv_iff`, `L₆_three_two_not_equiv_L₆_three_one`.
  - Paper branch for $|K| = p$, $K \ne p L$: `primeCube_case_K_order_p_not_pa`.
  - Complete classification on $\mathbb{Z}/p^2\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$:
    `primeCube_classification`.

---

### 5. Section 5 — Parameter Range, Right Center, and Leibniz Kernel of $L_7$ (`LRings.tex:638, 676`)

- **Source statement (`arXiv:2508.17319v1`, lines 638 and 676)**:
  On $L_7 = \langle a_1 \rangle \oplus \langle a_2 \rangle \cong \mathbb{Z} \oplus \mathbb{Z}$ with
  $[a_1, a_1] = [a_1, a_2] = 0$, $[a_2, a_1] = \alpha a_1$, $[a_2, a_2] = \beta a_1$:
  - Line 638 requires $\alpha, \beta$ to be positive integers.
  - Line 676 states $\zeta^{\mathrm{right}}(L_7) = \zeta(L_7) = \langle 0 \rangle$ and
    $\mathrm{Leib}(L_7) = \langle \beta a_1 \rangle$.
- **Discussion**:
  1. **$\alpha = 0$ branch**: For $\alpha = 0$ and $\beta > 0$, $L_7(0, \beta)$ is a symmetric
     non-Lie left Leibniz ring on $\mathbb{Z} \oplus \mathbb{Z}$ with
     $\zeta(L_7(0, \beta)) = \langle a_1 \rangle \ne \langle 0 \rangle$, so it cannot be isomorphic
     to $L_7(\alpha', \beta')$ for any $\alpha' \ne 0$ (where $\zeta = \langle 0 \rangle$ and the
     ring is non-symmetric). Allowing $0 \le \alpha$ and $0 < \beta$ makes the normalized
     classification exhaustive.
  2. **Right center**: For $y = \lambda a_1 + \mu a_2$, $[a_2, y] = (\lambda \alpha + \mu \beta) a_1$.
     Whenever $(\alpha, \beta) \ne (0, 0)$, the nonzero element $\beta a_1 - \alpha a_2$ lies in
     $\zeta^{\mathrm{right}}(L_7)$, so $\zeta^{\mathrm{right}}(L_7)$ is infinite cyclic rather than
     $\langle 0 \rangle$ (while $\zeta(L_7) = \langle 0 \rangle$ holds whenever $\alpha \ne 0$).
  3. **Leibniz kernel**: Since $[a_1 + a_2, a_1 + a_2] - [a_2, a_2] = (\alpha + \beta) a_1 - \beta a_1 = \alpha a_1$,
     both $\alpha a_1$ and $\beta a_1$ lie in $\mathrm{Leib}(L_7)$, giving
     $\mathrm{Leib}(L_7) = \langle \alpha a_1 \rangle + \langle \beta a_1 \rangle = \langle \gcd(\alpha, \beta) a_1 \rangle = [L_7, L_7]$
     (for example, at $\alpha = 1, \beta = 2$, $a_1 \in \mathrm{Leib}(L_7) \setminus \langle 2 a_1 \rangle$).
- **Lean formalization (`TwoInfiniteCyclic.lean`)**:
  `L₇.isSymmetricLeibniz_iff`, `L₇.zero_alpha_not_equiv_of_ne_zero`, `L₇.center_zero_alpha_eq`,
  `L₇.mem_rightCenter_iff`, `L₇.beta_neg_alpha_mem_rightCenter`, `L₇.rightCenter_ne_bot`,
  `L₇.center_eq`, `L₇.leibnizKernel_eq`, `L₇.leibnizKernel_eq_zmultiples_gcd`,
  `L₇.erratum_leib_ne`, and `two_infCyclic_classification`.

---

### 6. Section 6 — Centers of $L_8$ and $L_9$ (`LRings.tex:703, 789, 797, 799, 815`)

- **Source statement (`arXiv:2508.17319v1`, lines 703 and 789–816)**:
  - Line 703 prints $\langle a_1 \rangle = \zeta(L_8) = \langle a_1 \rangle \oplus \langle (k/\beta) a_2 \rangle$.
  - Lines 789, 797, 799, and 815–816 state
    $$\zeta(L_9) = \zeta^{\mathrm{left}}(L_9) = \zeta^{\mathrm{right}}(L_9) = [L_9, L_9]
      = \langle \sigma a_1 \rangle + \langle \alpha_1 a_1 \rangle + \langle \alpha_2 a_1 \rangle + \langle \beta a_1 \rangle.$$
- **Discussion**:
  1. In line 703, the leading $\langle a_1 \rangle =$ is a typographical slip; as computed on line
     692, the center is $\langle a_1 \rangle \oplus \langle (k/\beta) a_2 \rangle$, which strictly
     contains $\langle a_1 \rangle$ since $a_2$ has infinite additive order.
  2. In $L_9$ on $\langle a_1 \rangle \oplus \langle a_2 \rangle \cong C_k \oplus \mathbb{Z}$, an
     element $x = \lambda a_1 + \mu a_2$ lies in $\zeta^{\mathrm{left}}(L_9)$ iff
     $\lambda \sigma + \mu \alpha_1 \equiv 0 \pmod k$ and $\lambda \alpha_2 + \mu \beta \equiv 0 \pmod k$,
     and in $\zeta^{\mathrm{right}}(L_9)$ iff $\lambda \sigma + \mu \alpha_2 \equiv 0 \pmod k$ and
     $\lambda \alpha_1 + \mu \beta \equiv 0 \pmod k$. In particular, $k a_2$ (and every multiple
     $m k a_2$) always belongs to $\zeta(L_9)$, so $\zeta(L_9)$, $\zeta^{\mathrm{left}}(L_9)$, and
     $\zeta^{\mathrm{right}}(L_9)$ are infinite, whereas $[L_9, L_9] \le \langle a_1 \rangle$ is
     finite of order dividing $k$. Moreover, $\zeta^{\mathrm{left}}(L_9)$ and
     $\zeta^{\mathrm{right}}(L_9)$ need not coincide: at $(k, \sigma, \alpha_1, \alpha_2, \beta) = (4, 0, 2, 0, 2)$,
     all six congruences modulo $4$ hold, $\langle a_1 \rangle \not\le \zeta(L_9)$, and
     $a_1 \in \zeta^{\mathrm{left}}(L_9) \setminus \zeta^{\mathrm{right}}(L_9)$. The formulas for
     $[L_9, L_9]$ and $\mathrm{Leib}(L_9)$ on lines 816–817 hold as stated.
- **Lean formalization (`FiniteInfiniteCyclic.lean`)**:
  `L₈.center_eq`, `L₈.erratum_center_ne_zmultiples_fst`; `L₉.derivedIdeal_eq`,
  `L₉.leibnizKernel_eq`, `L₉.mem_leftCenter_iff`, `L₉.mem_rightCenter_iff`, `L₉.k_snd_mem_center`,
  `L₉.erratum_hcond_40202`, `L₉.erratum_40202_in_domain`, `L₉.erratum_leftCenter_ne_rightCenter`,
  `L₉.erratum_infinite_center`, and `L₉.erratum_center_ne_derivedIdeal`.

## Source & Attribution

- **Title**: *Leibniz rings: some basic and structural results*
- **Author(s)**: L. A. Kurdachenko, O. O. Pypka, M. M. Semko
- **Copyright**: Copyright © 2025 L. A. Kurdachenko, O. O. Pypka, M. M. Semko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17319 (`arXiv:2508.17319v1`, submitted 2025-08-24); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all numbered propositions and corollaries in Section 1 (Propositions
  1–7, Corollaries 8–12, Propositions 13–14, Corollary 15, Propositions 16–17), the transfinite
  lower central series and lower hypocenter stabilization, and all structural classification
  sections (Sections 2–6) covering cyclic groups, elementary abelian groups of order $p^2$,
  $C_{p^2} \oplus C_p$, $\mathbb{Z} \oplus \mathbb{Z}$, and $C_k \oplus \mathbb{Z}$.
- **Statement discrepancies**: Where compiled statements or case analyses in `LRings.tex` omit
  hypotheses, branches, or center generators (such as $2$-torsion in Corollary 15, missing branches
  on $C_{p^2} \oplus C_p$, and center/kernel formulas for $L_3, L_4, L_5, L_7, L_8, L_9$), the
  formalization proves both the amended theorems and concrete counterexamples in Lean; see
  `## Formalization Notes`.

## Shared Mathematical Carriers

All declarations reside in `namespace Papers.arxiv_2508_17319` and are stated on shared upstream
`Mathlib` and `PaperLib` types:

- `LeftLeibnizRing`, `LeftLeibnizAlgebra`, `LeibnizHom`, `LeibnizEquiv`,
  `LeftLeibnizAlgebra.leibnizKernel`, `LeftLeibnizAlgebra.Liezation`
  (`PaperLib.Algebra.NonAssociative.Leibniz.Basic`)
- `RightLeibnizRing` (`PaperLib.Algebra.NonAssociative.Leibniz.Right`)
- `AddCommGroup.primaryDirectSumEquivTorsion`
  (`PaperLib.GroupTheory.Torsion.PrimaryDecomposition`)
- `IsPiGroup` (`PaperLib.GroupTheory.Finite.Hall.PiGroup`)
- `LieRing`, `AddSubgroup`, `QuotientAddGroup`, `AddSubgroup.torsionBy`, `AddCommGroup.torsion`,
  `AddCommGroup.primaryComponent`, `IsAddPGroup`, `IsAddCyclic`, `ZMod`, `Ordinal` (`Mathlib`)

## Module Organization & Source Correspondence

| Module | Source Section (`LRings.tex`) | Main Formalized Results |
|:--- |:--- |:--- |
| `Basic.lean` | Intro & Section 1 (`L50–170`, `P1`–`P3`) | `IsSymmetricLeibniz`, `OppositeBracket`, `prop1_isSymmetricLeibniz_iff`, `prop2_bracket_bracket_swap`, `prop3_lieRing_iff`, `subgroupBracket`, `IsLeibnizSubring`, `IsLeftIdeal`, `IsRightIdeal`, `IsIdeal`, `LeibnizIdeal`, quotient `LeftLeibnizRing`, `leibnizKernel`, `derivedIdeal`, `lowerCentralSeries`, `lowerCentralSeriesOrd`, `anticenter`, `leftCenter`, `rightCenter`, `center`, `IsAddPiGroup`, `piSubgroup` |
| `IdealsAndSeries.lean` | Section 1 (`L160–302`, `L354–430`, `P4`–`P6`, `P14`, `C15`, `P16`–`P17`) | `prop4_i`–`prop4_viii`, `subLowerCentralSeries_eq_map_lowerCentralSeries`, `exists_lowerCentralSeriesOrd_stabilizes`, `prop5_isIdeal_leibnizKernel`, `prop5_quotient_lieRing`, `prop5_liezation_equiv`, `prop5_leibnizKernel_le_of_quotient_lie`, `prop6_bracket_leibnizKernel_top`, `prop6_isAbelianLeibniz_leibnizKernel`, `prop14_isIdeal_anticenter`, `cor15_derivedIdeal_le_anticenter`, `cor15_lie_of_derivedIdeal_eq_top_of_two_torsionFree`, `CounterexampleC15`, `prop16_*`, `prop17_*` |
| `TorsionIdeals.lean` | Section 1 (`L304–352`, `P7`, `C8`–`C12`, `P13`) | `prop7_isIdeal_torsionBy`, `omegaSubgroup`, `cor8_isIdeal_omegaSubgroup`, `cor9_isIdeal_primaryComponent`, `cor10_isIdeal_piSubgroup`, `cor11_isIdeal_torsion`, `cor12_primary_internal_directSum`, `cor12_primary_bracket_eq_bot`, `cor12_torsion_primary_ideals`, `nsmulSubgroup`, `prop13_isIdeal_nsmulSubgroup` |
| `CyclicAndPrimeSq.lean` | Intro (`L64–67`), Section 1 (`L131–146`), Sections 2–3 (`L434–516`) | `lieRing_isAbelianLeibniz_of_isAddCyclic`, `isAbelianLeibniz_of_isAddCyclic_of_infinite`, `L₁`, `cyclic_pGroup_classification`, `cyclic_finite_primary_decomposition`, `L₂`, `L₃` (with `L₃.rightCenter_eq`), `L₂_not_equiv_L₃`, `elemAbelian_pSq_classification` |
| `PrimeCubeModels.lean` | Section 4 (`L517–621`) | Concrete families `L₄`, `L₅`, `LpK`, `Lnilp`, `L₆` on `ZMod (p ^ 2) × ZMod p`, exact kernels and centers, and pairwise non-isomorphism theorems (`L₆.not_equiv_iff`, `L₆_three_two_not_equiv_L₆_three_one`) |
| `PrimeCube.lean` | Section 4 (`L517–621`) | `primeCube_leibnizKernel_not_cyclic_pSq`, `primeCube_case_K_order_p_not_pa`, and the five-branch classification `primeCube_classification` |
| `TwoInfiniteCyclic.lean` | Section 5 (`L623–678`) | `L₇`, exact center and kernel formulas (`L₇.rightCenter_ne_bot`, `L₇.leibnizKernel_eq_zmultiples_gcd`), `two_infCyclic_torsion_over_kernel_eq_leftCenter`, and `two_infCyclic_classification` |
| `FiniteInfiniteCyclic.lean` | Section 6 (`L679–818`) | `L₈`, `L₉Cond`, `L₉`, congruence necessity `l₉Cond_of_basis_brackets`, center characterizations and counterexample at `(4, 0, 2, 0, 2)`, and `fin_infCyclic_classification` |
