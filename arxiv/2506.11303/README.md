# Formalization of `arXiv:2506.11303v6`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yoav Segev, *Two axes in non-associative algebras with a Frobenius form* (`arXiv:2506.11303v6`).

## Formalization Notes

The notes below record statement discrepancies and implicit domain conventions found while formalizing Sections 1–8 of Yoav Segev, *Two axes in non-associative algebras with a Frobenius form* (`arXiv:2506.11303v6`, `Yoav261final.tex`, dated 2026-01-28, compiled scope up to `\end{document}` at line 8793; commented-out blocks and post-`\end{document}` draft text are excluded).

Eight discrepancies below are minor omissions of a $0$-eigenspace projection $(\cdot)_0$, a placeholder letter `m`, or a characteristic hypothesis $\mathrm{char}\, K \ne 3$, and one (Lemma 2.3(1)–(2)) makes explicit the standard axial-algebra convention that idempotents are nonzero ($c \ne 0$). None affects the main conclusions of the paper, and in every testable case the formalization proves the proof-aligned statement together with a compiling Lean 4 counterexample to the literal unprojected, characteristic-unrestricted, or zero-idempotent wording in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean).

### 1. Omitted $0$-Eigenspace Projections $(\cdot)_0$

Because the product of two elements of $A_{1/2}(a)$ lies in $K a \oplus A_0(a)$, omitting the outer projection $(\cdot)_0$ retains an extra multiple of the axis $a$ whenever the Frobenius pairing of the two $A_{1/2}(a)$ factors is nonzero.

1. **Proposition 7.4(1) (line 5529)**
   - **Printed statement**:
     $$\tfrac{1}{2}(1 - (a, b))\Big[\big(b_{1/2}(x_{1/2} y_0)\big)_0 + \big((b_{1/2} y_0) x_{1/2}\big)_0 - (b_{1/2} x_{1/2}) y_0\Big] = b_{1/2}(x_{1/2}(y_0 b_0)) + \big((b_{1/2}(y_0 b_0)) x_{1/2}\big)_0 - (b_{1/2} x_{1/2})(y_0 b_0).$$
   - **Proof-aligned statement (`prop120a_part1` in [`IdentityHalfZero.lean`](Papers/arxiv_2506_11303/IdentityHalfZero.lean))**: The first term on the right-hand side is $\big(b_{1/2}(x_{1/2}(y_0 b_0))\big)_0$, matching line 5551 of the proof and Proposition 7.4(2).
   - **Counterexample (`counterexample_prop120a_part1` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: In `SymMatrix3 ℚ` with $a = E_{11}$, $b = \mathrm{rankOneSym}(3/5, 4/5, 0)$, $x_{1/2} = E_{12}$, $y_0 = E_{22}$, the literal right-hand side has nonzero $(1, 1)$-entry while the left-hand side lies in $A_0(a)$.

2. **Lemma 7.5(3) (line 5577)**
   - **Printed statement** (second equality, for $(a, b) \notin \{1/4, 1\}$):
     $$\big(b_{1/2}(x_{1/2}(y_0 b_0))\big)_0 = b_{1/2}((x_{1/2} b_0) y_0) + \tfrac{1}{4}(b, x_{1/2} y_0) b_0.$$
   - **Proof-aligned statement (`important_part3b` in [`IdentityHalfZero.lean`](Papers/arxiv_2506_11303/IdentityHalfZero.lean))**: The right-hand side is $\big(b_{1/2}((x_{1/2} b_0) y_0)\big)_0 + \tfrac{1}{4}(b, x_{1/2} y_0) b_0$, as obtained on line 5656 by combining the first equality of Lemma 7.5(3) with Lemma 7.5(1).
   - **Counterexample (`counterexample_important_part3` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: Witnessed on the same `SymMatrix3 ℚ` configuration ($a = E_{11}$, $b = \mathrm{rankOneSym}(3/5, 4/5, 0)$, $x_{1/2} = E_{12}$, $y_0 = E_{22}$), where $(a, b) = 9/25 \notin \{1/4, 1\}$ and the literal right-hand side has nonzero $(1, 1)$-entry.

3. **Corollary 7.6(1) (line 5696)**
   - **Printed statement**:
     $$(2(a, b) - 1)\Big[\big(b_{1/2}(x_{1/2} y_0)\big)_0 - (b_{1/2} x_{1/2}) y_0 + \big((b_{1/2} y_0) x_{1/2}\big)_0\Big] - 4 b_{1/2}((x_{1/2} b_0) y_0) + 4\big(b_{1/2}(x_{1/2}(y_0 b_0))\big)_0 - (b, x_{1/2} y_0) b_0 = 0.$$
   - **Proof-aligned statement (`cor120_part1` in [`IdentityHalfZero.lean`](Papers/arxiv_2506_11303/IdentityHalfZero.lean))**: The term $-4 b_{1/2}((x_{1/2} b_0) y_0)$ is $-4\big(b_{1/2}((x_{1/2} b_0) y_0)\big)_0$, coming directly from Lemma 7.5(1) cited on line 5712 of the proof.
   - **Counterexample (`counterexample_cor120_part1` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: Witnessed on the same `SymMatrix3 ℚ` configuration.

4. **Proposition 7.8(1) (line 5771)**
   - **Printed statement**:
     $$(a, b)\Big[\big(b_{1/2}(x_{1/2} y_0)\big)_0 - (b_{1/2} x_{1/2}) y_0 + \big((b_{1/2} y_0) x_{1/2}\big)_0\Big] + 2((x_{1/2} b_0)(b_{1/2} y_0) - 2((b_{1/2} y_0) x_{1/2}) b_0 + \tfrac{1}{2}(b, y_0)\big(b_{1/2} x_{1/2}\big)_0 = 0.$$
   - **Proof-aligned statement (`prop120b_part1` in [`IdentityHalfZero.lean`](Papers/arxiv_2506_11303/IdentityHalfZero.lean))**: The second term is $2\big((x_{1/2} b_0)(b_{1/2} y_0)\big)_0$, matching line 5782 of the proof.
   - **Counterexample (`counterexample_prop120b_part1` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: Witnessed on the same `SymMatrix3 ℚ` configuration.

5. **Theorem 8.1(2)(ii) (lines 6084–6085)**
   - **Printed statement** (assuming $(a, b) = 1$ and $\mathrm{char}\, K \ne 3$):
     $$b_{1/2}(x_{1/2} y_0) + (b_{1/2} y_0) x_{1/2} - (b_{1/2} x_{1/2}) y_0 = 0.$$
   - **Proof-aligned statement (`thm_ab12_part2ii` in [`CasePairingOne.lean`](Papers/arxiv_2506_11303/CasePairingOne.lean))**:
     $$\big(b_{1/2}(x_{1/2} y_0)\big)_0 + \big((b_{1/2} y_0) x_{1/2}\big)_0 - (b_{1/2} x_{1/2}) y_0 = 0,$$
     matching both the introductory pairing-one theorem (line 430, which refers to Theorem 1.5(2) on line 414), the derivation criterion Theorem 3.7(ii)(b), and the proof on line 6568 (combining Lemma 8.3(7)(ii) and Lemma 8.5(5)(iii)).
   - **Counterexample (`counterexample_ab12_part2ii` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: In `SymMatrix3 (ZMod 5)` with $a = E_{11}$, $b = \mathrm{rankOneSym}(1, 1, 2)$ (where $(a, b) = 1$ and $\mathrm{char}\, \mathbb{F}_5 = 5 \ne 3$), $x_{1/2} = E_{12}$, and $y_0 = E_{22}$, the literal left-hand side has nonzero $(1, 1)$-entry $2 \in \mathbb{F}_5$.

6. **Lemma 8.5(4)(ii) (line 6468)**
   - **Printed statement** (assuming $(a, b) = 1$):
     $$2(b_{1/2} y_0)(x_{1/2} b_0) + 2 b_{1/2}((x_{1/2} b_0) y_0) - \tfrac{1}{2}(b, x_{1/2}) y_0 b_0 = 0.$$
   - **Proof-aligned statement (`fact7_part4ii` in [`CasePairingOne.lean`](Papers/arxiv_2506_11303/CasePairingOne.lean))**:
     $$2\big((b_{1/2} y_0)(x_{1/2} b_0)\big)_0 + 2\big(b_{1/2}((x_{1/2} b_0) y_0)\big)_0 - \tfrac{1}{2}(b, x_{1/2}) y_0 b_0 = 0,$$
     which is $2$ times Lemma 8.3(6) and matches the $A_0(a)$-component of $2 \times \text{(4)(i)} - \text{Lemma 8.4}$ (line 6525). (In `SymMatrix3 (ZMod 5)`, Lemma 8.4 itself holds literally without projection because the $a$-components of $(b_{1/2} y_0)(x_{1/2} b_0)$ and $b_{1/2}((x_{1/2} b_0) y_0)$ cancel in their difference, whereas they reinforce in their sum.)
   - **Counterexample (`counterexample_fact7_part4ii` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: Witnessed on the same `SymMatrix3 (ZMod 5)` configuration, where the literal left-hand side has nonzero $(1, 1)$-entry.

### 2. Undefined Placeholder Symbol

7. **Corollary 7.7 (line 5751)**
   - **Printed statement**:
     $$m = \tfrac{1}{2}(1 - (a, b))\big((b_{1/2} y_0)(x_{1/2} b_0)\big)_0 + \tfrac{1}{16}(b, x_{1/2})(b, y_0) b_0.$$
   - **Proof-aligned statement (`cor120a` in [`IdentityHalfZero.lean`](Papers/arxiv_2506_11303/IdentityHalfZero.lean))**: The proof (lines 5754–5759) sets $z := \big((b_{1/2} y_0)(x_{1/2} b_0)\big)_0$ and computes $z b_0$, showing that the placeholder symbol `m` stands for $\big((b_{1/2} y_0)(x_{1/2} b_0)\big)_0 b_0$.

### 3. Omitted Characteristic Hypothesis

8. **Lemma 8.5(3) (line 6458)**
   - **Printed statement** (in Section 8 under the standing assumption $(a, b) = 1$, without assuming $\mathrm{char}\, K \ne 3$):
     $$4\big((b_{1/2} x_0)(b_{1/2} y_0)\big)_0 = y_0 (x_0 b_0) + x_0 (y_0 b_0) - (x_0 y_0) b_0.$$
   - **Reason for the discrepancy**: The proof (line 6503) applies Theorem 5.1, whose hypothesis is $(a, b) \ne 4^{-1}$. Over a field of characteristic $3$, $4^{-1} = 1$, so $(a, b) = 1$ violates $(a, b) \ne 4^{-1}$.
   - **Proof-aligned statement (`fact7_part3` in [`CasePairingOne.lean`](Papers/arxiv_2506_11303/CasePairingOne.lean))**: Formalized with the hypothesis `hchar3 : ringChar K ≠ 3`. Note that Lemma 8.5(4)(i) (`fact7_part4i`) and the projected Lemma 8.5(4)(ii) (`fact7_part4ii`) still hold over every field of characteristic $\ne 2$ without assuming $\mathrm{char}\, K \ne 3$, via Lemma 8.3(6) and Lemma 8.4.
   - **Counterexample (`counterexample_fact7_part3_char3` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: In the $6$-dimensional commutative nonassociative algebra `CharThreeAlg` over $\mathbb{F}_3$ with Frobenius form $B(p, q) = p_a q_a$ and primitive axes $a = (1, 0, 0, 0, 0, 0)$ and $b = (1, 1, 0, 0, 1, 0)$ of Jordan type $1/2$, we have $B(a, b) = 1$, while for $x_0 = y_0 = (0, 0, 1, 0, 0, 0) \in A_0(a)$ the left-hand side has $u$-coordinate $2$ and the right-hand side has $u$-coordinate $0$. The companion theorem `sharpness_char3_pairing_one` shows on the same algebra that $\mathrm{char}\, K \ne 3$ cannot be dropped from Theorem 8.1(2)(ii) (nor $B(a, b) \ne 4^{-1}$ from Theorem 5.1).

### 4. Implicit Nonzero-Idempotent Convention

9. **Lemma 2.3(1)–(2) (lines 488–525)**
   - **Printed statement**: Begins *"Let $c \in A$ be an idempotent"*, without stating $c \ne 0$, and in the proof (lines 519 and 525) cancels $c$ from $P_c(c, c) = 3(1 - (c, c))c = 0$ and $Q_c(c) = \tfrac{1}{2}(1 - (c, c))c = 0$ to conclude $(c, c) = 1$.
   - **Proof-aligned statement (`frobenius_self_eq_one_of_polyP_self_eq_zero` and `forall_polyQ_eq_zero_iff` in [`Defs.lean`](Papers/arxiv_2506_11303/Defs.lean))**: Formalized with the explicit hypothesis `hc0 : c ≠ 0`, reflecting the standard axial-algebra convention that idempotents under consideration are nonzero.
   - **Counterexample (`counterexample_lemma2_3_zero` in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean))**: In `SymMatrix3 ℚ`, the zero element $c = 0$ is trivially an idempotent ($c^2 = c$) with $\mathrm{char}\,\mathbb{Q} \ne 3$, $P_0(0, 0) = 0$, and $Q_0(x) = 0$ for all $x$, whereas $(0, 0) = 0 \ne 1$.

### 5. Minor Typographical Notes (Statements Unaffected)

- **Lemma 6.2(3) (line 5279)**: A `+` sign before $\tfrac{1}{4}[(b, y_{1/2}) x_{1/2} b_0 + (b, x_{1/2}) y_{1/2} b_0]$ is omitted in the statement display and present in the proof (`lem121212_part3`).
- **Proposition 7.8(2) (line 5775)**: A closing parenthesis is omitted in $\tfrac{1}{2}(1 - (a, b) z$ (`prop120b_part2`).
- **Lemma 8.3(3) (line 6282)**: Outer parentheses are omitted in $(x_{1/2} b_0)(b_{1/2} y_0) b_0$; both parenthesizations evaluate to $\tfrac{1}{16}(b, x_{1/2})(b, y_0) b_0$ (the proof on line 6375 proves $((x_{1/2} b_0)(b_{1/2} y_0)) b_0$, formalized as `claim1_part3`).
- **Theorem 8.1(1) (line 6095)**: The proof cites Theorem 5.1 at $(a, b) = 1$ without assuming $\mathrm{char}\, K \ne 3$; however, when $(a, b) = 1$ and $b_0 = 0$, the identity $b_{1/2}(x_0 y_0) = (b_{1/2} x_0) y_0 + (b_{1/2} y_0) x_0$ follows directly from Equation (5.1) (`eq0012a`) in every characteristic $\ne 2$, including characteristic $3$. Accordingly, `thm_ab12_part1` proves the printed statement verbatim without any characteristic-$3$ restriction.

## Source & Attribution

- **Title**: *Two axes in non-associative algebras with a Frobenius form* (arXiv metadata title: *Two axes in non-commutative algebras with a Frobenius form*)
- **Author(s)**: Yoav Segev
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2506.11303v6 (`arXiv:2506.11303v6`, compiled source `Yoav261final.tex`, dated 2026-01-28); arXiv math.RA (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

Let $A$ be a commutative nonassociative algebra over a field $K$ of characteristic $\ne 2$ equipped with a symmetric associative (Frobenius) bilinear form $B : A \times A \to K$, and let $a, b \in A$ be primitive axes of Jordan type $1/2$ normalized by $B(a, a) = B(b, b) = 1$. Writing $b = B(a, b) a + b_0 + b_{1/2}$ in the Peirce decomposition $A = K a \oplus A_0(a) \oplus A_{1/2}(a)$, the paper establishes by elementary algebraic computations that the commutator of left-multiplication operators $[L_a, L_b]$ is a derivation of $A$ in the following regimes:

1. **Generic regime** ($B(a, b) \notin \{1, 4^{-1}\}$): $b_{1/2}$ satisfies all three Peirce derivation identities on $A_0(a) \times A_0(a)$, $A_{1/2}(a) \times A_{1/2}(a)$, and $A_{1/2}(a) \times A_0(a)$, so $[L_a, L_b] \in \mathrm{Der}_K(A)$ (`thm_0012`, `thm_121212`, `thm_120`, `thm_2thms_derivation`).
2. **Pairing-one regime** ($B(a, b) = 1$):
   - If $b_0 = 0$, then $[L_a, L_b] \in \mathrm{Der}_K(A)$ over every field of characteristic $\ne 2$ (`thm_ab12_part1`).
   - If $\mathrm{char}\, K \ne 3$, then all three Peirce derivation identities hold and $[L_a, L_b] \in \mathrm{Der}_K(A)$ (`thm_ab12_part2i`, `thm_ab12_part2ii`, `thm_ab12_part2_derivation`).

As stated in Section 1 of the paper, the remaining case $B(a, b) = 4^{-1}$ is left for future work.

All compiled definitions, lemmas, propositions, corollaries, and theorems in Sections 1–8 of `Yoav261final.tex` (up to `\end{document}` at line 8793; commented-out blocks and post-`\end{document}` draft text are excluded) are formalized with zero `sorry`s and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Eight minor compiled-source statement discrepancies and one implicit nonzero-idempotent convention are documented in `## Formalization Notes`, accompanied by compiling counterexamples in [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean).

## Mathematical Setup

All declarations reside inside `namespace Papers.arxiv_2506_11303` and are stated directly on canonical algebra, bilinear-form, axial-algebra, and derivation-Lie-algebra types:

- **Algebra**: `[Field K] [NeZero (2 : K)] [NonUnitalNonAssocCommRing A] [Module K A] [SMulCommClass K A A]` (together with `[IsScalarTower K A A]` when stating membership in the derivation Lie algebra).
- **Frobenius form**: `B : LinearMap.BilinForm K A` with `AxialAlgebra.IsFrobeniusForm B`.
- **Primitive axes of Jordan type $1/2$**: `IsJordanHalfAxis B a` (extending `AxialAlgebra.IsPrimitiveAxis K (1 : K) 0 2⁻¹ a` with $B(a, a) = 1$), Peirce eigenspaces `AxialAlgebra.eigenspace K a 0` and `AxialAlgebra.eigenspace K a 2⁻¹`, and Peirce projections `AxialAlgebra.jordanZeroPart ha.isPrimitiveAxis x` and `AxialAlgebra.jordanEtaPart ha.isPrimitiveAxis x`.
- **Derivations and left-multiplication commutator**: `TauCeti.derivationLieAlgebra K A` and `mulLeftCommutator K a b : Module.End K A`.

## Module Structure & Main Results

| Module | Paper Section(s) | Main Lean Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2506_11303/Defs.lean) | Sec. 1 (Defs. & Not. 1.1), Sec. 2 (Lemmas 2.1–2.4) | `IsJordanHalfAxis`, `polyQ`, `polyP`, `frobenius_eigenspace_eq_zero`, `axis_mul_assoc_of_mem_span_sup_zero`, `isJordanHalfAxis_iff_forall_polyP_eq_zero`, `jordanZeroPart_eq`, `jordanEtaPart_eq` |
| [`Derivations.lean`](Papers/arxiv_2506_11303/Derivations.lean) | Sec. 3 (Def. 3.1, Lemmas 3.2–3.6, Thm. 3.7 / Thm. 1.2) | `mulLeftCommutator`, `der1_part1`–`der5_part4`, `mulLeftCommutator_half_mem_derivation_iff`, `thm_der` |
| [`IdentitiesQAndP.lean`](Papers/arxiv_2506_11303/IdentitiesQAndP.lean) | Sec. 4 Part 1 (Lemmas 4.1, 4.2, 4.6, 4.8, Thm. 4.9 / Thm. 1.4) | `lemmaQ_part1`–`lemmaQ_part5b`, `lemmaP_part1`–`lemmaP_part10b`, `lemmaP1_part1`–`lemmaP1_part5`, `lemmaPa0_part1`–`lemmaPa0_part4`, `thmSI_part1`–`thmSI_part8`, `thmSI` |
| [`MixedIdentities.lean`](Papers/arxiv_2506_11303/MixedIdentities.lean) | Sec. 4 Part 2 (Lemmas 4.3, 4.4, 4.10–4.12) | `lemma120_part1`–`lemma120_part3`, `lemma012_part1`–`lemma012_part3`, `lemmaP00_part1`–`lemmaP00_part4`, `lemmaP120_part1`–`lemmaP120_part2`, `lemmaSSI_part1`–`lemmaSSI_part10` |
| [`HalfHalfIdentities.lean`](Papers/arxiv_2506_11303/HalfHalfIdentities.lean) | Sec. 4 Part 3 (Lemmas 4.5, 4.13) | `lemma1212_part1`–`lemma1212_part8`, `lemmaP1212_part1`–`lemmaP1212_part8` |
| [`IdentityZeroZero.lean`](Papers/arxiv_2506_11303/IdentityZeroZero.lean) | Sec. 5 (Eq. (5.1), Thm. 5.1 / Thm. 1.3) | `eq0012a`, `thm0012_scaled`, `thm_0012`, `thm_0012_symm` |
| [`IdentityHalfHalf.lean`](Papers/arxiv_2506_11303/IdentityHalfHalf.lean) | Sec. 6 (Lemma 6.2, Thm. 6.1 / Thm. 1.5(1)) | `lem121212_part1`–`lem121212_part3`, `thm_121212` |
| [`IdentityHalfZero.lean`](Papers/arxiv_2506_11303/IdentityHalfZero.lean) | Sec. 7 (Prop. 7.2–Prop. 7.8, Thm. 7.1 / Thm. 1.5(2)) | `importantprop1`, `eq2x120b_120c`, `prop120a_part1`–`prop120a_part2`, `important_part1`–`important_part3b`, `cor120_part1`–`cor120_part2`, `cor120a`, `prop120b_part1`–`prop120b_part2`, `thm_120`, `thm_2thms_derivation` |
| [`CasePairingOne.lean`](Papers/arxiv_2506_11303/CasePairingOne.lean) | Sec. 8 (Eq. (8.1), Lemmas 8.2–8.5, Thm. 8.1 / Thm. 1.6) | `eqSI_part1`–`eqSI_part8`, `lemab11_part1`–`lemab11_part6`, `claim1_part1`–`claim1_part7iii`, `lem_8_5`, `fact7_part1`–`fact7_part5iii`, `thm_ab12_part1`, `thm_ab12_part2i`, `thm_ab12_part2ii`, `thm_ab12_part2_derivation` |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean) | Non-vacuity witnesses & formalization notes counterexamples | `SymMatrix3`, `DualAxisAlg`, `CharThreeAlg`, `witness_generic_rat`, `witness_half_pairing_zmod7`, `witness_pairing_one_zmod5`, `witness_pairing_one_zeroPart_eq_zero`, `counterexample_*`, `sharpness_char3_pairing_one` |

## Intended-Domain Witnesses

[`ExamplesAndErrata.lean`](Papers/arxiv_2506_11303/ExamplesAndErrata.lean) constructs three concrete families of commutative nonassociative algebras with Frobenius bilinear forms and pairs of primitive axes of Jordan type $1/2$:

- `SymMatrix3 K` (the $6$-dimensional Jordan algebra of symmetric $3 \times 3$ matrices over any field $K$ with $\mathrm{char}\, K \ne 2$, equipped with the trace form $B(X, Y) = \mathrm{tr}(XY)$ and rank-one projection axes), instantiating the generic regime over $\mathbb{Q}$ (`witness_generic_rat`), the $(a, b) = 2^{-1}$ regime over $\mathbb{F}_7$ (`witness_half_pairing_zmod7`), and the $(a, b) = 1$, $b_0 \ne 0$, $\mathrm{char}\, K \ne 3$ regime over $\mathbb{F}_5$ (`witness_pairing_one_zmod5`).
- `DualAxisAlg K` (a $2$-dimensional commutative nonassociative algebra over any field $K$ with $\mathrm{char}\, K \ne 2$), instantiating the $(a, b) = 1$, $b_0 = 0$, $b \ne a$ regime (`witness_pairing_one_zeroPart_eq_zero`).
- `CharThreeAlg` (a $6$-dimensional commutative nonassociative algebra over $\mathbb{F}_3$ with $B(a, b) = 1 = 4^{-1}$), demonstrating the sharpness of the $\mathrm{char}\, K \ne 3$ hypothesis in Section 8 and the $B(a, b) \ne 4^{-1}$ hypothesis in Section 5 (`counterexample_fact7_part3_char3`, `sharpness_char3_pairing_one`).

See `## Formalization Notes` for the complete list of statement discrepancies verified against `Yoav261final.tex`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2506_11303.CasePairingOne Papers.arxiv_2506_11303.ExamplesAndErrata
lake exe axioms --module Papers.arxiv_2506_11303.CasePairingOne --module Papers.arxiv_2506_11303.ExamplesAndErrata
```
