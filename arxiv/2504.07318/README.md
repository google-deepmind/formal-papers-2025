# Formalization of `arXiv:2504.07318`: Suzuki Function Field MST3 Cryptosystem

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gennady Khalimov and Yevgen Kotukh, *Cryptographic Strengthening of MST3
cryptosystem via Automorphism Group of Suzuki Function Fields* (`arXiv:2504.07318`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This formalization verifies the algebraic foundations of the Suzuki function field $S = K(x, y)$
over $K = \mathbb{F}_q$ ($q = 2^{2s+1} = 2 q_0^2$, $q_0 = 2^s$, $s \ge 1$), the decomposition
group $A(P_\infty)$ of order $q^2(q - 1)$ (with unit first coordinate $a \in \mathbb{F}_q^*$ as
stated at `paper.md:41, 115, 123, 145`), its Sylow $2$-subgroup $U(q)$ of order $q^2$, the
faithful embedding $A(P_\infty) \hookrightarrow \mathrm{Aut}_K(S)$, the Bruhat order
$|\langle A(P_\infty), \psi \rangle| = (q^2 + 1) q^2 (q - 1)$ inside $\mathrm{Aut}_K(S)$ (using
the repaired involution $\psi(x) = y/h, \psi(y) = x/h$), Definition 1 (mixed-radix bijection
$\tau$ and logarithmic signatures), the generic MST3 cryptosystem (with the clarified kernel
condition $Z(G) \le \ker f$), and the search-space cardinalities of Attacks 1–4.

At the same time, formal analysis reveals that several central claims of the proposed
$A(P_\infty)$-based encryption scheme cannot hold as stated: the center $Z(A(P_\infty))$ is
trivial rather than $\{S(1, 0, c) \mid c \in K\}$, every group homomorphism
$A(P_\infty) \to U(q)$ is identically trivial (so neither $f_1$ nor $f_2$ is a homomorphism on
$A(P_\infty)$), and literal decryption in Steps 14 and 17 fails on valid keys over every Suzuki
base field $\mathbb{F}_q$ ($s \ge 1$). Each of these statements is formally refuted under
standard Lean axioms below (together with unconditional non-vacuity witnesses and a verified
termwise-product variant).

## Source & Attribution

- **Title**: *Cryptographic Strengthening of MST3 cryptosystem via Automorphism Group of Suzuki Function Fields*
- **Author(s)**: Gennady Khalimov, Yevgen Kotukh
- **Copyright**: Copyright © 2025 Gennady Khalimov, Yevgen Kotukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.07318 (`arXiv:2504.07318v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Formally Refuted Source Claims

Each refuted compiled claim below is disproved unconditionally under standard Lean axioms while retaining all standing and local hypotheses of `arXiv:2504.07318`:

- **Center of $A(P_\infty)$ (`paper.md:119`, `arXiv:2504.07318`)** — disproved by `Papers.arxiv_2504_07318.center_suzukiDecomp_eq_bot` and `Papers.arxiv_2504_07318.refute_center_suzukiDecomp_eq_thirdCoord` (non-vacuity witness: `Papers.arxiv_2504_07318.galoisField_two_three_witness`). The paper states $Z(A(P_\infty)) = \{S(1, 0, c) \mid c \in \mathbb{F}_q\}$ with $|Z(A(P_\infty))| = q$, whereas for every $s \ge 1$ and $K = \mathbb{F}_q$, $Z(A(P_\infty)) = \{1\}$ has order $1$ (and $\{S(1, 0, c) \mid c \in K\}$ is $Z(U(q))$). Downstream results not formalized (depend on refuted Center of $A(P_\infty)$): the dependent $A(P_\infty)$ decryption claims below.
- **Steps 6 and 8 Homomorphisms $f_1, f_2$ (`paper.md:135, 138`, `arXiv:2504.07318`)** — disproved by `Papers.arxiv_2504_07318.commutator_suzukiDecomp_eq_suzukiTwoSubgroup`, `Papers.arxiv_2504_07318.monoidHom_suzukiDecomp_range_le_suzukiTwo_eq_one`, `Papers.arxiv_2504_07318.refute_paperF1_hom`, and `Papers.arxiv_2504_07318.refute_paperF2_hom` (non-vacuity witness: `Papers.arxiv_2504_07318.galoisField_two_three_witness`). Neither $f_1(S(a_1, a_2, a_3)) = S(1, a_1, a_2)$ nor the coordinate extension $f_2(S(a_1, a_2, a_3)) = S(1, 0, a_2)$ is a group homomorphism on $A(P_\infty)$, and since $[A(P_\infty), A(P_\infty)] = U(q)$, every group homomorphism $A(P_\infty) \to U(q)$ is identically trivial. Downstream results not formalized (depend on refuted Steps 6 and 8): homomorphic evaluation identities in Step 13 (`paper.md:165`) and literal decryption correctness in Steps 14–18 (`paper.md:173-181`).
- **Steps 14 and 17 Literal Decryption (`paper.md:173, 179`, `arXiv:2504.07318`)** — disproved by `Papers.arxiv_2504_07318.refute_suzukiMST3_step14_and_step17` and `Papers.arxiv_2504_07318.suzukiMST3_refutation_witness_F8` (non-vacuity witness: `Papers.arxiv_2504_07318.suzukiMST3_refutation_witness_F8`). With $y_3 = f_1(\alpha_1'(R_1))$ and $y_4 = f_2(\alpha_2'(R_2))$ as specified in Step 13, valid keys satisfying Steps 1–9 fail both Step 14 and Step 17 for all $(R_1, R_2, m)$ over every Suzuki base field $\mathbb{F}_q$ ($s \ge 1$). Downstream results not formalized (depend on refuted Steps 14 and 17): unconditional decryption correctness for the literal encryption map `SuzukiMST3Key.encrypt` (`paper.md:173-181`).
- **Remark 1 Isomorphism $U(q) \cong \mathrm{PGL}(3, \mathbb{F}_q)$ (`paper.md:59`, `arXiv:2504.07318`)** — disproved by `Papers.arxiv_2504_07318.refute_suzukiTwoSubgroup_iso_pgl3` (non-vacuity witness: `Papers.arxiv_2504_07318.galoisField_two_three_witness`). The order-$q^2$ Suzuki $2$-group $U(q)$ is not isomorphic to $\mathrm{PGL}(3, \mathbb{F}_q)$ because $|\mathrm{PGL}(3, \mathbb{F}_q)| \ge q^3 > q^2 = |U(q)|$. Downstream results not formalized (depend on refuted Remark 1 isomorphism): none (the order inequality $|U(q)| < |A(P_\infty)|$ holds and is proved in `Papers.arxiv_2504_07318.card_suzukiTwoSubgroup_lt_suzukiDecomp`).
- **Conclusion Subgroup Claim (`paper.md:205`, `arXiv:2504.07318`)** — disproved by `Papers.arxiv_2504_07318.refute_secondCoord_isSubgroup` (non-vacuity witness: `Papers.arxiv_2504_07318.galoisField_two_three_witness`). The set $\{S(1, b, 0) \mid b \in K\}$ used for $\beta_{(1)}$ blocks is not closed under multiplication in $U(q)$. Downstream results not formalized (depend on refuted Conclusion subgroup claim): none.

### Additional Formalization Notes

All items below concern compiled statements in `paper.md`
(`arXiv:2504.07318`) and are accompanied by compiling Lean 4 theorems under standard Lean axioms:

1. **Involution $\psi$ formula (`paper.md:45-46`)**:
   The source writes both $\psi(x) = y / h$ and $\psi(y) = y / h$. Because $x \ne y$ in the
   Suzuki function field $S = K(x, y)$, no $K$-algebra automorphism can send both generators to
   $y / h$ (`Papers.arxiv_2504_07318.refute_paper_psi_aut`). Replacing the second equation by
   the standard Suzuki involution formula $\psi(y) = x / h$ yields a genuine $K$-algebra
   involution (`Papers.arxiv_2504_07318.suzukiInvolution`,
   `Papers.arxiv_2504_07318.suzukiInvolution_mul_self`) generating with $A(P_\infty)$ a
   subgroup of $\mathrm{Aut}_K(S)$ of exact order $(q^2 + 1) q^2 (q - 1)$
   (`Papers.arxiv_2504_07318.natCard_suzukiAutSubgroup`).
2. **Clarified kernel hypothesis $Z(G) \le \ker f$ in generic MST3 (`paper.md:84, 96-103`)**:
   Step 4 states only that $f : G \to Z(G)$ is a homomorphism, while Step 10 uses
   $f(\alpha'(R)) = f(y_1) = f(\alpha'(R) \cdot x)$. Exact algebra gives
   $y_2 t_s^{-1} f(y_1)^{-1} t_0 = \beta'(R) f(x)^{-1}$
   (`Papers.arxiv_2504_07318.MST3System.step9_encrypt_eq`), which fails whenever $f(x) \ne 1$
   (witnessed on the nonabelian group $S_3 \times C_2$ by
   `Papers.arxiv_2504_07318.refute_mst3_step9_without_ker_cond`). Adding the standard MST3
   condition $f(x) = 1$ (e.g., $Z(G) \le \ker f$ and $x \in Z(G)$) yields exact decryption
   (`Papers.arxiv_2504_07318.MST3System.decrypt_encrypt`), inhabited unconditionally on $D_4$
   (`Papers.arxiv_2504_07318.mst3_dihedral4_witness`) and on the Suzuki $2$-group $U(q)$
   (`Papers.arxiv_2504_07318.exists_mst3_on_suzukiTwoSubgroup`).
3. **Step 7 product exponent (`paper.md:136`)**:
   Step 7 writes the third coordinate of $f_1(a) \cdot b$ as $a_2 + a_1 b^{q_0}$, whereas the
   group law of $A(P_\infty)$ gives $a_2 + a_1 b^{2 q_0}$
   (`Papers.arxiv_2504_07318.paperF1_mul_secondCoord_c`). For every $s \in \mathbb{N}$ (in
   particular every $s \ge 1$) and every $b \in \mathbb{F}_q \setminus \{0, 1\}$, these two
   expressions differ (`Papers.arxiv_2504_07318.refute_step7_product_formula`).
4. **Center of $A(P_\infty)$, homomorphism impossibility, and literal Steps 14 & 17
   (`paper.md:119, 135, 138, 173-181`)**:
   As detailed under `### Formally Refuted Source Claims` above, $Z(A(P_\infty)) = \{1\}$ (the
   claimed subgroup $\{S(1, 0, c)\}$ is $Z(U(q))$), every homomorphism $A(P_\infty) \to U(q)$ is
   trivial, and literal Steps 14 and 17 fail on valid keys over every $\mathbb{F}_q$ ($s \ge 1$).
   For completeness, we also formalize two positive structural companions:
   - `Papers.arxiv_2504_07318.SuzukiMST3Key.step17D2Star_eq_of_alpha2_in_suzukiTwoSubgroup`:
     Step 17 succeeds if every entry of $\alpha_{(2)}$ lies in $U(q)$.
   - `Papers.arxiv_2504_07318.SuzukiMST3Key.decrypt_encryptTermwise`: if $y_3$ and $y_4$ are
     computed as termwise block products $\prod_i f_1(a_{i, j_i})$ and
     $\prod_i f_2(a_{i, k_i})$ instead of $f_1(\alpha_1'(R_1))$ and $f_2(\alpha_2'(R_2))$, then
     Steps 14–18 recover $(R_1, R_2, m)$ identically.

## Modules & Main Results

- `Papers/arxiv-2504.07318/SuzukiGroup.lean`: `SuzukiDecomp`, `card_suzukiDecomp`,
  `suzukiTwoSubgroup`, `natCard_suzukiTwoSubgroup`, `card_suzukiTwoSubgroup_lt_suzukiDecomp`,
  `suzukiCenterSubgroup`, `mem_center_suzukiTwoSubgroup_iff`, `suzukiTwoProj`,
  `center_suzukiDecomp_eq_bot`, `refute_center_suzukiDecomp_eq_thirdCoord`,
  `commutator_suzukiDecomp_eq_suzukiTwoSubgroup`,
  `monoidHom_suzukiDecomp_range_le_suzukiTwo_eq_one`, `refute_paperF1_hom`,
  `refute_paperF2_hom`, `refute_step7_product_formula`, `refute_secondCoord_isSubgroup`,
  `refute_suzukiTwoSubgroup_iso_pgl3`, `galoisField_two_three_witness`.
- `Papers/arxiv-2504.07318/SuzukiFunctionField.lean`: `suzukiPoly`, `SuzukiFunctionField`,
  `suzuki_curve_eq`, `irreducible_suzukiPoly`, `finrank_suzukiFunctionField`,
  `isGalois_suzukiFunctionField`, `decompAut`, `decompAutHom`, `decompAutHom_injective`.
- `Papers/arxiv-2504.07318/SuzukiInvolution.lean`: `suzukiH`, `suzukiX_ne_suzukiY`,
  `suzukiH_ne_zero`, `refute_paper_psi_aut`, `suzukiInvolution`,
  `suzukiInvolution_mul_self`, `suzukiInvolution_not_mem_range_decompAut`.
- `Papers/arxiv-2504.07318/SuzukiBruhat.lean`: `suzukiAutSubgroup`, `natCard_suzukiAutSubgroup`.
- `Papers/arxiv-2504.07318/LogarithmicSignature.lean`: `mixedRadixPlace`, `mixedRadixEquiv`,
  `mixedRadixEquiv_val`, `BlockArray`, `BlockArray.eval`, `BlockArray.IsCoverOf`,
  `BlockArray.IsLogSignatureOn`, `MST3System`, `MST3System.eval_gamma_eq`,
  `MST3System.step9_encrypt_eq`, `MST3System.decrypt_encrypt`,
  `refute_mst3_step9_without_ker_cond`, `mst3_dihedral4_witness`.
- `Papers/arxiv-2504.07318/SuzukiMST3.lean`: `SuzukiMST3Key`, `SuzukiMST3Ciphertext`,
  `SuzukiMST3Key.encrypt`, `SuzukiMST3Key.step11_y1_coords`, `SuzukiMST3Key.step14D1_coords`,
  `SuzukiMST3Key.step14DStar_b`, `SuzukiMST3Key.step14DStar_b_eq_iff`,
  `SuzukiMST3Key.step16Y2Prime_eq`, `SuzukiMST3Key.step17D2_eq`,
  `SuzukiMST3Key.step17D2Star_eq`,
  `SuzukiMST3Key.step17D2Star_eq_of_alpha2_in_suzukiTwoSubgroup`,
  `SuzukiMST3Key.decrypt_encryptTermwise`, `refute_suzukiMST3_step14_and_step17`,
  `suzukiMST3_refutation_witness_F8`, `exists_mst3_on_suzukiTwoSubgroup`,
  `attack1_attack2_search_space`, `attack3_search_space`, `attack4_single_element_space`.
- `Papers/arxiv-2504.07318.lean`: public re-export umbrella.
