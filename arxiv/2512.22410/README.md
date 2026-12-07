# Connectivity of $p$-Subgroup Posets with Irreducible Characters (`arXiv:2512.22410v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hangyang Meng and Yuting Yang,
*Connectivity of $p$-subgroup posets with irreducible characters* (`arXiv:2512.22410v1`).

## Scope

- **Completeness**: 100% of the compiled definitions, lemmas, corollaries, theorems
  (Theorems A, B, and C), and the proved direction of Question 2 in Section 5 are formalized
  and verified without `sorry`. Open Questions 1 and 2 in Section 5 are research questions
  and carry no theorem statement to prove.
- **Namespace**: All declarations live in `namespace Papers.arxiv_2512_22410` and are
  re-exported by `Papers/arxiv_2512_22410.lean`.
- **Formalization notes**: All theorem, lemma, and corollary statements hold verbatim. Three intermediate
  proof-step claims in the source preprint have genuine finite-group counterexamples (proved
  in `Papers/arxiv_2512_22410/Witnesses.lean`) and are replaced by repaired proofs; see
  `## Formalization Notes`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2512_22410/PosetDefs.lean` | Poset connected components $\pi_0(X)$, fiber decomposition (Lemma 5), Alexandroff lower-set topology, poset homotopy equivalence, $\mathcal{S}_{p,e}(G)$, conjugation action on $\pi_0 \mathcal{S}_{p,e}(G)$, and strongly $p^k$-embedded subgroups |
| `Papers/arxiv_2512_22410/Defs.lean` | Character-subgroup poset $\Gamma_{p,e}(G)$ and $\Gamma_p(G)$, character inner product and constituent existence, projection $\Gamma_{p,e}(G) \to \mathcal{S}_{p,e}(G)$, subgroup embedding, and isomorphism transport |
| `Papers/arxiv_2512_22410/BrownPoset.lean` | Orbit-stabilizer formula on $\pi_0 \mathcal{S}_{p,e}(G)$, Brown's five-way equivalence (Lemma 1), and disconnectedness of $\mathcal{S}_{p,e}(G)$ (Corollary 2) |
| `Papers/arxiv_2512_22410/CharacterTools.lean` | Irreducible character degrees and orthonormality, central constituents, abelian linear characters, right conjugation automorphisms of $\Gamma_{p,e}(G)$, direct-product characters, and semidirect-product inflation |
| `Papers/arxiv_2512_22410/TheoremAB.lean` | Direct-product connectivity (Lemma 3), subgroup reduction (Lemma 4), Theorem A, and Theorem B |
| `Papers/arxiv_2512_22410/PGroupLemmas.lean` | Section 4 $p$-group structure lemmas (Lemma 6), cyclic / $C_p \times C_p$ component count (Lemma 7), non-abelian order-$p^3$ characters (Lemma 8), Frattini-of-order-$p$ lemma (Lemma 9), and semidirect products of order-$p^2$ subgroups (Lemma 10) |
| `Papers/arxiv_2512_22410/TheoremC.lean` | Intersection $I$ of order-$p^2$ subgroups, Theorem C, Section 5 lower-bound remark for $e \ge 2$ (after Question 2), and concrete witnesses on $D_8$ and $C_2^3$ |
| `Papers/arxiv_2512_22410/Witnesses.lean` | Genuine-carrier counterexamples for `## Formalization Notes` ($D_8$, $C_2 \times D_8$, $(C_4 \times C_4) \rtimes C_2$) and non-vacuity witnesses for Theorems A and B ($C_2^3$, $S_3$) |
| `Papers/arxiv_2512_22410.lean` | Top-level umbrella re-exporting all modules |

## Main Results Correspondence

| Source Reference | Lean Declaration (`Papers.arxiv_2512_22410.*`) |
| --- | --- |
| Theorem A | `theoremA_card_eq_mul_and_le`, `theoremA_of_subgroup` |
| Theorem B | `theoremB_disconnected_iff`, `theoremB_card_of_unique_order_p`, `theoremB_of_not_unique_order_p` |
| Theorem C | `theoremC_card_piZero_eq_card_inf`, `theoremC_disconnected_iff` |
| Lemma 1 | `brown_coset_tfae`, `S_pe.stab_isStronglyPEmbedded_iff_disconnected` |
| Corollary 2 | `sPe_disconnected_iff_exists_stronglyPEmbedded` |
| Lemma 3 | `posetConnected_gamma_pe_of_direct_product` |
| Lemma 4 | `gamma_pe_piZero_eq_range_of_subgroup`, `card_piZero_gamma_pe_le_of_subgroup` |
| Lemma 5 | `piZeroSigmaFiberEquiv`, `piZero_card_eq_sum_fiber`, `piZero_card_le_of_surjective` |
| Lemma 6 | `pGroup_inf_center_ne_bot_of_normal`, `pGroup_center_ne_bot`, `pGroup_exists_normal_subgroup_card_eq_pow`, `pGroup_isCyclic_or_mulEquiv_prod_of_unique_card_prime_sq` |
| Lemma 7 | `card_piZero_gamma_p1_of_isCyclic_or_prod` |
| Lemma 8 | `exists_irredChar_ind_and_res_of_nonabelian_prime_cube` |
| Lemma 9 | `card_piZero_gamma_p1_of_card_frattini_eq_prime` |
| Lemma 10 | `posetConnected_gamma_p1_of_semidirect_prime_sq` |
| Section 5 remark (after Question 2) | `card_piZero_gamma_pe_ge_prime_of_inf_ne_bot`, `disconnected_gamma_pe_of_inf_ne_bot` |

## Formalization Notes

All theorem, lemma, and corollary statements in Hangyang Meng and Yuting Yang,
*Connectivity of $p$-subgroup posets with irreducible characters* (`arXiv:2512.22410v1`,
source file `p-subgroups_with_irreducible_characters.tex`), hold as stated and are proved
in full under standard Lean axioms. During formalization we identified three intermediate
proof-step claims in the compiled source that fail on genuine finite groups, together with
two minor typographical slips. Each proof-step discrepancy is accompanied below by a
compiling counterexample theorem under standard Lean axioms in
`Papers/arxiv_2512_22410/Witnesses.lean` and by the repaired proof used in the
formalization.

### 1. Restriction of Direct-Product Irreducible Characters

- **Location**: Section 2, `p-subgroups_with_irreducible_characters.tex:221` (used in the
  proof of Lemma 3, lines 234–237), `arXiv:2512.22410v1`.
- **Compiled claim**: For an internal direct product $G = A \times B$ and irreducible
  characters $\varphi \in \mathrm{Irr}(A)$ and $\psi \in \mathrm{Irr}(B)$, the paper states
  that the restriction $(\varphi \times \psi)_A$ is equal to $\varphi$, and accordingly
  places $(M_{i+1}, (\chi_i)_{M_{i+1}})$ in $\Gamma_{p,e}(G)$ in the proof of Lemma 3.
- **Counterexample**: When $\psi$ is non-linear, $(\varphi \times \psi)_A = \psi(1)\varphi \ne \varphi$
  (and is reducible). Formalized on $G = C_2 \times D_8$ with $\varphi = 1_{C_2}$ and the
  degree-$2$ irreducible character $\psi \in \mathrm{Irr}(D_8)$ in
  `Papers.arxiv_2512_22410.errata_direct_product_restriction_not_eq`.
- **Formalization**: Factor each character directly as $\chi_i = \mu \times \nu$ on
  $M_{i+1} \times T_{i+1}$ and replace $\nu$ by $1_{T_{i+1}}$ to obtain
  $\chi_{i+1} = \mu \times 1_{T_{i+1}}$. Then $\mu \in \mathrm{Irr}(M_{i+1})$ is an
  irreducible constituent of both $(\chi_i)_{M_{i+1}} = \nu(1)\mu$ and
  $(\chi_{i+1})_{M_{i+1}} = \mu$, giving the valid fence
  $(G, \chi_i) \ge (M_{i+1}, \mu) \le (G, \chi_{i+1})$ in
  `Papers.arxiv_2512_22410.posetConnected_gamma_pe_of_direct_product`.

### 2. Homotopy Equivalence in the Non-Abelian Case of the Frattini Lemma

- **Location**: Section 4, proof of Lemma 9,
  `p-subgroups_with_irreducible_characters.tex:451-459`, `arXiv:2512.22410v1`.
- **Compiled claim**: For a non-abelian group $G$ of order $p^3$ with $N = \Phi(G)$ of
  order $p$, the proof defines $g(N, \theta_i) = (G, \chi_i)$ (with $\chi_0 = 1_G$ and
  $\theta_i^G = p \chi_i$ for $1 \le i \le p - 1$) and claims that
  $g(f(K, \psi)) = (G, \chi_i) \ge (K, \psi)$ for every $(K, \psi) \in \Gamma_{p,1}(G)$,
  concluding that $\Gamma_{p,1}(G)$ is homotopy-equivalent to $\Gamma_p(N)$.
- **Counterexamples**:
  1. For $i = 0$ ($\theta_0 = 1_N$), any nontrivial linear character $\psi \in \mathrm{Irr}(G)$
     restricts to $1_N$ on $N = G'$, yet $(G, \psi) \not\le (G, 1_G)$ in $\Gamma_{p,1}(G)$
     because $[\psi, 1_G] = 0$. Formalized on $D_8 = \mathrm{DihedralGroup}\ 4$ ($p = 2$) in
     `Papers.arxiv_2512_22410.errata_frattini_proof_not_le_trivial`.
  2. In fact, no poset homotopy equivalence exists between $\Gamma_{2,1}(D_8)$ and
     $\Gamma_2(\Phi(D_8))$: every element of the principal component of $\Gamma_{2,1}(D_8)$
     has a unique minimal-maximal incidence structure forcing any endomorphism homotopic to
     the identity to fix all four linear characters of $D_8$, which cannot factor through the
     two-element poset $\Gamma_2(\Phi(D_8))$. Formalized in
     `Papers.arxiv_2512_22410.errata_frattini_proof_not_homotopyEquiv`.
- **Formalization**: The lemma statement $|\pi_0 \Gamma_{p,1}(G)| = p$ holds. Each non-principal
  fiber $f^{-1}(N, \theta_i)$ ($i \ge 1$) has top element $(G, \chi_i)$ and is therefore
  connected, while in the principal fiber $f^{-1}(N, 1_N)$ every nontrivial linear character
  $\psi \in \mathrm{Irr}(G)$ has kernel $M = \ker \psi$ of order $p^2$, giving the fence
  $(G, \psi) \ge (M, 1_M) \le (G, 1_G)$ in $\Gamma_{p,1}(G)$. Proved in
  `Papers.arxiv_2512_22410.card_piZero_gamma_p1_of_card_frattini_eq_prime`.

### 3. Direct-Product Character Assumption on $K_2 H_1$ in the Proof of Theorem C

- **Location**: Section 4, proof of Theorem C (case $I = 1$, subcase
  $H \cap K \ne 1$ for all $K \in \mathscr{X}$),
  `p-subgroups_with_irreducible_characters.tex:521-526`, `arXiv:2512.22410v1`.
- **Compiled claim**: With $H \trianglelefteq G$ of order $p^2$, $K_1, K_2$ of order $p^2$
  such that $H_1 = K_1 \cap H$ and $H_2 = K_2 \cap H$ satisfy $H = H_1 \times H_2$, the
  proof writes the characters $(K_2 H_1, 1_{K_2} \times 1_{H_1})$ and
  $(K_2 H_1, 1_{K_2} \times \varphi_{H_1})$, treating $K_2 H_1$ as an internal direct
  product $K_2 \times H_1$. (Line 526 also writes that $\Gamma_{p,1}(H)$ is connected rather
  than that all $(H, \varphi)$ lie in a single component of $\Gamma_{p,1}(G)$.)
- **Counterexample**: The subgroup $K_2 H_1$ need not be a direct product, even when $K_2$
  and $H_1$ are abelian and every subgroup $K$ of order $p^2$ meets $H$ nontrivially.
  Formalized on the wreath product $G = (C_4 \times C_4) \rtimes C_2$ of order $2^5$ (where
  all standing and local hypotheses of the $I = 1$ branch hold, $K_2$ and $H_1$ are abelian,
  and $K_2 H_1$ is non-abelian) in
  `Papers.arxiv_2512_22410.errata_theoremC_proof_K2H1_nonabelian`.
- **Formalization**: Since $|K_2 H_1| = p^3$ and $|K_2| = p^2$, $K_2$ has index $p$ in the
  $p$-group $K_2 H_1$ and is therefore normal in $K_2 H_1$, so $K_2 H_1 = K_2 \rtimes H_1$
  is a semidirect product. Lifting $\varphi_{H_1} \in \mathrm{Irr}(H_1)$ along
  $K_2 \trianglelefteq K_2 H_1$ yields an irreducible character of $K_2 H_1$ restricting to
  $1_{K_2}$ on $K_2$ and to $1_{H_2} \times \varphi_{H_1}$ on $H = H_2 \times H_1$,
  establishing $(H, 1_H) \sim (H, \varphi)$ inside $\Gamma_{p,1}(G)$ and hence connectivity
  of $\Gamma_{p,1}(G)$ via Lemma 4. Proved in
  `Papers.arxiv_2512_22410.theoremC_card_piZero_eq_card_inf`.

### Minor Typographical Notes

- **Section 4, Lemma 7 (`p-subgroups_with_irreducible_characters.tex:381-383`)**:
  The codomain of $\alpha$ is printed as $\Gamma_p(N)$ with $|\pi_0 \Gamma_p(N)| = p^2$; the
  intended codomain is $\Gamma_{p,1}(N)$ (which is discrete of size $p^2$, whereas
  $|\pi_0 \Gamma_p(C_{p^2})| = p$). Proved with $\Gamma_{p,1}(N)$ in
  `Papers.arxiv_2512_22410.card_piZero_gamma_p1_of_isCyclic_or_prod`.
- **Section 5, remark following Question 2 (`p-subgroups_with_irreducible_characters.tex:572`)**:
  The inequality $|\pi_0 \Gamma_{p,e}(G)| \le |\Gamma_p(Z)| = p$ is printed in reverse; the
  surjective monotone map $\alpha : \Gamma_{p,e}(G) \to \Gamma_p(Z)$ yields the lower bound
  $|\pi_0 \Gamma_{p,e}(G)| \ge |\pi_0 \Gamma_p(Z)| = p$. Proved in
  `Papers.arxiv_2512_22410.card_piZero_gamma_pe_ge_prime_of_inf_ne_bot`.

## Source & Attribution

- **Title**: *Connectivity of $p$-subgroup posets with irreducible characters*
- **Author(s)**: Hangyang Meng, Yuting Yang
- **Copyright**: Copyright © 2025 Hangyang Meng, Yuting Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.22410 (`arXiv:2512.22410v1`, submitted 2025-12-26); arXiv math.GR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
