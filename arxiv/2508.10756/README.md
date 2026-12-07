# Strong Gelfand Pairs of the Dihedral and Dicyclic Groups (`arXiv:2508.10756v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Joseph E. Marrow**, *"Strong Gelfand Pairs of the Dihedral and Dicyclic
Groups"*, `arXiv:2508.10756v1` (2025-08-14).

## Source & Attribution

- **Title**: *Strong Gelfand Pairs of the Dihedral and Dicyclic Groups*
- **Author**: Joseph E. Marrow (Department of Mathematics, Brigham Young University)
- **Copyright**: Copyright © 2025 Joseph E. Marrow, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2508.10756 (formalized version: `arXiv:2508.10756v1`,
  `Strong_Gelfand_Pairs_of_the_Dihedral_and_Dicyclic_Groups.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is licensed as-is without warranties or
  representations of any kind, as set forth in Section 5 of CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2508_10756.lean` and
  `Papers/arxiv_2508_10756/*.lean`) and `Papers/arxiv_2508_10756/README.md` are an AI-generated
  formalization adapted from the source preprint, translating its definitions, statements, and
  proofs into machine-checked Lean 4 (including the parity refinements on Corollary 3.4 and
  Proposition 4.3 recorded under `## Formalization Notes` below). No endorsement by or affiliation
  with the original author is implied.

## Mathematical Scope

Every valid definition, lemma, proposition, corollary, and theorem of `arXiv:2508.10756v1`—together
with literal universal disproofs, standing-hypothesis non-vacuity witnesses, concrete
counterexamples, and sharp odd-parity repairs for the two unrefined even-parameter statements
(Corollary 3.4 and Proposition 4.3)—is formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s, zero megatheorem axioms, and zero unproved
hypotheses, with all paper-level declarations placed inside `namespace Papers.arxiv_2508_10756`:

- **Carriers and Gelfand-pair definitions**: Dihedral groups $\mathrm{D}_{2n}$ (`DihedralGroup n`,
  order $2n$) and dicyclic groups $\mathrm{Dic}_{4n}$ (`QuaternionGroup n`, order $4n$) are
  modeled directly on Mathlib's concrete group types, and Gelfand / strong Gelfand pairs
  (`Papers.arxiv_2508_10756.IsGelfandPair`, `Papers.arxiv_2508_10756.IsStrongGelfandPair`,
  `Papers.arxiv_2508_10756.IsStrongGelfandSubgroup`, abbrevs for `Subgroup.IsGelfandPair`,
  `Subgroup.IsStrongGelfandPair`, `Subgroup.IsStrongGelfandSubgroup`) are defined on
  finite-dimensional complex representations `FDRep ℂ G` and proved equivalent to the normalized
  character inner-product bound $\langle \psi \uparrow G, \chi \rangle \le 1$ over
  `TauCeti.irreducibleCharacters ℂ`.
- **Main classifications and parity refinements**: Both Theorem 1.1 and Theorem 1.2 hold verbatim
  in their stated forward (`if ... then`) direction
  (`Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_imp` and
  `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_imp`).
  For the sufficiency of the index-two rotation subgroup $\langle a^2 \rangle$, Corollary 3.4
  ($\mathrm{D}_{2n}$ with $n = 2m$) holds if and only if $m$ is odd, and Proposition 4.3
  ($\mathrm{Dic}_{4n}$) holds if and only if $n$ is odd; both sharp equivalences, literal
  universally quantified disproofs, standing-hypothesis non-vacuity witnesses, and concrete
  counterexamples ($\mathrm{D}_8$, $\mathrm{Dic}_8$, $\mathrm{Dic}_{16}$) are proved and
  documented under `## Formalization Notes` below.

## Formalization Notes

All citations below refer to the compiled LaTeX source
`Strong_Gelfand_Pairs_of_the_Dihedral_and_Dicyclic_Groups.tex` of
Joseph E. Marrow, *Strong Gelfand Pairs of the Dihedral and Dicyclic Groups*, `arXiv:2508.10756v1`
(2025-08-14). While the forward classification implications in Theorem 1.1 and Theorem 1.2 hold
verbatim as stated, two intermediate sufficiency statements concerning the subgroup
$\langle a^2 \rangle$ require an odd-parity condition so that the two conjugate linear characters
in the restricted $2$-dimensional character remain distinct:

1. **Parity Condition on $m$ in Corollary 3.4 (Section 3, lines 334–336)**:
   - **Source statement (`arXiv:2508.10756v1`, Section 3, lines 334–336; see also line 325,
     Section 1 Theorem 1.1(iv) line 96, and line 372)**:
     > *"Let $n \ge 3$. If $n = 2m$ then $(\mathrm{D}_{2n}, \langle a^2 \rangle)$ is a strong Gelfand
     > pair."*
   - **Mathematical discrepancy**: In Section 3, line 325, the inner product of the restricted
     $2$-dimensional irreducible character $\psi_j \downarrow \langle a^2 \rangle$
     ($1 \le j \le m - 1$) with the linear character $\mu_k$ ($0 \le k \le m - 1$) of
     $\mathcal{C}_m \cong \langle a^2 \rangle$ is written as $1$ when $k = j$ or $k + j = m$, and
     $0$ otherwise. Each condition $k \equiv j \pmod{m}$ and $k \equiv -j \pmod{m}$ contributes $1$
     independently to $\langle \psi_j \downarrow \langle a^2 \rangle, \mu_k \rangle$. When $m$ is
     **even** (i.e. $4 \mid n$), the midpoint index $j = k = m / 2$ satisfies
     $1 \le m / 2 \le m - 1$ as well as both $k = j$ and $k + j = m$ simultaneously, giving
     $\psi_{m/2}((a^2)^r) = 2(-1)^r = 2 \mu_{m/2}((a^2)^r)$ and
     $\langle \mu_{m/2} \uparrow \mathrm{D}_{2n}, \psi_{m/2} \rangle = 2 > 1$.
     Note that Proposition 3.3 ($(\mathrm{D}_{2n}, \langle a \rangle)$ is a strong Gelfand pair
     for all $n \ge 3$) and the forward implication of Theorem 1.1
     (`Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_imp`) hold for all parities.
   - **Lean disproofs, witnesses, and repaired statements (`Papers/arxiv_2508_10756/Dihedral.lean`)**:
     - `Papers.arxiv_2508_10756.not_isStrongGelfandPair_dihedralGroup_four_zpowers_sq`: concrete
       counterexample at $n = 4 \ge 3$ ($m = 2$, $\mathrm{D}_8$), proving
       `¬ Subgroup.IsStrongGelfandPair (DihedralGroup 4) (Subgroup.zpowers (DihedralGroup.r 1 ^ 2))`.
     - `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_r_one_sq_of_even`: general disproof
       for all $n = 2m$ with $m \ge 1$ and `Even m`.
     - `Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_r_one_sq`: literal negation
       of the unrefined universally quantified statement of Corollary 3.4, paired with the
       standing-hypothesis non-vacuity witness
       `Papers.arxiv_2508_10756.exists_three_le_and_eq_two_mul`.
     - `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_of_odd` and
       `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_r_one_sq_iff`: sharp odd-parity repair
       and bidirectional equivalence (`↔ Odd m`), incorporated into
       `Papers.arxiv_2508_10756.isStrongGelfandPair_dihedralGroup_iff` and witnessed on
       $\mathrm{D}_{12}$ ($n = 6 = 2 \cdot 3$) in
       `Papers.arxiv_2508_10756.dihedralGroup_six_strongGelfand_witness`.

2. **Parity Condition on $n$ in Proposition 4.3 (Section 4, lines 503–505)**:
   - **Source statement (`arXiv:2508.10756v1`, Section 4, lines 503–505; see also Table 11,
     line 559, line 568, Section 1 Theorem 1.2(iii) line 101, and line 593)**:
     > *"Let $n \ge 2$. The pair $(\mathrm{Dic}_{4n}, \langle a^2 \rangle)$ is a strong Gelfand pair."*
   - **Mathematical discrepancy**: In $\mathrm{Dic}_{4n}$, the generator $a$ has order $2n$, so the
     $2$-dimensional irreducible characters $\psi_j$ ($1 \le j \le n - 1$) satisfy
     $\psi_j(a^s) = e^{\pi i s j / n} + e^{-\pi i s j / n}$. Restricting to $(a^2)^r = a^{2r}$
     ($0 \le r \le n - 1$) doubles the exponent to $e^{2\pi i r j / n} + e^{-2\pi i r j / n}$
     (Table 11, line 559 omits the factor of $2$ in the exponent on $(a^2)^r$, and line 568
     writes $k + j = m$ instead of $k + j = n$). Whenever $n = 2m \ge 2$ is **even**, choosing
     $j = k = m = n / 2$ ($1 \le n / 2 \le n - 1$) satisfies both $k = j$ and $k + j = n$, giving
     $\psi_{n/2}((a^2)^r) = 2(-1)^r = 2 \mu_{n/2}((a^2)^r)$ and inner product $2 > 1$. In
     particular, at $n = 2$ ($\mathrm{Dic}_8 = Q_8$) one has $a^2 = b^2$, where Corollary 4.6
     (line 588) already records that $(\mathrm{Dic}_{4n}, \langle b^2 \rangle)$ is not a strong
     Gelfand pair for $n \ge 2$, whereas at $n = 4$ ($\mathrm{Dic}_{16}$) the subgroup
     $\langle a^2 \rangle \cong \mathcal{C}_4$ is distinct from the center
     $\langle b^2 \rangle \cong \mathcal{C}_2$ and still fails to be strong Gelfand. Corollary 4.4,
     Proposition 4.5, Corollary 4.6, and the forward implication of Theorem 1.2
     (`Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_imp`) all hold verbatim for
     every $n \ge 2$; in Lean, Corollary 4.4 is proved directly without relying on the even-$n$
     case of Proposition 4.3.
   - **Lean disproofs, witnesses, and repaired statements (`Papers/arxiv_2508_10756/Dicyclic.lean`)**:
     - `Papers.arxiv_2508_10756.not_isStrongGelfandPair_quaternionGroup_two_zpowers_sq` ($n = 2$,
       $\mathrm{Dic}_8 = Q_8$) and
       `Papers.arxiv_2508_10756.not_isStrongGelfandPair_quaternionGroup_four_zpowers_sq` ($n = 4$,
       $\mathrm{Dic}_{16}$): concrete counterexamples.
     - `Papers.arxiv_2508_10756.quaternionGroup_four_zpowers_a_one_sq_witness`: standing-hypothesis
       non-vacuity and sharpness witness at $n = 4$ showing $2 \le 4$, $\mathrm{Dic}_{16}$ is
       noncommutative, and $\langle a^2 \rangle \cong \mathrm{QuaternionGroup}\ 1$ is nontrivial
       and distinct from the center yet fails to form a strong Gelfand pair.
     - `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_a_one_sq_of_even`: general disproof
       for all $n \ge 2$ with `Even n`.
     - `Papers.arxiv_2508_10756.not_forall_isStrongGelfandPair_zpowers_a_one_sq`: literal negation
       of the unrefined universally quantified statement of Proposition 4.3.
     - `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one_sq_of_odd` and
       `Papers.arxiv_2508_10756.isStrongGelfandPair_zpowers_a_one_sq_iff`: sharp odd-parity repair
       and bidirectional equivalence (`↔ Odd n`), incorporated into
       `Papers.arxiv_2508_10756.isStrongGelfandPair_quaternionGroup_iff` and witnessed on
       $\mathrm{Dic}_{12}$ ($n = 3$) in
       `Papers.arxiv_2508_10756.quaternionGroup_three_strongGelfand_witness`.

3. **Minor Prose and Cross-Reference Clarifications in Section 4**:
   - **Terminology in Proposition 4.2 (line 499) and Theorem 1.2 proof (line 593)**:
     Lines 499 and 593 write *"dihedral subgroup"* where *"dicyclic subgroup"*
     $\mathrm{Dic}_{4k} \le \mathrm{Dic}_{4n}$ is intended
     (`Papers.arxiv_2508_10756.isStrongGelfandSubgroup_dicyclicSubgroup`,
     `Papers.arxiv_2508_10756.isStrongGelfandSubgroup_of_mulEquiv_quaternionGroup`).
   - **Cross-reference in Corollary 4.6 proof (line 590)**:
     Line 590 cites Corollary 4.4 in place of Proposition 4.5 (together with the $n = 2$ case);
     `Papers.arxiv_2508_10756.not_isStrongGelfandPair_zpowers_xa_zero_sq` and
     `Papers.arxiv_2508_10756.not_isStrongGelfandPair_center` prove the claim unconditionally for
     all $n \ge 2$.

## Section-to-Module Mapping

| Paper section (`arXiv:2508.10756v1`) | Results covered | Lean module(s) |
| :--- | :--- | :--- |
| §1 Introduction (lines 86–104) | Gelfand & strong Gelfand pairs, Theorem 1.1, Theorem 1.2, $\mathrm{Dic}_4 \cong \mathcal{C}_4$ remark | `PaperLib.RepresentationTheory.Induction.GelfandPair`, `Papers.arxiv_2508_10756.Prelims`, `Papers.arxiv_2508_10756.Dihedral`, `Papers.arxiv_2508_10756.Dicyclic` |
| §2 Definitions and Preliminary Results (lines 105–154) | Presentations of $\mathrm{D}_{2n}$ and $\mathrm{Dic}_{4n}$, Lemma 2.1, strong Gelfand subgroups, Lemma 2.2, Lemma 2.3 | `PaperLib.RepresentationTheory.Induction.GelfandPair`, `PaperLib.GroupTheory.SpecificGroups.DihedralSubgroup`, `PaperLib.GroupTheory.SpecificGroups.QuaternionSubgroup`, `Papers.arxiv_2508_10756.Prelims`, `Papers.arxiv_2508_10756.Dihedral`, `Papers.arxiv_2508_10756.Dicyclic` |
| §3 Dihedral Groups (lines 155–374) | Abelian cases $n = 1, 2$, Proposition 3.1, Proposition 3.2, Proposition 3.3, Corollary 3.4 (parity refinement & counterexamples), Proposition 3.5, proof of Theorem 1.1 | `Papers.arxiv_2508_10756.Dihedral` |
| §4 Dicyclic Groups (lines 375–594) | Abelian case $n = 1$, Proposition 4.1, Proposition 4.2, Proposition 4.3 (parity refinement & counterexamples), Corollary 4.4, Proposition 4.5, Corollary 4.6, proof of Theorem 1.2 | `Papers.arxiv_2508_10756.Dicyclic` |
| Umbrella export | Re-exports all paper modules | `Papers.arxiv_2508_10756` (`Papers/arxiv_2508_10756.lean`) |
