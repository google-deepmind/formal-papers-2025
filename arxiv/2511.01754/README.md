# Access Hoare Logic (`arXiv:2511.01754`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arnold Beckmann and Anton Setzer, *Access Hoare Logic* (`arXiv:2511.01754`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Access Hoare Logic*
- **Author(s)**: Arnold Beckmann, Anton Setzer
- **Copyright**: Copyright © 2025 Arnold Beckmann, Anton Setzer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.01754 (`arXiv:2511.01754`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Access Hoare logic (`aHl`) formalizes *necessary* preconditions for access-control and security properties: an access Hoare triple $\langle P \rangle\, C\, \langle Q \rangle$ holds when every terminating execution of $C$ from state $s$ to state $s'$ satisfying $Q(s')$ must have started from a state $s$ satisfying $P(s)$.

The formalization builds on upstream `Cslib` transition-system carriers (`Cslib.LTS`, `Cslib.LTS.Deterministic`, `Cslib.LTS.DeterministicStateLabel`, `Cslib.LTS.Tr.toRelation`, and `Relation.dom`) and covers every formal definition, lemma, proposition, theorem, corollary, remark, admissible rule, and motivating example in the compiled source `main.tex`:

- **Abstract triples & preconditions (Sections 3 & 5)** over any `Cslib.LTS State Prog` (including Remark 5.7(a) for arbitrary deterministic binary relations), with constructive proofs of Remark 3.2, Lemmas 5.3–5.4, Corollaries 5.5–5.6, and Remark 5.7(b), plus the classical equivalence of Theorem 3.1 and a nondeterministic sharpness counterexample.
- **Imperative `WHILE` language & calculus `aHl` (Section 4)** with dependently typed states `State Var Val := (v : Var) → Val v`, big-step operational semantics `Exec`, finite-trace characterization of `while` loops, `Cslib.LTS.Deterministic` instance for `whileLTS`, all six inference rules of `aHl` (`skip`, assignment, consequence, composition, conditional, while), individual rule soundness proofs, and a diverging-loop sharpness witness for Corollary 5.6.
- **Soundness, Completeness & Admissible Rules (Section 6)** proving soundness (Theorem 6.1), strongest-precondition derivability (Proposition 6.3) with all intermediate strongest-precondition identities, completeness (Theorem 6.2), and admissibility of the conjunction and disjunction rules.
- **Motivating Case Studies (Section 2)** instantiated directly in the `WHILE` language and `aHl` calculus: electronic hotel keys (`hotelP1` vs. `hotelP2`), Bitcoin locking scripts (`bitcoinLockScript` and combined unlock-then-lock execution), and the `CheckList` loop (derived via the paper's loop invariant, together with total termination and equality of `checkListPre` with both `strongestPre` and `weakestPre`).

## Modules

- `Papers/arxiv_2511_01754/Triples.lean`: Hoare triples, access Hoare triples, Theorem 3.1, Remark 3.2, Definitions 5.1–5.2, Lemmas 5.3–5.4, Corollaries 5.5–5.6, Remark 5.7, and nondeterministic sharpness counterexample.
- `Papers/arxiv_2511_01754/WhileLang.lean`: `WHILE` syntax (`Cmd`), substitution (`subst`), big-step semantics (`Exec`), determinism (`instDeterministicWhileLTS`), the `aHl` proof system (`AccessHoareProvable`), individual rule soundness proofs (Sections 4.1–4.6), and `WHILE` specializations of Corollaries 5.5–5.6.
- `Papers/arxiv_2511_01754/SoundnessCompleteness.lean`: Theorem 6.1 (`soundness`), Proposition 6.3 (`strongestPre_provable`), Theorem 6.2 (`completeness`), and admissible conjunction/disjunction rules (`admissible_and`, `admissible_or`).
- `Papers/arxiv_2511_01754/Examples.lean`: Section 2.1 (`hotelP1`, `hotelP2`), Section 2.2 (`bitcoinLockScript`), and Section 2.3 (`checkList`).

## Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2511_01754.*`) |
| :--- | :--- |
| Section 2.1 (`main.tex:540-635`): Electronic keys `P1`, `P2` | `hotelP1_hoareTriple`, `hotelP2_hoareTriple`, `hotelP1_accessHoareProvable`, `hotelP1_accessHoareTriple`, `hotelP2_not_accessHoareTriple`, `hotelP2_not_accessHoareProvable` |
| Section 2.2 & Figure 1 (`main.tex:765-855`): Bitcoin locking script | `bitcoinLockScript_accessHoareProvable`, `bitcoinLockScript_hoareTriple`, `bitcoin_unlock_then_lock_requires_pre` |
| Section 2.3 (`main.tex:901-950`): `CheckList` while loop | `checkListPre_iff_mem`, `checkList_accessHoareProvable`, `checkList_accessHoareTriple`, `checkList_terminates`, `checkList_hoareTriple`, `checkList_isStrongestPrecondition`, `checkList_isWeakestPrecondition` |
| Section 3, eq. (1)–(2) (`main.tex:987-1005`): Triples | `HoareTriple`, `AccessHoareTriple` |
| Theorem 3.1 (`main.tex:1012-1020`): Equivalence of `aHt` and `Ht` | `accessHoareTriple_iff_hoareTriple_not` |
| Remark 3.2 (`main.tex:1106-1116`): Constructive equivalence directions | `accessHoareTriple_imp_hoareTriple_not`, `hoareTriple_not_imp_accessHoareTriple_not_not` |
| Section 4.1–4.6 (`main.tex:1118-1335`): `aHl` calculus & rule soundness | `Cmd`, `Exec`, `AccessHoareProvable`, `sound_skip`, `sound_assign`, `sound_conseq`, `sound_seq`, `sound_ite`, `sound_while` |
| Definition 5.1 & uniqueness (`main.tex:1373-1395`) | `IsWeakestPrecondition`, `isWeakestPrecondition_hoareTriple`, `isWeakestPrecondition_unique` |
| Definition 5.2 & uniqueness (`main.tex:1381-1395`) | `IsStrongestPrecondition`, `isStrongestPrecondition_accessHoareTriple`, `isStrongestPrecondition_unique` |
| Lemma 5.3 (`main.tex:1428-1467`): Characterization of $P^w$ | `weakestPre`, `isWeakestPrecondition_weakestPre` |
| Lemma 5.4 (`main.tex:1470-1498`): Characterization of $P^s$ | `strongestPre`, `isStrongestPrecondition_strongestPre` |
| Corollary 5.5 (`main.tex:1501-1545`): $P^s = P^w \cap T$ | `strongestPre_iff_terminates_and_weakestPre`, `strongestPre_eq_inter_terminates_weakestPre`, `while_strongestPre_eq_inter_terminates_weakestPre` |
| Corollary 5.6 (`main.tex:1599-1605`): $P^w = P^s$ for terminating programs | `weakestPre_iff_strongestPre_of_terminating`, `weakestPre_eq_strongestPre_of_terminating`, `while_weakestPre_eq_strongestPre_of_terminating` |
| Remark 5.7(a)–(b) (`main.tex:1608-1639`): General deterministic relations & $T \to P^s$ | `rel_strongestPre_iff_terminates_and_weakestPre`, `rel_weakestPre_eq_strongestPre_of_total`, `weakestPre_iff_terminates_imp_strongestPre`, `weakestPre_eq_terminates_imp_strongestPre` |
| Theorem 6.1 (`main.tex:1711-1714`): Soundness of `aHl` | `soundness` |
| Theorem 6.2 (`main.tex:1718-1721`): Completeness of `aHl` | `completeness`, `accessHoareProvable_iff_accessHoareTriple` |
| Proposition 6.3 (`main.tex:1739-1871`): Strongest-precondition derivability | `strongestPre_provable` |
| Section 6 (`main.tex:1873-1907`): Conjunction & Disjunction rules | `accessHoareTriple_and`, `accessHoareTriple_or`, `admissible_and`, `admissible_or` |

## Formalization Notes

- **Bitcoin locking script abstraction (Section 2.2 & Figure 1, `main.tex:765-855`)**: In the staged source `main.tex`, Section 2.2 and Figure 1 present Bitcoin locking and unlocking scripts conceptually in prose without explicit `WHILE` code or stack-based Bitcoin Script opcodes (Section 7 in `main.tex:1910-1988` is the Conclusion; no stack-based Bitcoin Script translation or Figure 2 appears in `main.tex`). Accordingly, `Papers.arxiv_2511_01754.bitcoinLockScript` (`Papers/arxiv_2511_01754/Examples.lean`) formalizes the standard $\mathtt{scriptPubKey}_{\mathtt{pubKeyHash}}$ specification at the Section 2.2 / Figure 1 level as a single `WHILE` boolean assignment over `pubKey`, `sig`, and `accept` (`decide (hash pubKey = pubKeyHash) && verifySig pubKey sig`), together with `Papers.arxiv_2511_01754.bitcoin_unlock_then_lock_requires_pre` for arbitrary sequential unlocking scripts `unlock`.
- **1-based indexing in `CheckList` (Section 2.3, `main.tex:901-950`)**: `main.tex:935` writes $\exists j \le \mathrm{lh}(L)\,(\mathrm{el}(j, L) = p)$ alongside the 1-based loop initialization `i := 1`; `Papers.arxiv_2511_01754.checkListPre` and `Papers.arxiv_2511_01754.checkListInv` explicitly include `1 ≤ j` (with `L[j - 1]? = some p`), and `Papers.arxiv_2511_01754.checkListPre_iff_mem` proves equivalence with list membership `s .key ∈ s .list`.
- **Nontrivial key space for `hotelP2` (Section 2.1, `main.tex:540-635`)**: `Papers.arxiv_2511_01754.hotelP2_not_accessHoareTriple` and `Papers.arxiv_2511_01754.hotelP2_not_accessHoareProvable` include `[Nontrivial Key]` so that at least two distinct keys exist (excluding subsingleton key types where `ck1 = dk` holds trivially).

## Related formalizations

- **Companion Agda formalization (Arnold Beckmann, Anton Setzer)** — Authors' companion Agda formalization described in arXiv:2511.01754 (no separate public repository URL); this Lean 4 package is an independent AI-generated formalization from the paper.
