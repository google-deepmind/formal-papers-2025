# Monochromatic 4-AP Avoidance in 2-Colorings of $\mathbb{Z}/p\mathbb{Z}$ and $W_c(4, 2)$ (`arXiv:2509.14595v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Monochromatic 4-AP avoidance in $2$-colorings of $\mathbb{Z}/p\mathbb{Z}$ for primes $p\ge 5$ and a computation of $W_c(4,2)$*
- **Author(s)**: Keane Maverick (Keane Maverick Irawan)
- **Source**: https://arxiv.org/abs/2509.14595 (`arXiv:2509.14595v2`, September 2025)
- **Copyright**: Copyright © 2025 Keane Maverick (Keane Maverick Irawan), retained under CC BY 4.0.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is licensed without warranties of any kind pursuant to Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2509_14595.lean` and `Papers/arxiv_2509_14595/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2509.14595v2`, translating its mathematical definitions, structural reductions, finite enumerations, and cyclic van der Waerden proofs into Lean 4 (released under Apache-2.0). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Foundations

Complete, unconditional, `sorry`-free Lean 4 (`v4.36.0`) formalization of `arXiv:2509.14595v2` in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** external `megatheorem` axioms and **zero** conditional or open-conjecture hypotheses, with every declaration strictly scoped inside `namespace Papers.arxiv_2509_14595`:

- Every mathematical definition, structural lemma, lifting equivalence, period-divides-step obstruction, worked $p = 7$ theorem/corollary, small-prime ($p \in \{5, 7, 11\}$) enumeration and dihedral/color-swap orbit decomposition, Boolean 4-CNF equivalence, composite/prime cyclic van der Waerden sweep across all positive moduli $M \ge 1$, Chvátal's interval van der Waerden evaluation $W(2, 4) = 35$, exact cyclic van der Waerden evaluation $W_c(4, 2) = 34$, and the global prime classification ($p \in \{5, 7, 11\}$ for primes $p \ge 5$) are proved unconditionally under standard Lean axioms.
- Rather than relying on external SAT/DRAT logs, the finite unsatisfiability ranges ($M = 34$, primes $p \in \{13, 17, 19, 23, 29, 31\}$, composite moduli in $\{13, \dots, 33\} \setminus \{14, 15, 18, 21, 22, 33\}$, and `Fin 35` for $W(2, 4) = 35$) are proved directly in the Lean kernel via dihedral/reversal boundary normalization and unit-propagation case splits.
- Narrative literature background on asymptotic monochromatic progression densities cited from Lu–Peng (2012) (`m_4(ℤ_n) ≥ 7/96`) and external Python/shell CLI reproduction scripts in Section 4 are background/tooling commentary rather than theorem dependencies; the mathematical content of Section 4 (42-window verification, $p \in \{5, 7, 11\}$ orbit counts, 4-CNF clause equivalence, and composite-modulus witnesses at $M = 22$ and $M = 33$) is formalized directly.

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Main mathematical content |
|:--- |:--- |:--- |
| Background prerequisite (`[Chvatal1970]`, `[BurkertJohnson2011]`) | `PaperLib/Combinatorics/Ramsey/CyclicProgression.lean` | Chvátal's theorem `Nat.vanDerWaerden_two_four` ($W(2, 4) = 35$), non-degenerate cyclic progressions `ZMod.IsNondegArithProg`, `ZMod.IsCyclicArithProgRamsey`, interval-to-cycle reduction, and Burkert–Johnson thresholds `Nat.cyclicVanDerWaerden` ($W_c(r, k) \le W(r, k)$). |
| Section 1 ("Setting and basic definitions") & Section 2.1 | `Papers/arxiv_2509_14595/Defs.lean`, `Papers/arxiv_2509_14595/MixedCompactness.lean` | Integer 4-APs (`IsMonoFourAP`, `AvoidsMonoFourAPNondiv`), mixed 4-AP avoidance (`AvoidsMixedFourAP`) and `ℕ∞`-valued threshold `mixedFourVanDerWaerden` with Tychonoff compactness theorem `mixedFourVanDerWaerden_eq_top_iff`, periodic lifting `periodicColoring`, residue 4-APs (`fourAPSet`, `AvoidsNonzeroFourAP`, `AvoidsNondegFourAP`), and scoped `DihedralGroup M` / `DihedralGroup M × Equiv.Perm Bool` group actions. |
| Sections 2.2–2.4 (Lemmas 2.1–2.5, Remarks 2.1–2.2, Theorem 2.1) & Section 4.4 | `Papers/arxiv_2509_14595/Preliminaries.lean` | Prime non-degeneracy equivalence and $p(p-1)$ window count, step-reversal symmetry and $\lfloor(p-1)/2\rfloor$ step reduction, nontrivial rotation non-invariance and boundary normalization, run-of-4 exclusion, periodic residue lifting, period-divides-step obstruction, minimal period bound $p \le T$, and Boolean 4-CNF clause equivalence. |
| Section 3 (Theorems 3.1–3.2, Corollaries 3.1–3.2) & Section 4.2 | `Papers/arxiv_2509_14595/SevenCase.lean` | Worked $p = 7$ witness `sevenWitness` (`BBBRBRR`), global avoidance for $7 \nmid d$, mixed van der Waerden infinitude $W_{D_R, D_B}(2, 4) = \infty$, minimal period $7$, free $D_7$ action, 28 solutions, 2 $D_7$-orbits (`BBBRBRR`, `BBRBRRR`), and 1 $(D_7 \times \langle\tau\rangle)$-orbit. |
| Prime classification summary (Table 1, Remark 3.1) & Section 4.3 | `Papers/arxiv_2509_14595/FiveCase.lean`, `Papers/arxiv_2509_14595/ElevenCase.lean` | Explicit witnesses `fiveWitness` (`BBBRR`) and `elevenWitness` (`BBBRBBRBRRR`), minimal periods $5$ and $11$, mixed van der Waerden infinitude, exact solution counts ($20$ at $p = 5$, $44$ at $p = 11$), $D_p$-orbit counts ($4$ and $2$), and $(D_p \times \langle\tau\rangle)$-orbit counts ($2$ and $1$). |
| Relation to cyclic van der Waerden numbers (Theorem 3.3) & Section 4.7 | `Papers/arxiv_2509_14595/CyclicWitnesses.lean`, `Papers/arxiv_2509_14595/CyclicUnsatSweep.lean`, `Papers/arxiv_2509_14595/CyclicClassification.lean` | Algebraic composite-multiple lifting (`k ≤ 3`), explicit witnesses for $1 \le M \le 12$ and $M \in \{14, 15, 18, 21, 22, 33\}$ (including `witnessMod22` and `witnessMod33`), symmetry-reduced UNSAT proofs across $13 \le M \le 34$, exact evaluation `cyclicVanDerWaerden_two_four` / `cyclicVanDerWaerdenPaper_four_two` ($W_c(4, 2) = 34$), complete modulus criterion `isCyclicArithProgRamsey_four_two_iff_modulus`, and prime nonexistence for $p \ge 13$. |
| Prime classification summary & Corollary 3.3 | `Papers/arxiv_2509_14595/Classification.lean` | Global prime classification `exists_avoidsNondegFourAP_prime_iff` and `exists_avoidsMonoFourAPNondiv_prime_iff` ($p \in \{5, 7, 11\}$ for primes $p \ge 5$), minimal period classification `isLeast_period_avoidsMonoFourAPNondiv_of_mem_five_seven_eleven`, and nonexistence corollary `isEmpty_avoidsNondegFourAP_of_prime_notMem`. |

## Headline Declarations (in `namespace Papers.arxiv_2509_14595`)

- `Papers.arxiv_2509_14595.cyclicVanDerWaerden_two_four` / `Papers.arxiv_2509_14595.cyclicVanDerWaerdenPaper_four_two` ($W_c(4, 2) = 34$, Theorem 3.3)
- `Papers.arxiv_2509_14595.isCyclicArithProgRamsey_four_two_iff_modulus` (complete characterization of cyclic 4-AP Ramseyness for all $M \ge 1$)
- `Papers.arxiv_2509_14595.prime_le_period_of_avoidsMonoFourAPNondiv` (Theorem 2.1)
- `Papers.arxiv_2509_14595.avoidsMonoFourAPNondiv_periodicColoring_sevenWitness`, `Papers.arxiv_2509_14595.mixedFourVanDerWaerden_eq_top_of_not_seven_dvd`, `Papers.arxiv_2509_14595.isLeast_period_avoidsMonoFourAPNondiv_seven` (Theorem 3.1, Corollaries 3.1 & 3.2)
- `Papers.arxiv_2509_14595.card_avoidsNondegFourAP_seven`, `Papers.arxiv_2509_14595.card_dihedralOrbits_avoidsNondegFourAP_seven`, `Papers.arxiv_2509_14595.card_dihedralSwapOrbits_avoidsNondegFourAP_seven` (Theorem 3.2)
- `Papers.arxiv_2509_14595.card_avoidsNondegFourAP_five`, `Papers.arxiv_2509_14595.card_dihedralOrbits_avoidsNondegFourAP_five`, `Papers.arxiv_2509_14595.card_dihedralSwapOrbits_avoidsNondegFourAP_five`, `Papers.arxiv_2509_14595.card_avoidsNondegFourAP_eleven`, `Papers.arxiv_2509_14595.card_dihedralOrbits_avoidsNondegFourAP_eleven`, `Papers.arxiv_2509_14595.card_dihedralSwapOrbits_avoidsNondegFourAP_eleven` (Table 1 & Section 4.3)
- `Papers.arxiv_2509_14595.exists_avoidsNondegFourAP_prime_iff`, `Papers.arxiv_2509_14595.exists_periodic_avoidsMonoFourAPNondiv_prime_iff`, `Papers.arxiv_2509_14595.exists_avoidsMonoFourAPNondiv_prime_iff` (Corollary 3.3)

## Verification

All modules compile cleanly with zero `sorry`s under Lean `v4.36.0` (`lake build`) and depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
