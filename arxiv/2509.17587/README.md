# On finite groups with exactly one noncommutator (`arXiv:2509.17587v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete formalization in Lean 4 of Saveliy V. Skresanov, *"On finite groups with exactly one noncommutator"* (`arXiv:2509.17587v1`, *Sib. Electron. Mat. Izv.* 23:1 (2026) 603–607), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Source & Attribution

- **Title**: *On finite groups with exactly one noncommutator*
- **Author(s)**: Saveliy V. Skresanov
- **Copyright**: Copyright © 2025 Saveliy V. Skresanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.17587 (`arXiv:2509.17587v1`); Sib. Electron. Mat. Izv. 23:1 (2026) 603-607
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Strategy

Every compiled mathematical definition, construction, lemma, theorem, corollary, and degree-44 permutation computation in `onenoncomm.tex` is formalized inside `namespace Papers.arxiv_2509_17587`:

- **Section 1 (Introduction & Doubling Series)**:
  - `HasUniqueNoncommutator`: properties of groups with a single noncommutator `t` (`t ^ 2 = 1`, `t ∈ Z(G)`, `|G \ [G, G]| ≤ 1`, cyclic of order `2` or perfect), plus equivalence between $a^{-1}b^{-1}ab$ and Mathlib's `commutatorSet`.
  - Construction of `M22` (the sporadic Mathieu group `M₁₁` via `TauCeti.Sporadic.M11`, acting transitively and non-regularly on `22` points with every point stabilizer isomorphic to `alternatingGroup (Fin 6)`), the wreath product `WreathH = C₂ ≀ M22` (`|WreathH| = 2^22 · 7920`), and its derived subgroup `GMacHale = commutator WreathH` of order `16609443840`.
  - **Main Theorem (`main_theorem_GMacHale`) & Kourovka Question 17.76 (`question_17_76`)**: `GMacHale` has order `16609443840` and a unique noncommutator `tNoncomm = (allOnesVec, 1)`.
  - **Corollary (`exists_infinitely_many_finite_unique_noncommutator`) & Compactness (`exists_infinite_bounded_exponent_unique_noncommutator`)**: iterating `DoublingGroup G ht = (G × G) ⧸ ⟨(t, t)⟩` gives strictly larger finite examples, and a restricted-support parity quotient gives an infinite group of bounded exponent `16609443840` with a unique noncommutator.
  - Note: the paper ends Section 1 with an open question asking for the smallest nonabelian finite group with one noncommutator, which remains open.
- **Section 2 (Degree-44 Permutation Group & Conjugacy-Class Verification)**:
  - Explicit isomorphism `gMacHaleEquivGPerm44 : GMacHale ≃* G_perm44` with the 4-generator degree-44 permutation group, showing `|G_perm44| = 16609443840`, `|Z(G_perm44)| = 2`, `|ConjClasses GMacHale| = |ConjClasses G_perm44| = 1280`, `HasUniqueNoncommutator G_perm44`, and that the unique noncommutator of `G_perm44` is the involution `(0, 1)(2, 3)⋯(42, 43)`.
  - Conjugacy-class fixed-point criterion `mem_commutatorSet_iff_exists_fixed_conjClass` (`centerConjAct`) and fixed-point-freeness of `tNoncomm` on `ConjClasses GMacHale`.
  - Rather than importing GAP output as an unverified oracle, the proof classifies the 10 conjugacy classes of `M22` (`Mathieu22Classes`), verifies explicit linear-algebra commutator witnesses over `ZMod 2` for every nonidentity `M22` fiber (`NonIdCommutators`), proves every non-central base element `(w, 1)` is a commutator via orbit/block-transitivity arguments, and rules out `tNoncomm` using invariant odd-cardinality annihilator sets and Sylow 2-subgroup conjugation (`BaseCommutators`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2509.17587.lean` | Root paper export module |
| `Papers/arxiv-2509.17587/Basic.lean` | `HasUniqueNoncommutator`, intro lemmas, `centerConjAct`, `DoublingGroup`, infinite & bounded-exponent constructions |
| `Papers/arxiv-2509.17587/Mathieu22.lean` | Degree-44 generators `g1Perm`–`g4Perm`, `M22 ≃* M₁₁`, `Stab(i) ≃* A₆`, sharp 4-transitivity on `Fin 11` |
| `Papers/arxiv-2509.17587/Mathieu22Classes.lean` | Classification of the 10 conjugacy classes of `M22` and `S2Subgroup` dichotomy |
| `Papers/arxiv-2509.17587/WreathCommutator.lean` | `WreathH = C₂ ≀ M22`, `GMacHale`, `commVec`, `Z(GMacHale)`, `GMacHale ≃* G_perm44` |
| `Papers/arxiv-2509.17587/NonIdCommutators.lean` | Proof that all elements of `GMacHale` outside the base subgroup are commutators |
| `Papers/arxiv-2509.17587/BaseCommutators.lean` | Proof that `tNoncomm` is not a commutator and all other base elements are commutators |
| `Papers/arxiv-2509.17587/ConjClassesDual.lean` | Even-weight `ZMod 2` submodule, rank-nullity, and orthogonal duality for conjugacy-class counting |
| `Papers/arxiv-2509.17587/ConjClassesCount.lean` | Proof that `GMacHale` and `G_perm44` each have `1280` conjugacy classes |
| `Papers/arxiv-2509.17587/Main.lean` | Main theorems, Kourovka Question 17.76, infinite corollaries, and `G_perm44` results |

## Formalization Notes

None.
