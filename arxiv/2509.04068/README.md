# Classification of thin Jordan schemes (`arXiv:2509.04068v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`v4.36.0`, `module` system) of Mikhail Muzychuk, Christian Pech, and Andrew Woldar, *"Classification of thin Jordan schemes"*, **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Classification of thin Jordan schemes*
- **Author(s)**: Mikhail Muzychuk, Christian Pech, Andrew Woldar
- **Copyright**: Copyright © 2026 Mikhail Muzychuk, Christian Pech, Andrew Woldar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.04068v3 (`arXiv:2509.04068v3`); DOI: https://doi.org/10.5802/alco.489; *Algebraic Combinatorics* (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled-TeX theorem coverage**: Every mathematical definition, proposition, theorem, and structural example in `mainArXiv.tex` (`Sections 2–4`) is formalized inside `namespace Papers.arxiv_2509_04068` across the modules in `Papers/arxiv_2509_04068/`.
- **Repaired source discrepancies (`## Formalization Notes`)**: `Proposition 2.1(c)` (`L169(c)`, `mainArXiv.tex:169-176`, needing `|Ω| ≤ char(𝔽) + 1 ∨ char(𝔽) = 0`) and `Theorem 3.17` (`L788`, `mainArXiv.tex:788-790`, needing nonassociativity for the Chein-loop realization) are proved in sharp repaired form (`prop_L169_reg_of_char`, `thm_L788_nonassoc`) alongside machine-checked counterexamples (`errata_prop_L169_c_counterexample`, `errata_thm_L788_counterexample`).
- **Remark on small computational mentions**: Passing prose mentions of GAP/COCO2P computer checks (`CC(8, 31)`, `CC(8, 32)` at `mainArXiv.tex:264`; `AS(24, 526/597/669)` and the `STS(15)` order-`15` scheme at `mainArXiv.tex:134, 272-277`) are external computer-catalog remarks rather than numbered theoretical statements.

## Formalization Notes

Source inspected: `mainArXiv.tex` (`arXiv:2509.04068v3`, published in *Algebraic Combinatorics* (2026), DOI `10.5802/alco.489`).

Both discrepancies recorded below are minor missing hypotheses that admit sharp repaired formulations; every downstream theorem and proof in the paper goes through cleanly under standard Lean axioms.

1. **Proposition 2.1(c) (L169(c), `mainArXiv.tex:169-176`)**:
   - **Source statement**: For a rainbow $\mathfrak{S} = (\Omega, S)$ on a nonempty finite set $\Omega$ (`mainArXiv.tex:138`) and its rainbow algebra $\mathcal{A} = \langle \underline{s} \rangle_{s \in S} \subseteq M_\Omega(\mathbb{F})$ over a field $\mathbb{F}$ with $\mathrm{char}(\mathbb{F}) \neq 2$ (`mainArXiv.tex:148`), item (c) asserts that $\mathcal{A}$ is regular iff all basic relations of $\mathfrak{S}$ are regular.
   - **Discrepancy**: Combinatorial regularity always implies regularity of $\mathcal{A}$ (`Papers.arxiv_2509_04068.prop_L169_reg_of_isRegular` in `Background.lean`), but the converse can fail in small positive characteristic ($0 < \mathrm{char}(\mathbb{F})$ with $\mathrm{char}(\mathbb{F}) + 2 \le |\Omega|$). Because matrix multiplication by $J_\Omega$ sums entries modulo $\mathrm{char}(\mathbb{F})$, a non-regular relation whose row and column counts are all congruent modulo $\mathrm{char}(\mathbb{F})$ yields a matrix in $\langle J_\Omega \rangle$ despite non-constant integer valencies.
   - **Verified counterexample (`Papers.arxiv_2509_04068.errata_prop_L169_c_counterexample`, `ErrataWitnesses.lean`)**: On $\Omega = \mathrm{Fin}\,5$ over $\mathbb{F} = \mathbb{Z}/3\mathbb{Z}$ (which satisfies all standing assumptions: `Nonempty (Fin 5)` and `ringChar (ZMod 3) = 3 ≠ 2`, achieving the sharp failure threshold $|\Omega| = \mathrm{char}(\mathbb{F}) + 2$), the rank-$3$ rainbow `AssociationScheme.finFiveModThreeRainbow` has regular rainbow algebra over $\mathbb{Z}/3\mathbb{Z}$ while failing combinatorial regularity (vertex $0$ has $3$ out-neighbors in class $1$, whereas vertex $4$ has $0$).
   - **Repaired theorem (`Background.lean`)**: `Papers.arxiv_2509_04068.prop_L169_reg_of_char` proves the equivalence sharply under $|\Omega| \le \mathrm{char}(\mathbb{F}) + 1 \lor \mathrm{char}(\mathbb{F}) = 0$, and `prop_L169_reg_charZero` proves it for all characteristic-$0$ fields.

2. **Theorem 3.17 (L788, `mainArXiv.tex:788-790`)**:
   - **Source statement**: Citing Jespers–Leal–Milies (*J. Algebra* 176 (1995), Theorem 1.1), the second sentence of Theorem 3.17 asserts that any RA-loop is isomorphic to $L(G, *, g_0)$ for suitable $G$ and $g_0 \in Z(G)$ as described above, where $G$ is required (`mainArXiv.tex:762`) to be a finite group with $G / Z(G) \cong \mathbb{Z}_2^2$.
   - **Discrepancy**: Every Chein loop $L(G, *, g_0)$ constructed from a group $G$ with $G / Z(G) \cong \mathbb{Z}_2^2$ is strictly nonassociative (`Loop.CheinLoop.not_mul_assoc`, and has order $8 |Z(L)| \ge 16$ since $G' = \{1, s\} \subseteq Z(G)$ with $s \neq 1$). By contrast, every group is an associative RA-loop (`Loop.Group.isRALoop`). Jespers–Leal–Milies (*J. Algebra* 176 (1995), Theorem 1.1) explicitly includes the hypothesis that the RA-loop is *nonassociative*, which is omitted in the preprint's theorem statement.
   - **Verified counterexample (`Papers.arxiv_2509_04068.errata_thm_L788_counterexample`, `ErrataWitnesses.lean`)**: `Multiplicative (ZMod 2)` is a finite associative RA-loop that is not multiplicatively isomorphic to any `Loop.CheinLoop G hV4 g₀` with `Loop.IsKleinFourCentralQuotient G` and `g₀ ∈ Subgroup.center G`.
   - **Repaired theorem (`RegularThinRA.lean`)**: `Papers.arxiv_2509_04068.thm_L788_nonassoc` and `thm_L788_prod_twoGroup` establish the full Jespers–Leal–Milies classification and primary $2$-group direct-product splitting with the explicit nonassociativity hypothesis `(hna : ¬ ∀ u v w : L, (u * v) * w = u * (v * w))`.

## Module Map (`Papers/arxiv_2509_04068/`)

| Module | Paper Section | Key Declarations (`Papers.arxiv_2509_04068.*`) |
| :--- | :--- | :--- |
| `Background.lean` | §2 (`L169`–`L285`) | `relJordanComp`, `prop_L169_symm`/`_hom`/`_reg_of_char`, `prop_L216_a`/`_b`/`_c`, `algTotalAutGroupMulEquivProdZMod2`, `thinAS_algJAutGroup_eq_algTotalAutGroup`, `IsProperJordanScheme`, `example_L285_jordanScheme` |
| `NonregularThin.lean` | §3 & §3.1 (`L300`–`L332`) | `prop_L300` (`|S|/|Ω| ≤ 3/2` and equality iff thin), `jAlg`, `prop_L332_clm1`, `jGroupRelSet`, `jGroupAlg`, `isThinRelJordanScheme_jGroupRelSet` |
| `NonregularClassification.lean` | §3.1 (`L347`) | `prop_L347_clm2`, `prop_L347_clm2_alg` (every nonregular thin Jordan scheme is isomorphic to `jGroupRelSet G` for finite abelian `G`) |
| `NonregularIsomorphism.lean` | §3.1 (`L482`) | `twoFiberGroupRelSet`, `relCoherentClosure_jGroupRelSet_eq`, `thm_L482_c`, `thm_L482` (`jGroupRelSet G ≅ jGroupRelSet H ↔ G ≃* H`) |
| `RegularThinLoop.lean` | §3.2.1 (`L507`–`L682`) | `hatRel`, `hatRelSet`, `pointedLoop`, `prop_L507`, `prop_L535`, `prop_L568`, `prop_L582`, `cor_L629_subloopClosure`, `prop_L631`, `prop_L638`, `prop_L652` (Moufang loop), `prop_L682` (symmetric case) |
| `RegularThinCheinProj.lean` | §3.2.2 helper | `cheinProj`, `halfMulEquiv_group_not_cheinLoop` (associative vs. nonassociative separation) |
| `RegularThinRAIso.lean` | §3.2.2 helper | `cheinLoop_basis_split`, `halfMulEquiv_raLoop_exists_mulEquiv` (half-isomorphic RA-loops are isomorphic) |
| `RegularThinRA.lean` | §3.2.2–§3.2.3 (`L691`–`L792`) | `thm_L691`, `thm_L697` (`IsThinRelJordanScheme (hatRelSet S) ↔ Loop.IsRALoop S`), `prop_L736`, `thm_L788_const`/`_nonassoc`/`_prod_twoGroup`, `prop_L792` |
| `AutonomyOrbitals.lean` | §4 & §4.1(a) (`L894`–`L936`) | `permRelSet`, `prop_L894`, `rightNucleusPermSubgroup`, `prop_L911`, `relTensorSet`, `prop_L936_a` |
| `AutonomyJAut.lean` | §4.1(b) (`L936`) | `prop_L936_b` (`algJAutGroup = algTotalAutGroup` for 2-orbit configurations of semiregular subgroups) |
| `AutonomyMain.lean` | §4.2 (`L1033`) | `thm_L1033` (`IsAutonomous (hatRelSet S)` for every finite nonassociative RA-loop `S`) |
| `ErrataWitnesses.lean` | Witnesses | `errata_prop_L169_c_counterexample`, `errata_thm_L788_counterexample`, `nonvacuity_prop_L169_charZero`, `nonvacuity_nonregular_thin_zmod2`, `nonvacuity_regular_thin_dihedral4` |

## Reusable Infrastructure Added (`PaperLib/`)

- `PaperLib.Algebra.Loop.{Basic,HalfHom,RingAlternative,MoufangAssociativity,CheinLoop,CheinRALoop,CheinDecomposition}`: quasigroups, loops, nuclei/center, half-homomorphisms, Moufang's theorem (`Associates` subloop associativity), Chein loops, Jespers–Leal–Milies RA-loop structure theorem, and primary `2`-group decomposition.
- `PaperLib.Combinatorics.AssociationScheme.{Rainbow,RainbowFusion,JordanConfig,JordanBipartition,RelCoherentConfig,ThinCoherentConfig,JordanAut}`: relational rainbows, rainbow algebras, fusions and `RelRainbowIso`, coherent Jordan configurations/schemes, nonregular bipartition, relational coherent/WL-closure, Schurian theorem, `AAut`/`TAut`/`JAut`, Scott's thin scheme theorem, and autonomy.

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2509_04068
```
