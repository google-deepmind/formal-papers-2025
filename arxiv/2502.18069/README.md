# Duality of Codes over Non-unital Rings of Order Six

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`) by Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez.

## Formalization Notes

The notes below record verified mathematical discrepancies found in the compiled text of Altaf Alshuhail, Rowena Alma Betty, and Lucky Galvez, *Duality of Codes over Non-unital Rings of Order Six* (`arXiv:2502.18069v1`, `main.tex`).

### 1. Cyclicity of length-2 quasi self-dual $H_{23}$-codes (Section 6.1)

- **Source location**: `arXiv:2502.18069v1`, Section 6.1 (`main.tex`, lines 851–863).
- **Source statement**: After listing the three permutation-inequivalent quasi self-dual (QSD) $H_{23}$-codes of length $2$ with $\mathcal{C}_a = \langle (1, 1) \rangle \subseteq \mathbb{F}_2^2$ and $\sigma_i(\mathcal{C}_b) \in \{\langle (1, 0) \rangle, \langle (1, 1) \rangle, \langle (1, 2) \rangle\} \subseteq \mathbb{F}_3^2$, the text states *"By Corollary 4.11, all these codes are cyclic,"* and the accompanying table marks the first row ($\sigma_i(\mathcal{C}_b) = [1, 0]$) as `cyclic`.
- **Note**: The ternary code $\mathcal{C}_b = \langle (1, 0) \rangle \subseteq \mathbb{F}_3^2$ is not cyclic, because the cyclic shift of $(1, 0)$ is $(0, 1) \notin \langle (1, 0) \rangle$. By Theorem 4.9 and Corollary 4.11, the corresponding length-$2$ QSD $H_{23}$-code $\mathcal{C} = a \langle (1, 1) \rangle \oplus b \langle (1, 0) \rangle$ is therefore not cyclic. Furthermore, no code permutation equivalent to $\mathcal{C}$ is cyclic, since the only coordinate-permutation images of $\langle (1, 0) \rangle$ in $\mathbb{F}_3^2$ are $\langle (1, 0) \rangle$ and $\langle (0, 1) \rangle$, neither of which is cyclic. The other two classes ($\mathcal{C}_b = \langle (1, 1) \rangle$ and $\mathcal{C}_b = \langle (1, 2) \rangle$) are cyclic, so exactly two of the three permutation-inequivalent length-$2$ QSD $H_{23}$-codes are cyclic.
- **Formal counterexample** (`Papers/arxiv_2502_18069/SmallClassificationsH23.lean`):
  - `Papers.arxiv_2502_18069.isQSD_qsdH23Len2 0`: `qsdH23Len2 0 = H23Code.fromParts binSD2 ter2_10` is a genuine length-$2$ QSD $H_{23}$-code.
  - `Papers.arxiv_2502_18069.not_isCyclic_qsdH23Len2_zero`: `¬ (qsdH23Len2 0).IsCyclic`.
  - `Papers.arxiv_2502_18069.not_exists_isCyclic_permEquiv_qsdH23Len2_zero`: no $H_{23}$-code permutation equivalent to `qsdH23Len2 0` is cyclic.
  - `Papers.arxiv_2502_18069.not_forall_isQSD_isCyclic_H23_len2`: `¬ ∀ C : H23Code 2, C.IsQSD → C.IsCyclic`.
- **Amended statement** (`Papers/arxiv_2502_18069/SmallClassificationsH23.lean`):
  - `Papers.arxiv_2502_18069.isCyclic_iff_qsdH23Len2`: a length-$2$ QSD $H_{23}$-code is cyclic if and only if it equals `qsdH23Len2 1` (with $\mathcal{C}_b = \langle (1, 1) \rangle$) or `qsdH23Len2 2` (with $\mathcal{C}_b = \langle (1, 2) \rangle$).
  - `Papers.arxiv_2502_18069.natCard_permClasses_isQSD_and_isCyclic_H23_len2`: there are exactly $2$ permutation-equivalence classes of cyclic length-$2$ QSD $H_{23}$-codes.

### 2. Minor typographical slip in Theorem 4.2(ii) (Section 4)

- **Source location**: `arXiv:2502.18069v1`, Section 4, Theorem 4.2(ii).
- **Note**: Theorem 4.2(ii) prints $\mathcal{C}^{\perp} = a \, \mathbb{F}_3^n \oplus b \, \mathcal{C}_b^{\perp}$, which is a minor typographical slip for $\mathcal{C}^{\perp} = a \, \mathbb{F}_2^n \oplus b \, \mathcal{C}_b^{\perp}$ (as confirmed by the accompanying statement in the same item that $(\mathcal{C}^{\perp})^{\perp} = \mathcal{C}$ if and only if $\mathcal{C}_a = \mathbb{F}_2^n$). The formalization proves the intended identity in `Papers.arxiv_2502_18069.H32Code.dual_eq_fromParts` (`Papers/arxiv_2502_18069/Duality.lean`).

## Source & Attribution

- **Title**: *Duality of Codes over Non-unital Rings of Order Six*
- **Author(s)**: Altaf Alshuhail, Rowena Alma Betty, Lucky Galvez
- **Copyright**: Copyright © 2025 Altaf Alshuhail, Rowena Alma Betty, Lucky Galvez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.18069 (`arXiv:2502.18069v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, propositions, corollaries, examples, and explicit small-length classifications are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2502_18069` and exported from `Papers.arxiv_2502_18069` (`Papers/arxiv_2502_18069.lean`).

- **Theoretical results and worked examples**: Every theorem, proposition, corollary, structural remark, and worked build-up example in Sections 2–6 of `arXiv:2502.18069v1` is formalized and proved unconditionally under standard Lean axioms, built on canonical finite-field code carriers (`Submodule (ZMod p) (Fin n → ZMod p)`), duality/LCD/cyclic predicates (`Submodule.euclideanDual`, `Submodule.IsSelfOrthogonal`, `Submodule.IsSelfDual`, `Submodule.IsLCD`, `TauCeti.IsCyclicCode`), permutation equivalence and automorphism groups (`TauCeti.IsPermutationEquivalent`, `TauCeti.AdditiveCode.permutationAut`, `TauCeti.tetracode`), non-unital ring ideals (`NonUnitalCommRing`, `TwoSidedIdeal`), and double cosets (`DoubleCoset.Quotient`).
- **Explicit small-length QSD classifications**: All explicitly listed generator-matrix classifications in Sections 6.1 and 6.2 are proved exhaustively under standard Lean axioms:
  - Length $n = 2$ QSD $H_{23}$-codes: exact $3$-class classification, together with a formal counterexample and adjusted formulation for the cyclicity statement on `arXiv:2502.18069v1` lines 851 and 857 (see `## Formalization Notes`).
  - Length $n = 4$ QSD $H_{23}$-codes: exact $30$-class classification matching all $30$ listed generator matrices and verification of the cyclic witness.
  - Length $n = 6$ QSD $H_{23}$-codes: uniqueness of the binary self-dual code `binSD6`, reduction of the QSD class count to a single sum of double-coset cardinalities over ternary $[6, 3]$ representatives, and a concrete length-$6$ QSD witness.
  - Length $n = 4$ QSD $H_{32}$-codes: exact automorphism group of the tetracode (order $3$), exact $13$-class classification matching all $13$ pairs in Table 5, and proof that no length-$4$ QSD $H_{32}$-code is cyclic.
- **Large Magma enumeration tables**: The remaining numerical search counts in Tables 3 and 4 (lengths up to $n = 7$, with up to $76{,}968$ classes per row) and the length-$6$ QSD $H_{23}$ count of $1{,}032$, which the paper obtains via Magma computations, are proved in full structural generality via the double-coset SDR classification and counting formulas (`Theorem 6.1`, `Corollary 6.2`, and `natCard_permClasses_isQSD_H23_len6`, together with the boundary-dimension bijections) rather than expanded by kernel search.

## Section-to-Module Mapping

| Paper section (`arXiv:2502.18069v1`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Sections 2–3 | `Papers/arxiv_2502_18069/Rings.lean` | Non-unital rings `H23`, `H32` of order $6$, Tables 1–2, maximal two-sided ideals `Ja`/`Jb` and semi-locality (`isCoatom_iff`), direct-sum decomposition, $\mathbb{F}_2$/$\mathbb{F}_3$ actions, finite-field linear code APIs |
| Section 4 (definitions) | `Papers/arxiv_2502_18069/Codes.lean` | `H23Code`, `H32Code`, unique direct-sum decomposition $\mathcal{C} = a \mathcal{C}_a \oplus b \mathcal{C}_b$, lattice operations, cardinality formulas, inner-product and Hamming-weight reductions |
| Sections 4–4.1 (Thms 4.1–4.2, 4.4–4.5, 4.7; Cors 4.3, 4.6; Prop 4.8) | `Papers/arxiv_2502_18069/Duality.lean` | Minimum distance (Theorem 4.1), duals & double duals (Theorem 4.2), nice codes (Corollary 4.3), self-orthogonal codes (Theorems 4.4–4.5), QSD codes (Corollary 4.6), self-dual codes (Theorem 4.7), length divisibility ($2 \mid n$ and $4 \mid n$), disjointness $\mathcal{Q} \cap \mathcal{S} = \emptyset$ for $n > 0$ (Proposition 4.8) |
| Sections 4.2–4.3 (Thms 4.9, 4.12; Cors 4.10–4.11, 4.13) | `Papers/arxiv_2502_18069/CyclicAndLCD.lean` | Cyclic codes (Theorem 4.9), duals of cyclic codes (Corollary 4.10), cyclic QSD codes (Corollary 4.11), LCD codes (Theorem 4.12), and cyclic LCD codes (Corollary 4.13) |
| Section 5 (Thms 5.1, 5.2, 5.4; Examples 5.3, 5.5) | `Papers/arxiv_2502_18069/BuildUp.lean` | Build-up constructions for $H_{23}$ (Theorems 5.1–5.2) and $H_{32}$ (Theorem 5.4), plus both worked examples (Examples 5.3 and 5.5; lengths $2 \to 4 \to 6$, $2 \to 5 \to 8$, and $3 \to 6 \to 9$) |
| Section 6 (double-coset SDR & linear-code permutation API) | `Papers/arxiv_2502_18069/Classification.lean` | Double-coset SDRs (`IsDoubleCosetSDR`, `exists_isDoubleCosetSDR`), left permutation action `permActLinear`, `permAut`, equivalence classes `LinearPermClasses`, and representative sets `IsPermRepSet` |
| Section 6–6.1 (Thm 6.1, Cor 6.2, boundary dimensions over $H_{23}$) | `Papers/arxiv_2502_18069/ClassificationH23.lean` | Double-coset SDR classification (Theorem 6.1), disjoint-union classification & counting formulas (Corollary 6.2), and boundary-dimension bijections $(0,n), (0,k_b), (k_a,0), (k_a,n)$ over $H_{23}$ |
| Section 6–6.2 (Thm 6.1, Cor 6.2, boundary dimensions over $H_{32}$) | `Papers/arxiv_2502_18069/ClassificationH32.lean` | Component bijection `equivH23`, double-coset SDR classification (Theorem 6.1), disjoint-union classification & counting formulas (Corollary 6.2), and boundary-dimension bijections $(n,0), (0,k_b), (n,k_b), (k_a,0)$ over $H_{32}$ |
| Sections 6.1–6.2 (finite-field building blocks) | `Papers/arxiv_2502_18069/SmallFieldCodes.lean`, `Papers/arxiv_2502_18069/SmallRREF.lean` | Uniqueness of binary self-dual codes of lengths $2, 4, 6$, $\mathrm{Aut}(\mathrm{binSD4})$ of order $8$, classification of ternary $[2, 1]$ codes, uniqueness and non-cyclicity of the ternary self-dual tetracode of length $4$, and $2 \times 4$ RREF normal form |
| Section 6.1 (explicit $H_{23}$ QSD classifications) | `Papers/arxiv_2502_18069/SmallClassificationsH23.lean` | Length-$2$ QSD $H_{23}$ classification ($3$ classes) with verified cyclicity formalization note counterexample and repair ($2$ cyclic classes), length-$4$ QSD $H_{23}$ classification (all $30$ generator matrices + cyclic witness), length-$6$ binary-part reduction, and non-degenerate $H_{23}$ witnesses |
| Section 6.2 (explicit $H_{32}$ QSD classification) | `Papers/arxiv_2502_18069/SmallClassificationsH32.lean` | Exact $\mathrm{Aut}(\mathrm{tetracode})$ of order $3$, length-$4$ QSD $H_{32}$ classification (all $13$ Table 5 pairs), non-cyclicity of all length-$4$ QSD $H_{32}$-codes, and non-degenerate $H_{32}$ witnesses |
