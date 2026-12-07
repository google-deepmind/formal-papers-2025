# Representation Theory of $\mathrm{UT}_3(\mathbb{F}_3)$ and its Applications to Equivariant Decomposition in Neural Architectures

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bich Van Nguyen** and **Nguyen Cao Manh Thang**, *"Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant Decomposition in Neural Architectures"* (`arXiv:2507.08397v1`).

All declarations reside in `namespace Papers.arxiv_2507_08397`, live in `Papers/arxiv_2507_08397/*.lean`, and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Representation Theory of $UT_3(\mathbb{F}_3)$ and its Applications to Equivariant Decomposition in Neural Architectures*
- **Authors**: Bich Van Nguyen (Institute for Artificial Intelligence, University of Engineering and Technology, Vietnam National University, Hanoi, Vietnam) and Nguyen Cao Manh Thang (Department of Fundamental and Applied Sciences, University of Science and Technology of Hanoi, Vietnam)
- **Copyright**: Copyright © 2025 Bich Van Nguyen and Nguyen Cao Manh Thang (retained under the Creative Commons license below)
- **Source**: https://arxiv.org/abs/2507.08397 (`arXiv:2507.08397v1`, submitted 2025-07-11; *Proceedings of AMC2025*, The Asian Mathematical Conference 2025, Chiang Mai University)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2507_08397/*.lean`) and this `README.md` are an AI-generated formalization adapted from `arXiv:2507.08397v1` by translating its mathematical definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

The formalization builds directly on Mathlib and TauCeti representation-theoretic and matrix-group carriers:

- **Unitriangular group**: `TauCeti.upperUnitriangularGroup (Fin 3) (ZMod 3)` (inside `GL (Fin 3) (ZMod 3)` and `Matrix (Fin 3) (Fin 3) (ZMod 3)`), multiplicatively identified with `TauCeti.HeisenbergGroup (ZMod 3)` via `heisenbergMulEquivUt3`.
- **Representations, intertwiners, and induction**: `Representation`, `Subrepresentation`, `Representation.IntertwiningMap`, `Representation.Equiv`, `Representation.coind`, `Representation.ind`, and `Representation.ofLinearCharacter`.
- **Characters and character table**: `Representation.character`, `TauCeti.ClassFunction.characterPairing`, `TauCeti.irreducibleRepresentation`, `TauCeti.irreducibleCharacters`, and `TauCeti.characterTable`.
- **Unitary fiber geometry**: `EuclideanSpace ℂ (Fin (ut3IrrepDim j))` for norm-preserving actions and equivariant norm nonlinearities.

Sections 4.2–4.4 of the paper present standard sequence-to-sequence Transformer decoder equations (positional encoding, scaled dot-product attention, softmax projection, and teacher-forcing cross-entropy loss) as downstream engineering context without group actions or mathematical claims; all representation-theoretic, algebraic, convolutional, and architectural symmetry statements across Sections 2, 3, 4.1, and 4.5 are formalized under standard Lean axioms.

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `RepresentationsAndCharacters.lean` | §§2.1–2.3 | Action invariance, Schur's lemma, Maschke's theorem & matrix block-diagonalization, complex character properties, Hermitian pairing & multiplicities, coinduced right-coset structure, and induced character formulas |
| `FeatureSpaceDecomposition.lean` | §2.4, §3.1 | Planar 2D CNN, group G-CNN, and steerable S-CNN convolutions & equivariance, Maschke isotypic grouping (`directSumPow`), and steerable feature-space decomposition $\mathcal{F}_V \simeq \bigoplus_i \mathcal{F}_{V_i}^{\oplus m_i}$ |
| `FilterPartition.lean` | §3.1 | Schur block-Kronecker partition $Q_{\mathrm{out}}^{-1} \psi(g) Q_{\mathrm{in}}$ of equivariant filters (`A^{(i)}(g) ⊗ I_{d_i}`), self-representation and multiplicity-one specializations, and exact filter parameter dimensions |
| `NestedSubrepresentations.lean` | §3.2 | Preservation of nested chains of $G$-invariant subspaces $0 = V_0 \le \cdots \le V_r$ under $G$-equivariant feature maps $\Psi : \mathcal{F}_V \to \mathcal{F}_W$, Galois adjunction for `convImageSubrep`, and proof-step counterexamples |
| `UnitriangularStructure.lean` | §3.3.1, §3.3.3 | Parameterization $g(a, b, c)$, Heisenberg isomorphism, order $27$, center, commutator subgroup $[G, G] = Z(G)$, nilpotency of exact class $2$, universal abelianization homomorphism isomorphism, $G^{\mathrm{ab}} \simeq \mathbb{F}_3^2$, and index-$3$ normal subgroup $H$ |
| `ConjugacyClasses.lean` | §3.3.2 | Coordinate conjugacy criterion, explicit finite sets and sizes of the $11$ conjugacy classes $C_1, \dots, C_{11}$, `Fin 11 ≃ ConjClasses G`, and count of $11$ complex irreducible characters |
| `IrreducibleRepresentations.lean` | §3.3.3 | Primitive cube root $\omega = e^{2\pi i / 3}$, classification of the nine 1D irreps $\rho_{r, s}$, central characters $\psi_k$, extensions $\tau_k$ to $H$, and 3D coinduced (`ut3InducedRep`) and monomial matrix (`ut3ThreeDimRep`, `ut3ThreeDimMatrix`) representations $\rho_1, \rho_2$ |
| `CharacterTable.lean` | §3.3.4 | Character-norm irreducibility and inequivalence of $\rho_1, \rho_2$, complete $11$-irrep family `ut3Irrep`, uniqueness up to isomorphism (`existsUnique_ut3Irrep_equiv`), and explicit $11 \times 11$ character table matching `TauCeti.characterTable` |
| `IrrepArchitecture.lean` | §4.1 | Irrep-wise $\mathrm{UT}_3(\mathbb{F}_3)$ G-CNN filters & convolution equivariance, concatenated channel dimension $\sum_{i < 9} C_i + 3 C_9 + 3 C_{10}$, unitarity on `EuclideanSpace`, equivariance of norm nonlinearities, and joint 5D intended-domain witness |
| `ConcreteExample.lean` | §4.5 | Scalar group convolution of $f \equiv 1$ against $\chi_{\rho_{(1,0)}}$ ($0$), $\chi_{\mathrm{triv}}$ ($27$), and 3D characters ($0$), and orthogonal idempotent isotypic projections resolving the identity on `leftTranslationRep` |

## Source-to-Lean Correspondence

| Source Item (`Paper-AMC2025-nbvan-v6.tex`) | Lean Declaration(s) (`Papers.arxiv_2507_08397`) |
| :--- | :--- |
| §2.1 Definition 2.1 (Group actions, `Paper-AMC2025-nbvan-v6.tex:L137-L148`) | `MulAction`, `IsActionInvariant`, `isActionInvariant_iff`, `planarShift` |
| §2.1 Definition 2.2 (Invariant & equivariant maps, `Paper-AMC2025-nbvan-v6.tex:L149-L156`) | `IsActionInvariant`, `isActionInvariant_iff`, `MulActionHom`, `planarChannelConv_planarShift` |
| §2.1 Definition 2.3 & Remark 2.4 (Representations & degree, `Paper-AMC2025-nbvan-v6.tex:L159-L169`) | `Representation`, `character_one_complex`, `leftTranslationRep`, `steerableFeatureRep` |
| §2.1 Definition 2.5 ($G$-linear intertwiners & isomorphism, `Paper-AMC2025-nbvan-v6.tex:L170-L178`) | `Representation.IntertwiningMap`, `Representation.Equiv`, `intertwiningMap_eq_zero_of_isEmpty_equiv`, `intertwiningMapDirectSumPowEquivMatrix` |
| §2.1 Lemma 2.6 (Schur's Lemma, `Paper-AMC2025-nbvan-v6.tex:L179-L186`) | `intertwiningMap_eq_zero_of_isEmpty_equiv`, `exists_eq_smul_id_of_isIrreducible` |
| §2.1 Definition 2.7 (Subrepresentations & irreducibility, `Paper-AMC2025-nbvan-v6.tex:L188-L195`) | `Subrepresentation`, `Representation.IsIrreducible`, `featureSubrep`, `convImageSubrep`, `isIrreducible_iff_hermitianCharPairing_self_eq_one` |
| §2.1 Definition 2.8 (Direct sum of representations, `Paper-AMC2025-nbvan-v6.tex:L196-L206`) | `directSumPow`, `character_prod_apply`, `character_pi`, `character_directSumPow` |
| §2.1 Definition 2.9 (Semisimplicity & block-diagonalization, `Paper-AMC2025-nbvan-v6.tex:L207-L222`) | `exists_equiv_pi_irreducible`, `exists_invertible_matrix_blockDiagonal` |
| §2.1 Theorem 2.10 (Maschke's Theorem, `Paper-AMC2025-nbvan-v6.tex:L224-L226`) | `isSemisimpleRepresentation_of_charZero`, `exists_equiv_pi_irreducible`, `exists_invertible_matrix_blockDiagonal` |
| §2.2 Definition 2.11 (Characters & irreducible characters, `Paper-AMC2025-nbvan-v6.tex:L228-L232`) | `Representation.character`, `TauCeti.irreducibleCharacters`, `character_one_complex`, `character_conj_complex` |
| §2.2 Proposition 2.12 & eq. (2.3) (Character properties, `Paper-AMC2025-nbvan-v6.tex:L235-L250`) | `character_one_complex`, `character_inv_complex`, `character_conj_complex`, `character_prod_apply`, `character_pi`, `character_directSumPow` |
| §2.2 Definition 2.13 (Hermitian character scalar product, `Paper-AMC2025-nbvan-v6.tex:L251-L256`) | `hermitianCharPairing`, `hermitianCharPairing_def`, `hermitianCharPairing_character_eq_characterPairing` |
| §2.2 Theorem 2.14 (Character orthonormality, `Paper-AMC2025-nbvan-v6.tex:L258-L262`) | `hermitianCharPairing_character_eq_zero_of_isEmpty_equiv`, `isIrreducible_iff_hermitianCharPairing_self_eq_one` |
| §2.2 Theorem 2.15 (Multiplicity formula, `Paper-AMC2025-nbvan-v6.tex:L275-L277`) | `hermitianCharPairing_directSumPow_eq_multiplicity` |
| §2.2 Definition 2.16 (Conjugacy & conjugacy classes, `Paper-AMC2025-nbvan-v6.tex:L284-L286`) | `IsConj`, `ConjClasses`, `isConj_ut3_zmod3_iff`, `ut3ConjClassesEquiv` |
| §2.2 Theorem 2.17 (Irreducible count = conjugacy class count, `Paper-AMC2025-nbvan-v6.tex:L291-L293`) | `card_irreducibleCharacters_complex_eq_card_conjClasses`, `card_irreducibleCharacters_ut3_zmod3` |
| §2.3 Definition 2.18 & Remark 2.19 (Induced representation & coset dimension, `Paper-AMC2025-nbvan-v6.tex:L296-L307`) | `Representation.coind`, `coindVEquivRightCosetFun`, `instFiniteDimensionalCoindV`, `finrank_coindV` |
| §2.3 Theorem 2.20 (Induced character formula, `Paper-AMC2025-nbvan-v6.tex:L309-L314`) | `character_coind_eq_sum_quotient`, `character_coind_eq_sum_transversal`, `character_coind_eq_card_inv_mul_sum`, `character_coind_one_ne_sum_of_one_lt_card` |
| §2.4.1 Planar 2D CNN shift equivariance (`Paper-AMC2025-nbvan-v6.tex:L319-L331`) | `planarShift`, `planarChannelConv`, `planarChannelConv_planarShift` |
| §2.4.2 Propositions 2.21 & 2.22 (Group G-CNN convolution equivariance, `Paper-AMC2025-nbvan-v6.tex:L352-L363`) | `leftTranslationRep`, `groupChannelConv`, `groupChannelConv_leftTranslationRep` |
| §2.4.3 Definition 2.23 & Remark 2.24 (Steerable equivariant filter, `Paper-AMC2025-nbvan-v6.tex:L394-L413`) | `IsEquivariantFilter`, `isEquivariantFilter_iff_conj_inv`, `equivariantFilterSubmodule` |
| §2.4.3 Proposition 2.25 (Steerable S-CNN convolution equivariance, `Paper-AMC2025-nbvan-v6.tex:L418-L424`) | `steerableFeatureRep`, `steerableConv`, `steerableConv_steerableFeatureRep`, `steerableConvIntertwiner` |
| §3.1 eq. (3.1) & Theorem 3.1 (Feature-space decomposition, `Paper-AMC2025-nbvan-v6.tex:L446-L472`) | `exists_equiv_directSumPow_irreducibleRepresentation`, `existsUnique_equiv_directSumPow_irreducibleRepresentation`, `steerableFeatureRepDirectSumPowEquiv`, `exists_steerableFeatureRep_directSumPow_pos`, `exists_steerableFeatureRep_directSumPow_irreducibleRepresentation` |
| §3.1 Theorem 3.2 & Remark 3.3 (Kronecker filter partition & parameter counts, `Paper-AMC2025-nbvan-v6.tex:L473-L558`) | `intertwiningMapDirectSumPowEquivMatrix`, `exists_invertible_matrices_kronecker_filter_partition`, `exists_invertible_matrix_self_kronecker_filter_partition`, `kronecker_fin_one_eq_smul_one`, `finrank_equivariantFilterSubmodule_complex`, `finrank_unconstrainedFilterSpace_complex` |
| §3.2 Theorem 3.4 (Nested $G$-invariant subspace preservation, `Paper-AMC2025-nbvan-v6.tex:L560-L574`) | `featureSubrep`, `convImageSubrep`, `convImageSubrep_le_iff`, `exists_nested_subrepresentation_chain` |
| §3.3.1 Proposition 3.5 ($[G, G] = Z(G)$ & class-$2$ nilpotency, `Paper-AMC2025-nbvan-v6.tex:L593-L629`) | `ut3Matrix`, `ut3`, `heisenbergMulEquivUt3`, `card_ut3_zmod3`, `commutator_ut3_zmod3_eq_center`, `isNilpotent_ut3_zmod3`, `nilpotencyClass_ut3_zmod3` |
| §3.3.2 Conjugacy classes $C_1, \dots, C_{11}$ (`Paper-AMC2025-nbvan-v6.tex:L641-L684`) | `isConj_ut3_zmod3_iff`, `ut3ClassRep`, `ut3ConjClassFinset`, `coe_ut3ConjClassFinset_eq_carrier`, `card_ut3ConjClassFinset_of_lt_three`, `card_ut3ConjClassFinset_of_three_le`, `ut3ConjClassesEquiv`, `card_conjClasses_ut3_zmod3`, `card_irreducibleCharacters_ut3_zmod3` |
| §3.3.3(a) Definition 3.6 (Abelianization $G^{\mathrm{ab}} = G/[G, G]$, `Paper-AMC2025-nbvan-v6.tex:L690-L695`) | `Group.Abelianization`, `abelianizationUt3MulEquiv`, `abelianizationHomCommGroupMulEquiv` |
| §3.3.3(a) Theorem 3.7 ($\mathrm{Hom}(G, \mathbb{C}^\times) \simeq \mathrm{Hom}(G^{\mathrm{ab}}, \mathbb{C}^\times)$, `Paper-AMC2025-nbvan-v6.tex:L698-L704`) | `abelianizationHomCommGroupMulEquiv`, `abelianizationHomComplexUnitsMulEquiv` |
| §3.3.3(a) Proposition 3.8 ($G^{\mathrm{ab}} \simeq \mathbb{F}_3^2$ & nine 1D irreps $\rho_{r, s}$, `Paper-AMC2025-nbvan-v6.tex:L727-L789`) | `abelianizationUt3MulEquiv`, `cubeRootOmega`, `ut3LinearCharEquiv`, `ut3OneDimRep`, `character_ut3OneDimRep_ut3`, `isEmpty_equiv_ut3OneDimRep_of_ne` |
| §3.3.3(b) Proposition 3.9 (Index-$3$ subgroup $H$ & 3D irreps $\rho_1, \rho_2$, `Paper-AMC2025-nbvan-v6.tex:L813-L868`) | `ut3SubgroupH`, `index_ut3SubgroupH`, `rightRel_ut3SubgroupH_iff`, `ut3RightCosetEquiv`, `ut3CenterChar`, `ut3SubgroupHChar`, `ut3InducedRep`, `ut3InducedRep_apply_ut3`, `ut3ThreeDimRep`, `ut3InducedEquivThreeDim`, `ut3ThreeDimMatrix`, `character_ut3InducedRep_ut3` |
| §3.3.4 Table 1 & Proposition 3.10 (Irreducibility, inequivalence, & character table, `Paper-AMC2025-nbvan-v6.tex:L874-L921`) | `hermitianCharPairing_ut3InducedRep_self`, `isIrreducible_ut3InducedRep_one`, `isIrreducible_ut3InducedRep_two`, `isEmpty_equiv_ut3InducedRep_one_two`, `ut3Irrep`, `existsUnique_ut3Irrep_equiv`, `ut3CharacterTable`, `exists_equiv_ut3CharacterTable_eq_characterTable` |
| §4.1 Irrep-wise G-CNN & norm nonlinearity (`Paper-AMC2025-nbvan-v6.tex:L930-L967`) | `ut3IrrepFilter`, `ut3IrrepWiseConv`, `ut3IrrepWiseConv_steerableFeatureRep`, `finrank_ut3IrrepFeatureSpace`, `ut3IrrepEuclidean`, `norm_ut3IrrepEuclidean`, `normNonlinearity_ut3IrrepEuclidean`, `normNonlinearityFeatureMap_steerableFeatureRep` |
| §4.5 Concrete convolution & isotypic projections (`Paper-AMC2025-nbvan-v6.tex:L1001-L1063`) | `ut3ConstFeature`, `ut3ScalarConv`, `character_ut3OneDimRep_one_zero_ut3_coord_invariant`, `ut3ScalarConv_const_oneDimChar_one_zero_at_one`, `ut3ScalarConv_const_trivialChar_at_one`, `ut3ScalarConv_const_eq_card_mul_hermitianCharPairing`, `ut3IsotypicProj`, `ut3IsotypicProj_comp_eq_ite`, `sum_ut3IsotypicProj_eq_id` |

## Formalization Notes

### Whole-Group Induced Character Normalization (Theorem 2.20, `Paper-AMC2025-nbvan-v6.tex:L309-L314`)

In Theorem 2.20 (`Paper-AMC2025-nbvan-v6.tex:L309-L314` of `arXiv:2507.08397v1`), the transversal formula $\chi_{\mathrm{Ind}_H^G(\theta)}(u) = \sum_{r \in R,\, r^{-1} u r \in H} \chi_\theta(r^{-1} u r)$ holds as stated (`Papers.arxiv_2507_08397.character_coind_eq_sum_quotient` and `Papers.arxiv_2507_08397.character_coind_eq_sum_transversal`), whereas the second equality $\sum_{s \in G;\, s^{-1} u s \in H} \chi_\theta(s^{-1} u s)$ omits the subgroup-order normalization factor $|H|^{-1}$ when reindexing from left coset representatives $r \in R$ to all group elements $s \in G$. Because each coset $r H$ contributes $|H|$ elements with identical character value $\chi_\theta(h^{-1} (r^{-1} u r) h) = \chi_\theta(r^{-1} u r)$, the exact whole-group formula carries $(|H| : \mathbb{C})^{-1}$ (`Papers.arxiv_2507_08397.character_coind_eq_card_inv_mul_sum`). Whenever $|H| > 1$ and $\dim W > 0$, the unnormalized sum at $u = 1$ equals $|G| \dim W \neq [G : H] \dim W$ (`Papers.arxiv_2507_08397.character_coind_one_ne_sum_of_one_lt_card`, instantiated on $S_3$ in `Papers.arxiv_2507_08397.character_coind_ne_unnormalized_sum_perm_fin_three` and on $\rho_1 = \mathrm{Ind}_H^G(\tau_1)$ of $\mathrm{UT}_3(\mathbb{F}_3)$ in `Papers.arxiv_2507_08397.character_ut3InducedRep_one_ne_unnormalized_sum`, where $\chi_{\rho_1}(I_3) = 3$ while the unnormalized sum is $27$).

### Chain Length, Span, and Top-Term Construction in Theorem 3.4 (`Paper-AMC2025-nbvan-v6.tex:L560-L590`)

In Theorem 3.4 (`Paper-AMC2025-nbvan-v6.tex:L560-L574`), the chain notation $0 = V_0 \subset V_1 \subset \cdots \subset V_r = V$ implicitly requires $r \ge 1$ (`hr : 1 ≤ r` in `Papers.arxiv_2507_08397.exists_nested_subrepresentation_chain`), because when $r = 0$ the endpoints $0 = W_0$ and $W_r = W$ coincide and force $W = 0$ (`Papers.arxiv_2507_08397.not_exists_nested_subrepresentation_chain_zero`). Moreover, $\subset$ denotes non-strict inclusion $\subseteq$ (`Monotone`), since for non-surjective $\Psi$ (e.g., $\Psi = 0$) no strictly increasing chain exists in $W$ when $r > \dim W$. Theorem 3.4 holds in full generality for every chain length $r \ge 1$ without restricting $\Psi$ (`Papers.arxiv_2507_08397.exists_nested_subrepresentation_chain`). In the proof sketch at `Paper-AMC2025-nbvan-v6.tex:L583`, the raw evaluation set $W_i := \{(\Psi f)(h) \mid f \in \mathcal{F}_{V_i},\, h \in G\}$ is closed under scalar multiplication and the $G$-action, but need not be closed under vector addition as $h$ varies over $G$ (`Papers.arxiv_2507_08397.exists_intertwiningMap_rawEvalSet_not_add_closed`), and at the top index $i = r$ need not equal $W$ when $\Psi$ is non-surjective (`Papers.arxiv_2507_08397.convImageSubrep_zero_top_ne_top`, whereas `Papers.arxiv_2507_08397.convImageSubrep_top_of_surjective` confirms equality when $\Psi$ is surjective). Defining $W_i$ for $0 \le i < r$ via the $k$-linear span `convImageSubrep Ψ (V_chain i)` and setting $W_r := W$ directly establishes Theorem 3.4 without extra hypotheses on $\Psi$.

### Upper-Unitriangular Coordinate Convention in Section 4.5 (`Paper-AMC2025-nbvan-v6.tex:L1007`)

Section 3.3.1 (`Paper-AMC2025-nbvan-v6.tex:L596`) defines $g(a, b, c)$ with $(0, 1)$-entry $a$, $(0, 2)$-entry $b$, and $(1, 2)$-entry $c$, whereas Section 4.5 (`Paper-AMC2025-nbvan-v6.tex:L1007`) displays $b$ and $c$ transposed. Throughout the Lean formalization, `ut3 a b c` uniformly follows the Section 3.3.1 matrix parameterization; because the $(0, 1)$-coordinate $a$ is identical under both conventions (`Papers.arxiv_2507_08397.character_ut3OneDimRep_one_zero_ut3_coord_invariant`), the character $\chi_{\rho_{(1, 0)}}(g) = \exp(2\pi i a / 3)$ and all group-convolution sums in Section 4.5 (`ConcreteExample.lean`) are unaffected.
