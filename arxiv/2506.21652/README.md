# Pronormal $L$-subgroups of an $L$-group (`arXiv:2506.21652`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Iffat Jahan and Ananya Manas, *Pronormal $L$-subgroups of an $L$-group*,
conducted in Lean 4 (`v4.36.0`) and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Pronormal L-subgroups of an L-group*
- **Author(s)**: Iffat Jahan, Ananya Manas
- **Copyright**: Copyright © 2025 Iffat Jahan, Ananya Manas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21652 (`arXiv:2506.21652v1`, submitted `2025-06-26`, `math.GR`); Journal DOI: https://doi.org/10.5391/IJFIS.2024.24.1.61
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (Apache-2.0) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Complete compiled coverage**: Covers every definition, remark, lemma, theorem, corollary, and concrete example across Sections 2–4 of `Pronormal_L-subgroups_of_an_L-group.tex` (Sections 5–6 contain only prose conclusions and acknowledgements).
- **Natural lattice generality**: While Section 2 of the preprint assumes $L$ is a complete and completely distributive lattice (`CompletelyDistribLattice L`), the underlying $L$-group theory is developed in the concrete leaf modules `PaperLib.GroupTheory.LatticeSubgroup.{Basic,ClassicalPronormal,Normalizer,Nilpotent,Pronormal}` over arbitrary complete lattices (`CompleteLattice L`) and frames (`Order.Frame L`). Because every `CompletelyDistribLattice L` is an `Order.Frame L`, every theorem in Sections 2–4 holds verbatim under Section 2's standing hypothesis as well as in this wider generality.
- **Explicit nontriviality on characteristic equivalence**: The characteristic subgroup equivalence (`ofSubgroup_isPronormalIn_iff`) makes explicit `[Nontrivial L]` (`⊥ ≠ ⊤`), reflecting the paper's convention distinguishing $0$ and $1$ in $L$.
- **Diagram note**: The external image `lattice4.png` referenced in Example 1 is omitted from the staged arXiv source tarball, but the lattice order $l < f < \{a, b, c\} < d < u$ is uniquely determined by the subgroup and conjugate formulas in Example 1.

## Formalization Notes

Two mathematical discrepancies in `Pronormal_L-subgroups_of_an_L-group.tex` (`arXiv:2506.21652v1`, submitted `2025-06-26`, DOI `10.5391/IJFIS.2024.24.1.61`) are documented below with compiling standard-Lean-axioms counterexamples on genuine carriers and sharp repaired statements.

### 1. One-Sided Conjugate Formula for the Normalizer (Theorem 4.5, lines 490–493)

- **Source location**: Section 4, Theorem 4.5 (`Pronormal_L-subgroups_of_an_L-group.tex:490–493`, citing Jahan–Manas 2022), and its invocations in the proofs of Theorem 4.6 (`Pronormal_L-subgroups_of_an_L-group.tex:513`) and Theorem 4.10 (`Pronormal_L-subgroups_of_an_L-group.tex:613`).
- **Discrepancy**: Theorem 4.5 states that for an arbitrary group $G$ and $\eta \in L(\mu)$, the coset normalizer $N(\eta)$ (defined via $a_x \circ \eta = \eta \circ a_x$ in Definition 4.4, lines 481–486) is given by the one-sided conjugate union $N(\eta) = \bigcup \{ a_z \in \mu \mid \eta^{a_z} \subseteq \eta \}$. On infinite groups containing elements of infinite order, conjugating a subgroup $H \le G$ by $z$ can map $H$ strictly inside itself ($z H z^{-1} \subsetneq H$) while $z^{-1} H z \nsubseteq H$. Consequently, the one-sided candidate `oneSidedNormalizerCand η μ` can take a larger value at $z$ than at $z^{-1}$, failing to be an $L$-subgroup of $G$ and differing strictly from the true coset normalizer `LSubgroup.normalizer η μ`.
- **Lean counterexample**: `Papers.arxiv_2506_21652.def_norm_counterexample` (`Papers/arxiv_2506_21652/Pronormal.lean`) takes $G = \mathrm{Equiv.Perm}\,\mathbb{Z}$, any nontrivial frame $L$ (in particular any nontrivial completely distributive lattice such as `Bool` or `unitInterval`), $\mu = \top = 1_G$, and $\eta = 1_H$ where `H = permIntFixNonpos = {σ ∈ Equiv.Perm ℤ | ∀ n ≤ 0, σ n = n}`. It proves: (1) `η.IsProperIn μ`; (2) `¬ IsLSubgroup (oneSidedNormalizerCand η μ)`, since for the shift `intShift : n ↦ n + 1` we have `oneSidedNormalizerCand η μ intShift⁻¹ = ⊤` whereas `oneSidedNormalizerCand η μ intShift = ⊥`; and (3) `oneSidedNormalizerCand η μ ≠ (LSubgroup.normalizer η μ : Equiv.Perm ℤ → L)`.
- **Repaired statements and downstream impact**:
  - **General groups over any frame** (`Papers.arxiv_2506_21652.def_norm_symm`, `Papers.arxiv_2506_21652.def_norm_symm_point`): `(LSubgroup.normalizer η μ) x = ⨆ a ∈ {a : L | a ≤ μ x ∧ η.conjPt a x ≤ η ∧ η.conjPt a x⁻¹ ≤ η}, a`.
  - **Torsion and finite groups** (`Papers.arxiv_2506_21652.def_norm_of_isOfFinOrder`, `Papers.arxiv_2506_21652.def_norm_of_finite`): the original one-sided formula `oneSidedNormalizerCand η μ` equals `LSubgroup.normalizer η μ` whenever every element of $G$ has finite order (and in particular whenever $G$ is finite).
  - **Downstream theorems**: Both downstream theorems (`prn_norm` and `max_prn`, corresponding to Theorems 4.6 and 4.10) remain true unconditionally over any frame; `prn_norm` is proved via direct coset commutation from $\eta^{a_x} = \eta^{b_y}$, and `max_prn` is proved using Heyting implication in `Order.Frame`.

### 2. Non-Distributivity of the Lattice in Example 1 (lines 270–330)

- **Source location**: Section 2 standing assumption (`Pronormal_L-subgroups_of_an_L-group.tex:79`), Example 1 (`Pronormal_L-subgroups_of_an_L-group.tex:270–330`), and Example 2 (`Pronormal_L-subgroups_of_an_L-group.tex:464–466`).
- **Discrepancy**: Section 2 assumes throughout that $L$ is a complete and completely distributive lattice. Example 1 introduces a 7-element lattice $M = \{l, f, a, b, c, d, u\}$ and defines $\mu, \eta : S_4 \to M$ taking values $a$ on $D_4^1 \setminus V_4$, $b$ on $D_4^2 \setminus V_4$, $c$ on $D_4^3 \setminus V_4$, and $f$ outside $\bigcup_{i=1}^3 D_4^i$, with $\eta_a = D_4^1 \subsetneq S_4 = \eta_f$ and $(\eta \cup \eta^{d_{(123)}})(x) = d$ on $(\bigcup_{i=1}^3 D_4^i) \setminus \{e\}$. Because $(24) \in D_4^1 \setminus V_4$ and $(12) \in D_4^2 \setminus V_4$ multiply to $(124) \notin \bigcup_{i=1}^3 D_4^i$ (and similarly for the other pairs), $\eta \in L(S_4)$ forces $a \wedge b \le f$, $a \wedge c \le f$, and $b \wedge c \le f$, while the join calculation forces $a \vee b = b \vee c = a \vee c = d$. No distributive lattice satisfies these diamond relations without collapsing $a, b, c \le f$, contradicting $\eta_a = D_4^1 \subsetneq S_4$; rather, $M$ has order $l < f < \{a, b, c\} < d < u$, containing the 5-element diamond $M_3 = \{f, a, b, c, d\}$, so $M$ is modular and non-distributive.
- **Lean counterexamples**: In `Papers/arxiv_2506_21652/Examples.lean`, `Papers.arxiv_2506_21652.SevenLattice` carries `CompleteLattice` and `IsModularLattice` instances (`isModularLattice_sevenLattice`), while `sevenLattice_not_distrib` and `not_isDistribLattice_sevenLattice` prove that `SevenLattice` is not distributive; moreover, `Papers.arxiv_2506_21652.no_distrib_sevenLattice_example1` proves that in any `[DistribLattice L']`, elements `f', a', b', c', d'` satisfying `a' ⊔ b' = d'`, `b' ⊔ c' = d'`, `a' ⊔ c' = d'`, `a' ⊓ b' ≤ f'`, `a' ⊓ c' ≤ f'`, and `b' ⊓ c' ≤ f'` necessarily satisfy `a' ≤ f' ∧ b' ≤ f' ∧ c' ≤ f'`.
- **Formalization and completely distributive witnesses**: All calculations and claims of Example 1 and Example 2 are proved verbatim over `CompleteLattice SevenLattice` (`example1Mu`, `example1Eta`, `example1Eta_conj_c012`, `example1Eta_sup_conj_c012`, `example1Eta_u_swap`, `example1Eta_isPronormalIn_mu`, `example1Eta_not_isNormalIn_mu`). To complement Example 1 under Section 2's standing `CompletelyDistribLattice` assumption, `Papers/arxiv_2506_21652/Examples.lean` also proves four-valued non-abelian witnesses over `unitInterval`, `Bool`, and `Fin 4` (`unit_pronormal_joint_witness`, `unit_nilpotent_joint_witness`, `bool_maximal_witness`, `fin4_level_witness`).

### 3. Explicit Nontriviality in Characteristic Subgroup Equivalence (Theorem 3.4, lines 246–248)

- **Source location**: Section 3, Theorem 3.4 (`Pronormal_L-subgroups_of_an_L-group.tex:246–248`, proof at lines 260–261).
- **Explicit hypothesis**: Theorem 3.4 states that for $H \le K \le G$, the characteristic $L$-subgroup $1_H$ is pronormal in $1_K$ if and only if $H$ is pronormal in $K$. The paper's backward implication relies on $1 > 0$ in $L$ (lines 260–261). Over a trivial lattice (`0 = 1`), $1_S = \top$ for every $S \le G$, making $1_H$ trivially pronormal in $1_K$ even when $H$ is not pronormal in $K$.
- **Lean formalization**: `Papers.arxiv_2506_21652.ofSubgroup_isPronormalIn_iff` makes this implicit convention explicit via `[Nontrivial L]` (`⊥ ≠ ⊤`), while `Papers.arxiv_2506_21652.ofSubgroup_isPronormalIn` (forward direction) holds over any `CompleteLattice L` without nontriviality, and `Papers.arxiv_2506_21652.ofSubgroup_isPronormalIn_of_subsingleton` certifies sharpness of `[Nontrivial L]` over any `[Subsingleton L]`.

### 4. Natural Lattice Generality and Ambient-Containment Formulations

- **Lattice generality**: Section 2 (`Pronormal_L-subgroups_of_an_L-group.tex:79`) assumes `L` is complete and completely distributive (`CompletelyDistribLattice L`). Sections 2–4 and the underlying `PaperLib.GroupTheory.LatticeSubgroup.*` modules are stated over `CompleteLattice L` or `Order.Frame L` wherever full complete distributivity is unused; every theorem specializes directly to `CompletelyDistribLattice L`.
- **Ambient containments**: Where source statements include unused ambient inclusions or regularity assumptions (Theorem 3.2, Lemmas 3.5–3.6, 4.7, 4.13, 4.20), the primary declarations state the sharp minimal hypotheses and are paired with the corresponding ambient-containment variants (`hom_conj_mem`, `hom_lev_subgroup`, `conj_prod_of_comm`, `conj_prod_normal`, `chain_nc_of_normal_chain`).

## Section-to-Module Mapping

| Source Section / Content | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Reusable $L$-group & pronormality library | `PaperLib.GroupTheory.LatticeSubgroup.{Basic,ClassicalPronormal,Normalizer,Nilpotent,Pronormal}` | `LSubset.*`, `IsLSubgroup`, `LSubgroup.*`, `Subgroup.conj`, `Subgroup.IsPronormalIn`, `LSubgroup.IsPronormalIn`, `LSubgroup.IsMaximalIn`, `LSubgroup.IsNilpotent`, `LSubgroup.IsSubnormalIn` |
| Section 2: Preliminaries (lines 76–215) | `Papers/arxiv_2506_21652/Preliminaries.lean` | `level_subset_of_le`, `setProd_assoc`, `apply_le_one`, `tip_eq_apply_one`, `lev_gp`, `isLSubgroup_sInf`, `isLSubgroup_iInf`, `isLSubgroup_iff_le_ofSubgroup_top`, `isProperIn_iff_tip_ne_tail`, `lev_sgp`, `sInf_isNormalIn`, `iInf_isNormalIn`, `lev_norsgp`, `lev_norsgp_nonempty_level`, `gen_form`, `gen_sup` |
| Section 3: Pronormal $L$-subgroups (lines 216–267, 332–416) | `Papers/arxiv_2506_21652/Pronormal.lean` | `lvl_conj`, `ofSubgroup_isPronormalIn`, `ofSubgroup_isPronormalIn_iff`, `ofSubgroup_isPronormalIn_of_subsingleton`, `hom_conj`, `hom_conj_mem`, `hom_lev`, `hom_lev_subgroup`, `hom_prn`, `lev_prn` |
| Section 4: Normality, normalizers, maximality, subnormality, nilpotency (lines 418–759) | `Papers/arxiv_2506_21652/Pronormal.lean` | `nor_conj`, `nor_conj_eq_of_tip_eq`, `nor_prn`, `defn_norm1_isNormalIn`, `defn_norm1_largest`, `isNormalIn_iff_normalizer_eq`, `oneSidedNormalizerCand`, `def_norm_counterexample`, `def_norm_symm`, `def_norm_symm_point`, `def_norm_of_isOfFinOrder`, `def_norm_of_finite`, `prn_norm`, `conj_prod`, `conj_prod_of_comm`, `conj_prod_normal`, `prn_setp`, `max_prn`, `con_nc`, `prn_subgp`, `subprn`, `subnormal`, `chain_nc`, `chain_nc_of_normal_chain`, `nil_subnormal`, `nil_norprn` |
| Example 1 & Example 2 (lines 270–330, 464–466) and completely distributive witnesses | `Papers/arxiv_2506_21652/Examples.lean` | `SevenLattice`, `isModularLattice_sevenLattice`, `sevenLattice_not_distrib`, `not_isDistribLattice_sevenLattice`, `no_distrib_sevenLattice_example1`, `d4One`, `d4Two`, `d4Three`, `kleinFour`, `example1Mu`, `example1Eta`, `example1Eta_isPronormalIn_mu`, `example1Eta_not_isNormalIn_mu`, `unit_pronormal_joint_witness`, `unit_nilpotent_joint_witness`, `bool_maximal_witness`, `fin4_level_witness` |
