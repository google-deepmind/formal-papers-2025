# On an Extension of Shlyk's Theorem (`arXiv:2506.02885v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jiangtao Shi, Fanjie Xu, and Na Li, *"On an extension of Shlyk's theorem"* (`arXiv:2506.02885v2`).

## Source & Attribution

- **Title**: *On an extension of Shlyk's theorem*
- **Author(s)**: Jiangtao Shi, Fanjie Xu, Na Li
- **Copyright**: Copyright © 2025 Jiangtao Shi, Fanjie Xu, Na Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.02885 (`arXiv:2506.02885v2`, version `arXiv:2506.02885v2`); arXiv math.GR (2025-06-08)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, and example in `arXiv:2506.02885v2`—including all cited classical and recent prerequisites (Gaschütz 1953, Rédei 1956, Thompson's normal $p$-complement and odd nilpotent maximal subgroup theorems, Shidov 1971, Shlyk 1973, Robinson Theorem 10.4.2, Shi–Zhang–Guo 2012, Li–Shi 2019, and Shi–Xu `arXiv:2408.01249` Theorem 1.3)—is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiom extensions or conditional hypothesis binders.

The two unguarded existential claims in Section 2 (lines 162 and 173–175 of the compiled TeX, which implicitly assume that a finite non-solvable group possesses at least one nilpotent maximal subgroup) are disproved on $A_5 \times Z_7$ and replaced with a sharp two-case proof in `Theorem2.lean`; see [Formalization Notes](#formalization-notes).

## Module Map

All paper declarations live inside `namespace Papers.arxiv_2506_02885`:

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2506_02885.lean](Papers/arxiv_2506_02885/) | Umbrella module re-exporting all submodules below. |
| [Defs.lean](Papers/arxiv_2506_02885/Defs.lean) | The five intersections (`nonNormalMaximalInf`, `nonNilpotentMaximalInf`, `shlykInf`, `sylowNormalizerMaximalInf`, `nonNormalSylowNormalizerInf`), membership/lattice APIs, isomorphism transport, `Characteristic`/`Normal` instances, inclusion chain with `frattini G`, and `not_normal_of_isCoatom_of_sylow_normalizer_le`. |
| [Section1.lean](Papers/arxiv_2506_02885/Section1.lean) | `frattini_eq_sInf_isCoatom`, Gaschütz's theorem (`isNilpotent_nonNormalMaximalInf`, `nonNormalMaximalInf_lt_top`), Rédei's theorem (`isSolvable_of_forall_isCoatom_isNilpotent`), Li–Shi's theorem (`isSolvable_of_forall_isCoatom_not_isNilpotent_normal`), Shlyk's Theorem 1.1 (`isNilpotent_shlykInf`), Shidov's theorem and Frattini equality (`isNilpotent_nonNilpotentMaximalInf`, `nonNilpotentMaximalInf_eq_frattini`), and Shi–Zhang–Guo Lemma 6 (`shlykInf_eq_nonNormalMaximalInf`). |
| [Theorem2.lean](Papers/arxiv_2506_02885/Theorem2.lean) | Unconditional proof of Shi–Xu Theorem 1.3 (`shi_xu_exists_coatom_not_isNilpotent_sylow_normalizer_le`), Section 2 intermediate claims (lines 146–170), two-case sharp repair of lines 162 and 173–175 (`forall_sylow_normal_of_no_isCoatom_isNilpotent`, `exists_sylow_family_le_isCoatom_isNilpotent_of_nonempty`), Theorem 1.2 (`isNilpotent_sylowNormalizerMaximalInf`, `sylowNormalizerMaximalInf_lt_top_and_isNilpotent`), and the nontrivial joint witness on $\mathrm{PGL}_2(\mathbb{F}_7) \times Z_5$. |
| [Theorem3.lean](Papers/arxiv_2506_02885/Theorem3.lean) | Section 3 and Theorem 1.3 (`isNilpotent_nonNormalSylowNormalizerInf`, `nonNormalSylowNormalizerInf_lt_top_and_isNilpotent`), plus explicit evaluations on $\mathrm{Sym}(3)$ and $\mathrm{Sym}(3) \times Z_5$. |
| [Examples.lean](Papers/arxiv_2506_02885/Examples.lean) | Solvable counterexample $D_{12}$ (`DihedralGroup 6`), non-solvable counterexample $A_5 \times Z_7$ (`alternatingGroup (Fin 5) × Multiplicative (ZMod 7)`) including the non-existence of nilpotent maximal subgroups (`sylowNormalizerMaximalInf_ne_bot_and_no_nilpotent_coatom_a5_prod_z7`), and the diagonal maximal subgroup of $A_5 \times A_5$ separating non-normal non-nilpotent maximal subgroups from those containing a Sylow normalizer. |

Reusable finite-group infrastructure proved under standard Lean axioms in `PaperLib/GroupTheory/Finite/` supports these results:
`FocalComplement.lean` (Frobenius normal $p$-complement criterion), `ThompsonSubgroup.lean` ($J(G)$, Thompson replacement, quadratic action obstruction), `ProjectiveGeneralLinear.lean` ($\mathrm{PGL}_2(\mathbb{F}_7)$), `CoprimeComplement.lean` (solvable-quotient coprime complement conjugacy and quotient normalizers), `PCoreCentralizer.lean` ($O_p(G/O_p(G)) = \bot$ and Thompson's $\Omega_1$-centralizer theorem), and `ThompsonComplement.lean` (Thompson's 1964 normal $p$-complement theorem and Robinson's Theorem 10.4.2).

## Formalization Notes

This file records the mathematical discrepancies encountered when formalizing `arXiv:2506.02885v2` (`On_an_extension_of_Shlyk__theorem.tex`), together with a compiling counterexample and sharp repair. Theorem 1.2 itself and Theorem 1.3 are true as stated.

### 1. Unwarranted Existence of Nilpotent Maximal Subgroups in the Proof of Theorem 1.2

- **Source location**: `On_an_extension_of_Shlyk__theorem.tex` (`arXiv:2506.02885v2`), Section 2, Proof of Theorem 1.2, Case (1) (lines 156–162) and lines 172–175.
- **Discrepancy**:
  1. In Case (1) (lines 156–157), the proof assumes $P_i \trianglelefteq G$ and takes *"any nilpotent maximal subgroup $T$ of $G$,"* concluding on line 162 unconditionally that *"every Sylow subgroup of $N$ is contained in some nilpotent maximal subgroup of $G$."*
  2. On lines 173–175, relying on line 162 and conjugacy of nilpotent maximal subgroups, the proof infers that *"there exist some $P_{10}, P_{20}, \dots, P_{s0}$ ... and some nilpotent maximal subgroup $R$ of $G$ such that $P_{i0} \leq R$ for every $1 \leq i \leq s$."*

  However, a finite non-solvable group $G$ with $N = \mathrm{sylowNormalizerMaximalInf}(G) \neq 1$ need not possess any nilpotent maximal subgroups at all, making the universal assertion in line 162 and the existential assertion in lines 173–175 false as written. (Note that the auxiliary conjugacy claim on lines 169–170 holds vacuously when no nilpotent maximal subgroup exists, whereas lines 162 and 173–175 assert unconditional inclusion in and existence of such maximal subgroups.)
- **Compiling counterexample**: Let $G = A_5 \times Z_7$ (`alternatingGroup (Fin 5) × Multiplicative (ZMod 7)`), which is the paper's own Section 1 example (lines 121–122). In `Papers/arxiv_2506_02885/Examples.lean`:
  - `not_isSolvable_alternatingGroup_fin_five_prod_zmod_seven` proves that $G$ is non-solvable;
  - `sylowNormalizerMaximalInf_alternatingGroup_fin_five_prod_zmod_seven` proves that $N = \bot \times \top \cong Z_7$ has order $7$;
  - `no_isNilpotent_isCoatom_alternatingGroup_fin_five` and `no_isNilpotent_isCoatom_alternatingGroup_fin_five_prod_zmod_seven` prove that neither $A_5$ nor $A_5 \times Z_7$ possesses any nilpotent maximal subgroup;
  - `sylowNormalizerMaximalInf_ne_bot_and_no_nilpotent_coatom_a5_prod_z7` combines these to exhibit a finite non-solvable group with nontrivial $N$ of order $7$ whose Sylow $7$-subgroup of order $7$ is not contained in any nilpotent maximal subgroup of $G$.
- **Sharp repair (`Papers/arxiv_2506_02885/Theorem2.lean`)**: Split the conclusion of the proof according to whether $G$ admits a nilpotent maximal subgroup:
  - *Empty nilpotent-coatom case* (`forall_sylow_normal_of_no_isCoatom_isNilpotent`): if $G$ has no nilpotent maximal subgroups, the Section 2 dichotomy (`sylow_inf_sylowNormalizerMaximalInf_normal_or_exists_isCoatom_isNilpotent`) directly forces $P \sqcap N \trianglelefteq G$ for every Sylow subgroup $P$ of $G$, so every Sylow subgroup of $N$ is normal in $N$ and $N$ is nilpotent.
  - *Nonempty nilpotent-coatom case* (`exists_sylow_family_le_isCoatom_isNilpotent_of_nonempty`): if $G$ admits at least one nilpotent maximal subgroup $R$, then every normal $P \sqcap N$ lies in $R$ (`sylow_le_isCoatom_isNilpotent_of_normal`), while every non-normal $P \sqcap N$ lies in some nilpotent maximal subgroup $M$ which is conjugate to $R$ (`exists_conj_eq_of_isCoatom_of_isNilpotent_of_not_isSolvable`), placing a conjugate Sylow $p$-subgroup of $N$ inside $R$ for every prime $p$.

  Theorem 1.2 (`isNilpotent_sylowNormalizerMaximalInf`) combines both cases unconditionally. The group $\mathrm{PGL}_2(\mathbb{F}_7) \times Z_5$ (`sylowNormalizerMaximalInf_pgl2_f7_prod_zmod_five_witness` in `Theorem2.lean`) witnesses the second branch with nontrivial $N \cong Z_5$ and a nilpotent maximal subgroup $S \times Z_5$ ($S \in \mathrm{Syl}_2(\mathrm{PGL}_2(\mathbb{F}_7))$).
