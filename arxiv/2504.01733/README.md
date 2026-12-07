# Epistemic Skills: Reasoning about Knowledge and Oblivion (`arXiv:2504.01733`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Epistemic Skills: Reasoning about Knowledge and Oblivion* by
Xiaolong Liang and Yì N. Wáng (`arXiv:2504.01733`), proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Epistemic Skills: Reasoning about Knowledge and Oblivion*
- **Author(s)**: Xiaolong Liang, Yì N. Wáng
- **Copyright**: Copyright © 2026 Xiaolong Liang, Yì N. Wáng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.01733 (`arXiv:2504.01733`); DOI: https://doi.org/10.46298/lmcs-22(2:21)2026; Logical Methods in Computer Science, Volume 22, Issue 2 (May 25, 2026) lmcs:15460
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Map

All declarations live in `namespace Papers.arxiv_2504_01733` and are publicly exported via
`Papers/arxiv_2504_01733.lean`. Complexity classes (`P`, `PSPACE`, `EXP`, `PolyTimeReducible`,
`PSPACEComplete`, `PolyTimeComplete`, `ComputableInPolyTime`) are imported directly from
`CslibFrontier.Computability.Complexity.*` and `CslibFrontier.Computability.Machines.Turing.*`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Section 2: Weighted models, `L`–`L_CDEFU` and update/quantifier languages | `WeightedModel`, `Formula`, `LangMask`, `Models`, `Satisfiable` | `Syntax.lean` |
| Section 2.6: Proposition 2.4 (`prop:de-re-de-dicto`, de dicto, implicit/explicit de re knowledge) | `prop_deDicto`, `prop_implicitDeRe`, `prop_explicitDeRe`, `prop_explicitDeRe_counterexample_eq` | `DeReAndExamples.lean` |
| Section 2.5: Lattice models & weighted-model embedding | `LatticeModel`, `latticeModels_toLatticeModel_iff` | `DeReAndExamples.lean` |
| Section 2.4 / Figure 1: Separation of de dicto and de re knowledge | `fig1_not_deDicto_p4`, `fig1_implicitDeRe_p4`, `fig1_not_explicitDeRe_p4`, `fig1_deDicto_sep`, `fig1_not_explicitDeRe_sep` | `DeReAndExamples.lean` |
| Section 3.1: `E_G` translation & polynomial-time model checking (Lemma 3.2 `lem:mc-el`, Proposition 3.4, Lemma 3.5 `lem:trans-e`, Lemma 3.6 `thm:complexity`, Theorem 3.7) | `transEPlusModel`, `lem_transE_part1`, `lem_transE_part2`, `lem_transE_every`, `modelChecking_mem_P`, `lem_mc_el`, `lem_mc_LCDEF` | `TransE.lean`, `ModelCheckingP.lean` |
| Section 3.2: Undirected edge-coloring game (`UEG`) & reductions to `[a⁺]`/`[a⁻]`/`[a*]` (Lemma 3.10, Corollary 3.11 `lem:red-gg2cua`) | `lem_ueg_iff_models`, `cor_red_ueg_to_boxPlus`, `rem_red_ueg_to_quantifier`, `qbfToMC_mem_iff`, `modelChecking_pspaceHard` | `ModelCheckingUEG.lean`, `ModelCheckingUEGPoly.lean`, `ModelCheckingPSPACEHard.lean` |
| Section 3.2: PSPACE-completeness of model checking with skill quantifiers (Lemma 3.13 `thm:complexity-cua`, Theorem 3.14 `lem:mc-lcua`) | `models_iff_finSkillModels_noF`, `models_iff_finSkillModels_boxMinus`, `modelChecking_mem_PSPACE_noF`, `modelChecking_mem_PSPACE_boxMinus`, `modelChecking_pspaceComplete_noF`, `modelChecking_pspaceComplete_boxMinus` | `ModelCheckingPSPACEHard.lean`, `ModelCheckingPSPACEGame.lean`, `ModelCheckingPSPACEPoly.lean`, `ModelCheckingPSPACE.lean` |
| Section 3.2: Boolean algebra (`BA`) translation into `[a*]` | `baToBoxReskill_models_iff` | `ModelCheckingPSPACEHard.lean` |
| Section 4.1: Unconditional `KB1Sat` PSPACE-hardness & `KDnSat` PSPACE upper bound | `KB1Sat_pspaceHard`, `KDnSat_mem_PSPACE` | `SatKripke.lean`, `SatKDnPSPACE.lean`, `SatKDnPSPACEPoly.lean` |
| Section 4.1: `KB_1 → L` (Lemma 4.1 `lem:sat-KBtoL`), `L_D → KD_n` (Lemma 4.4 `lem:sat-DtoKD`), `L_DEF → L_D` (Lemma 4.7 `lem:sat-toD`, Lemma 4.8 `lem:red-toD`) | `lem_sat_KBtoL_equiv`, `lem_sat_KBtoL`, `lem_sat_DtoKD_equiv`, `lem_sat_DtoKD`, `lem_sat_toD`, `lem_red_toD` | `SatPSPACE.lean`, `SatToD.lean`, `SatPSPACEPoly.lean` |
| Section 4.1: Theorem 4.9 (`thm:complexity-satpsp`, PSPACE-completeness for `L` through `L_DEF`) | `thm_complexity_satpsp` | `SatPSPACEPoly.lean` |
| Section 4.2: Unconditional `CPDLSat ∈ EXP` (Fisher–Ladner closure & Pratt elimination) | `cpdlSatDecide_iff`, `cpdlSat_mem_EXP` | `SatCPDL.lean`, `SatCPDLAlg.lean`, `SatCPDLCorrect.lean`, `SatCPDLPoly.lean` |
| Section 4.2: Unconditional EXPTIME-hardness of `K^U_1`, `K^U_2`, and `S5^C_2` (from `APSPACE = EXP`) | `ku1Sat_expHard`, `ku2Sat_expHard`, `s5c2Sat_expHard` | `SatKU1Hard.lean`, `SatEXPTIMEHard.lean` |
| Section 4.2: `L_CDEFU → L_CU` (Lemma 4.11 `lem:sat-toCA`) | `lem_sat_toCU`, `lem_CDEF_CU` | `SatEXPTIMECu.lean`, `SatEXPTIMEPoly.lean` |
| Section 4.2: `S5^C_2 → L_C` (Lemma 4.13 `lem:sat-S5toC`) | `lem_sat_S5toC`, `lem_S5C_C` | `SatEXPTIME.lean`, `SatEXPTIMEPoly.lean` |
| Section 4.2: `L_CU → CPDL` (Lemma 4.15 `lem:sat-toCPDL`) | `lem_sat_toCPDL`, `lem_CU_CPDL` | `SatEXPTIME.lean`, `SatEXPTIMEPoly.lean` |
| Section 4.2: `K^U_2 → L_U` (Lemma 4.18 `lem:sat-to=`) | `lem_sat_toEq`, `lem_red_toEq` | `SatEXPTIME.lean`, `SatEXPTIMEPoly.lean` |
| Section 4.2: Theorem 4.16 (`thm:sat-CtoCDEF`, EXPTIME-completeness for `L_C` / `L_U` through `L_CDEFU`) | `thm_sat_CtoCDEF` | `SatEXPTIMEPoly.lean` |

## Formalization Notes

During formalization of `arXiv:2504.01733`, four technical details in the source presentation
were clarified and verified with compiling Lean 4 witnesses:

1. **Freshness side condition for explicit de re knowledge (Proposition 2.4, `prop:de-re-de-dicto`, item 3, `main.tex:731`):**
   Item 3 states that explicit de re knowledge is expressed by `(≡_a)_c ♢⁺_c K_a (≡_c)_a φ` under
   the side condition that `c` does not occur in `φ`. When `a` itself does not occur in `φ`,
   however, taking `c = a` is permitted by that condition, in which case `♢⁺_c` updates agent `a`'s
   own skill set before `K_a` is evaluated and the formula collapses to implicit de re knowledge.
   `Papers.arxiv_2504_01733.prop_explicitDeRe` formalizes the equivalence with the additional side
   condition `c ≠ a` alongside `φ.occursAgent c = false`, and
   `Papers.arxiv_2504_01733.prop_explicitDeRe_counterexample_eq` witnesses that `c ≠ a` is
   necessary when `a` does not occur in `φ`.

2. **Finite skill pool in Algorithm 3 (Lemma 3.13, `thm:complexity-cua`, `main.tex:1268`):** To
   preserve truth under skill quantifiers when restricting skills to a finite universe `U₀`, `U₀`
   must include all skills explicitly referenced in update operators of `φ` (in addition to those
   appearing in `M`), plus one fresh witness skill `sStar ∉ U₀`.
   `Papers.arxiv_2504_01733.alg3_counterexample_missing_phi_skills` exhibits a finite model and
   formula where omitting `φ`'s skills from `U₀` flips the truth value of `[a⁺]`.

3. **Interaction of `F_G` with `[a⁺]`/`[a*]` in Algorithm 3 (Lemma 3.13 / Theorem 3.14, `thm:complexity-cua` / `lem:mc-lcua`, `main.tex:1268,1335`):**
   With a single fresh witness skill `sStar`, `M, w ⊨ ⟨a⁺⟩ F_G φ` is not in general equivalent to
   quantifying over subsets of `U₀ ∪ {sStar}` because adding a brand-new skill outside every edge
   label can collapse `⋂_{b ∈ G} C(b)` simultaneously while leaving `E(w, u)` unchanged;
   `Papers.arxiv_2504_01733.alg3_counterexample_L_F_boxPlus` gives an explicit finite
   counterexample. Accordingly, `Papers.arxiv_2504_01733.modelChecking_pspaceComplete_noF`
   establishes PSPACE-completeness for all fragments without `F_G` (covering all three quantifiers
   `[a⁺]`, `[a⁻]`, `[a*]`), and `Papers.arxiv_2504_01733.modelChecking_pspaceComplete_boxMinus`
   establishes PSPACE-completeness for all fragments including `F_G` with `[a⁻]` (where no fresh
   skill is introduced).

4. **Intermediate language of `ρ₁(φ)` in Definition 4.10 (`def:rw-G-CA`, `main.tex:1715`):** Step (1)
   defines `ρ₁(φ) = φ ∧ U(⋀ μ(φ))`, which uses the global modality `U` and therefore lies in
   `L_{CDEFU}` (rather than `L_{CDEF}` as noted in prose), while the full rewriting
   `ρ(φ) = ρ_{234}(ρ₁(φ))` lies in `L_{CU}` as intended (`rwToCU1_inLang`, `rwToCU_inLang`, and
   witness `Papers.arxiv_2504_01733.rwToCU1_not_inLang_LCDEF`).
