# M-Ideals: From Banach Spaces to Rings (`arXiv:2504.14829v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, characterizations, classifications, operator-algebraic
results, structural theorems, and concrete witnesses of David P. Blecher and Amartya Goswami,
*M-ideals: from Banach spaces to rings* (`arXiv:2504.14829v3`, Journal of Pure and Applied Algebra
230 (2026) 108389, DOI `10.1016/j.jpaa.2026.108389`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *M-ideals: from Banach spaces to rings*
- **Author(s)**: David P. Blecher, Amartya Goswami
- **Copyright**: Copyright © 2026 David P. Blecher, Amartya Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.14829 (`arXiv:2504.14829v3`); DOI: https://doi.org/10.1016/j.jpaa.2026.108389; Journal of Pure and Applied Algebra 230 (2026) 108389
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2504_14829` (exported via
`Papers/arxiv_2504_14829.lean`) and are verified under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external megatheorems, and
zero unproved conjecture hypotheses. All 31 definitions, lemmas, propositions, theorems, and
corollaries (together with remarks and concrete separation examples) in
`paper.tex` (`arXiv:2504.14829v3`) are faithfully formalized.

## Module Map

| Module | Paper Coverage (`paper.tex`, `arXiv:2504.14829v3`) | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_14829/Defs.lean` | §2 (`Def. \ref{mid}`, `Prop.` L122, `Prop. \ref{eim}`, `Prop. \ref{bpmi}(1,6)`, `Prop. \ref{new}`) & §3 (`Def.` L287, `Thm. \ref{chmi}`, `Def.` L358, `Thm. \ref{charmuclosed}`) & §5 (`Def.` L711) | `IsEssential`, `IsRelativelyIrreducible`, `IsMIdeal`, binary reduction, finite intersection stability, dichotomy theorem `isMIdeal_iff_isEssential_or_isRelativelyIrreducible`, `IsEssentiallyClosed`, `IsMClosed`, and `IsMComplement`. |
| `Papers/arxiv_2504_14829/BasicProperties.lean` | §2 (`Prop. \ref{bpmi}(2)–(5)`, `Prop. \ref{jk}` & L244, `R^1 = D(R)/K` & `Cor. \ref{uni}` L250–272) & §3 (`Thm.` L313 on `Soc(R)`) | Local rings, domains, central minimal/unit-multiple generators, quotient pushforwards & non-summand witness (`not_isMIdeal_quotient_int_two_mod_thirty`, `IsMIdeal.map_quotientMk_of_isCompl`, `isMIdeal_map_quotientMk_iff`), essential Dorroh unitization `R^1 = D(R)/K` and `Corollary \ref{uni}` (`essentialUnitization`, `essentialUnitizationEmbed`, `essentialUnitization_isEssential`, `isMIdeal_iff_isMIdeal_map_essentialUnitizationEmbed`, `setOf_isMIdeal_essentialUnitization_le_range`, `setOf_isMIdeal_eq_range_comap_essentialUnitization`), raw Dorroh and field-algebra unitizations, and socle `M`-ideal dichotomy. |
| `Papers/arxiv_2504_14829/ZModClassification.lean` | §2–§3 (`Thm. \ref{charzn}` & concrete `ZMod` remarks) & §5 (`Rem.` L715) | Complete prime-factorization classification of essential ideals and `M`-ideals in `ZMod (∏ i, p i ^ m i)` plus witnesses in `ZMod 12`, `ZMod 24`, `ZMod 30`, `ZMod 180`, and `ZMod 900`. |
| `Papers/arxiv_2504_14829/ContinuousFunctions.lean` | §2 (`Rem. \ref{cke}`, countable intersection L221–230) & §3 (`Thm. \ref{ck}`, `[0, 1]` specialization) | Classification of nonzero ring `M`-ideals in `C(K, 𝕜)` (`isMIdeal_continuousMap_iff`), `C([0, 1], 𝕜)` consequence, countable intersection counterexample (`exists_countable_isMIdeal_iInf_not_isMIdeal_unitInterval`), and full Banach-space (`Submodule.IsMIdeal`) vs ring (`IsMIdeal`) separation in `C([0, 1], ℝ)`, `C([0, 1], ℂ)`, and `ℓ^∞(ℕ, 𝕜)`. |
| `Papers/arxiv_2504_14829/CStarAlgebras.lean` | §4 (`Lemma \ref{l2i}`, `Prop. \ref{proC}`, `Cor. \ref{nck}`, `Cor. \ref{ncs}`, `Cor. \ref{ncs2}`, `Prop.` L512) | `(I ⊓ J).topologicalClosure = I.topologicalClosure ⊓ J.topologicalClosure`, algebraic versus `C*`-essentiality, prime `C*`-algebras and `IsPrimeRing` (`isPrimeCStarAlgebra_iff_isPrimeRing`, `B(ℓ²)` and `ℂ × ℂ` witnesses), nonzero `M`-ideal classification (`isMIdeal_cstar_iff_isEssential_or_isPrimeRing`), descent to `C*`-subalgebras and von Neumann regular subrings, and universal `M`-ideal theorems for `Matrix.upperTriangularSubring`, `H^∞(𝔻)`, and `A(𝔻)`. |
| `Papers/arxiv_2504_14829/DirectProductSimple.lean` | §5 (`Lemma \ref{pros}`, `Thm. \ref{fix}`, `Rem. \ref{sdp}`, `Lemma \ref{fl1}`, `Rem.` L614, `Thm. \ref{dss}`, `Cor. \ref{nmi}`) | Classification of `M`-ideals in finite direct products (`isMIdeal_pi_iff`), subdirect product counterexamples, Zorn existence of proper `M`-ideals above non-summands (`isCompl_or_exists_le_proper_isMIdeal`), directed unions & maximal extensions (`isMIdeal_sSup_of_directedOn`, `exists_maximal_proper_isMIdeal_of_ne_top`), finite direct product of simple rings (`tfae_directSum_simpleRings`), and simplicity criterion (`isSimpleRing_of_no_nonzero_proper_isMIdeal`). |
| `Papers/arxiv_2504_14829/MoritaAndComplements.lean` | §5 (`Thm. \ref{morita}`, `Prop. \ref{krs}`, `Prop.` L719, `Thm. \ref{mct}`, `Cor. \ref{lco}`, L777) | Morita invariance (categorical and strict Morita contexts), transitivity and regular intersection stability, restriction of `M`-complements in regular arithmetic rings, and Zorn existence of `M`-complements (`exists_le_isMComplement_of_inf_eq_bot`, `exists_isMComplement`). |
