# Formalization of *Uniformly-$S$-pseudo-injective modules* (`arXiv:2509.05843v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Mohammad Adarbeh and Mohammad Saleh, *"Uniformly-$S$-pseudo-injective modules"*,
> `arXiv:2509.05843v3` (`2026-02-04`), `uSpseudoInj__2_.tex`.

## Source & Attribution

- **Title**: *Uniformly-$S$-pseudo-injective modules*
- **Author(s)**: Mohammad Adarbeh, Mohammad Saleh (Department of Mathematics, Birzeit University)
- **Source**: [https://arxiv.org/abs/2509.05843](https://arxiv.org/abs/2509.05843) (`arXiv:2509.05843v3`, 2026-02-04; `math.AC`)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2509_05843.lean` and `Papers/arxiv_2509_05843/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope & Generality

- **Complete compiled coverage**: Formalizes every definition, lemma, remark, proposition, theorem, corollary, and example in Sections 1–3 of `uSpseudoInj__2_.tex` (`v3`), exported through [`Papers/arxiv_2509_05843.lean`](Papers/arxiv_2509_05843/) in `namespace Papers.arxiv_2509_05843`.
- **Generality**: General theorems are proved over arbitrary commutative rings (`[CommRing R]`) and arbitrary multiplicative submonoids (`S : Submonoid R`), covering the paper's standing `0 ∉ S` convention as a special case while explicitly verifying `0 ∉ S`, `S ⊈ Rˣ`, and `Nontrivial R` on concrete separation witnesses. In the prime- and maximal-ideal local-global statements (`Papers.arxiv_2509_05843.isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective`, `Papers.arxiv_2509_05843.isQIRing_local_tfae`, `Papers.arxiv_2509_05843.isQIRing_local_upqupi_tfae`), the unused ambient multiplicative subset `S` mentioned in the paper's preamble lines is omitted so no extraneous parameter is required.
- **Questions 3.10 and 3.11**: Question 3.10 (lines 402–404) is answered in the negative by `Papers.arxiv_2509_05843.exists_isPseudoInjective_not_isQuasiInjective_and_not_isUPPseudoInjective`; Question 3.11 (lines 406–408) remains an open question posed by the authors.

## Module Architecture & Section-to-Module Mapping

### Reusable Foundations (`PaperLib/RingTheory/UniformlySInjective/`)

| Module | Mathematical Scope | Key Declarations |
| :--- | :--- | :--- |
| `PaperLib.RingTheory.UniformlySInjective.PseudoInjective` | Azumaya–Harada relative injectivity, Jain–Singh pseudo-injectivity, and Boyle left `QI`-rings over associative rings | `Module.IsRelInjective`, `Module.isRelInjective_prod_right_iff`, `Module.isRelInjective_prod_left_iff`, `Module.IsPseudoInjective`, `Module.isQuasiInjective_iff_isPseudoInjective_prod`, `Module.isQuasiInjective_iff_isPseudoInjective_pi`, `Ring.IsQIRing`, `Ring.isQIRing_tfae` |
| `PaperLib.RingTheory.UniformlySInjective.CommutativeQI` | Semisimple modules as quasi-injective modules, left `QI`-rings as left `V`-rings, and Byrd's theorem characterizing commutative `QI`-rings as semisimple rings | `IsSemisimpleModule.isQuasiInjective`, `Ring.IsQIRing.isLeftVRing`, `Ring.IsQIRing.isVonNeumannRegular`, `Ring.IsQIRing.not_exists_isOrthogonalIdempotentSeq`, `Ring.isQIRing_iff_isSemisimpleRing` |
| `PaperLib.RingTheory.UniformlySInjective.Basic` | Section 1 (i)–(v): $u$-$S$-torsion modules, $u$-$S$-morphisms, $u$-$S$-exact and $u$-$S$-split sequences, Zhang–Qi quasi-inverses, Kim–Mahdou–Oubouhou–Zhang splitting decomposition, and $u$-$S$-direct summands | `Module.IsUSTorsion`, `LinearMap.IsUSMono`, `LinearMap.IsUSEpi`, `LinearMap.IsUSIso`, `Module.IsUSIsomorphic`, `LinearMap.IsUSExact`, `LinearMap.IsUSShortExact`, `LinearMap.IsUSSplit`, `LinearMap.IsUSShortExact.isUSIsomorphic_prod`, `Submodule.IsUSDirectSummand` |
| `PaperLib.RingTheory.UniformlySInjective.Injective` | Section 1 & Section 2: universal left $u$-$S$-exactness of $\mathrm{Hom}_R(-, E)$, $u$-$S$-injective modules, maximal-ideal local-global injectivity, relative $u$-$S$-injectivity, $u$-$S$-quasi-injectivity, and $u$-$S$-semisimple modules/rings | `Module.IsUSInjective`, `Module.isUSInjective_tfae`, `Module.injective_iff_forall_isMaximal_isUSInjective`, `Module.IsUSRelInjective`, `Module.isUSRelInjective_tfae`, `Module.IsUSQuasiInjective`, `Module.isUSQuasiInjective_tfae`, `Module.IsUSSemisimpleModule`, `Ring.IsUSSemisimpleRing`, `Ring.isUSSemisimpleRing_tfae` |

### Paper Modules (`Papers/arxiv_2509_05843/`, `namespace Papers.arxiv_2509_05843`)

| Source Item (`uSpseudoInj__2_.tex`, `v3`) | Module | Lean Declaration(s) |
| :--- | :--- | :--- |
| Definition 2.1 (`\label{def1}`, lines 105–112) | [Defs.lean](Papers/arxiv_2509_05843/Defs.lean) | `IsUSRelInjective`, `IsUSQuasiInjective` |
| Lemma 2.2 (`\label{lem1}`, lines 114–125) | [Defs.lean](Papers/arxiv_2509_05843/Defs.lean) | `isUSQuasiInjective_tfae` |
| Definition 2.3 (`\label{def2}`, lines 129–131) | [Defs.lean](Papers/arxiv_2509_05843/Defs.lean), [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `IsUSPseudoInjective`, `isUSPseudoInjective_def`, `isUSPseudoInjective_iff`, `isUSPseudoInjective_iff_forall_isUSMono`, `instIsUSPseudoInjectiveOfSubsingleton`, `IsUSPseudoInjective.of_isUSTorsion` |
| Remark 2.4 (`\label{rem1}`, lines 133–142) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSPseudoInjective_iff_isPseudoInjective_of_isUnit`, `instIsUSPseudoInjectiveOfIsUSQuasiInjective`, `isUSPseudoInjective_of_isUSInjective`, `instIsUSPseudoInjectiveOfIsUSSemisimpleModule` |
| Proposition 2.5 (`\label{prop1}`, lines 146–160) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `IsUSPseudoInjective.of_comp_eq_smul_id`, `isUSPseudoInjective_of_isUSShortExact_of_isUSSplit`, `isUSPseudoInjective_left_of_isUSShortExact_of_isUSSplit`, `isUSPseudoInjective_right_of_isUSShortExact_of_isUSSplit`, `IsUSPseudoInjective.of_prod`, `IsUSPseudoInjective.of_prod_left`, `IsUSPseudoInjective.of_prod_right`, `isUSPseudoInjective_iff_of_isUSIso`, `isUSPseudoInjective_iff_of_isUSIsomorphic`, `isUSPseudoInjective_iff_of_linearEquiv`, `IsUSPseudoInjective.isUSSplit_of_isUSMono_self` |
| Theorem 2.6 (`\label{thm2}`, lines 163–169) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSSplit_and_isUSQuasiInjective_of_isUSPseudoInjective_prod` |
| Corollary 2.7 (`\label{cor1}`, lines 171–177) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSQuasiInjective_iff_isUSPseudoInjective_prod` |
| Corollary 2.8 (`\label{cor2}`, lines 181–188) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSQuasiInjective_iff_isUSPseudoInjective_pi` |
| Auxiliary square inheritance (used by [LocalGlobal.lean](Papers/arxiv_2509_05843/LocalGlobal.lean)) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSPseudoInjective_prod_of_isPseudoInjective_prod` |
| Example 2.9 (`\label{ex2}`, lines 192–194) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSPseudoInjective_int_prod_int_nonZeroDivisors`, `isUSPseudoInjective_and_not_isPseudoInjective_int_prod_int` |
| $u$-$\mathfrak{p}$-pseudo-injectivity (line 196) & Example 2.10 (`\label{ex3}`, lines 198–200) | [Defs.lean](Papers/arxiv_2509_05843/Defs.lean), [LocalGlobal.lean](Papers/arxiv_2509_05843/LocalGlobal.lean) | `IsUPPseudoInjective`, `isUPPseudoInjective_def`, `isUPPseudoInjective_iff`, `isUPPseudoInjective_zmod_two_prod_span_two`, `not_isUSInjective_zmod_two_prod_span_two`, `isUPPseudoInjective_and_not_isUSInjective_zmod_two_prod`, `exists_isMaximal_isUPPseudoInjective_zmod_two_prod` |
| Proposition 2.11 (`\label{proplocal}`, lines 204–210) | [LocalGlobal.lean](Papers/arxiv_2509_05843/LocalGlobal.lean) | `isPseudoInjective_of_forall_isMaximal_isUPPseudoInjective`, `isPseudoInjective_of_forall_isPrime_isUPPseudoInjective`, `isPseudoInjective_prod_iff_forall_isMaximal_isUPPseudoInjective`, `exists_isPseudoInjective_and_not_isUPPseudoInjective` |
| Proposition 2.12 (lines 214–228) | [LocalGlobal.lean](Papers/arxiv_2509_05843/LocalGlobal.lean) | `isPseudoInjective_iff_forall_isPrime_isUPPseudoInjective_of_forall`, `isPseudoInjective_iff_forall_isMaximal_isUPPseudoInjective_of_forall`, `isPseudoInjective_local_tfae_of_forall_isPseudoInjective_isQuasiInjective`, `forall_isPseudoInjective_isQuasiInjective_of_isSemisimpleRing`, `forall_isPseudoInjective_isQuasiInjective_rat` |
| Proposition 2.13 (lines 231–237) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSRelInjective_of_isUSPseudoInjective_prod` |
| Theorem 2.14 (`\label{thm4}`, lines 241–247) | [PseudoInjective.lean](Papers/arxiv_2509_05843/PseudoInjective.lean) | `isUSSemisimpleRing_iff_forall_isUSPseudoInjective` |
| Definition 3.1 (lines 254–261) | [Defs.lean](Papers/arxiv_2509_05843/Defs.lean) | `IsQUSIRing`, `isQUSIRing_def`, `isQUSIRing_iff`, `IsUSQUSIRing`, `isUSQUSIRing_def`, `isUSQUSIRing_iff` |
| Remark 3.2 (`\label{rem2}`, lines 265–283) | [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `isSemisimpleRing_iff_isQIRing`, `isQUSIRing_of_isQIRing`, `instIsUSQUSIRingOfIsUSSemisimpleRing`, `IsUSQUSIRing.instIsQUSIRing`, `qusi_implication_diagram` |
| Example 3.3 (`\label{ex1}`, lines 285–294) | [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `zero_notMem_powers_one_zero_rat_prod_zmod_four`, `not_isUnit_one_zero_rat_prod_zmod_four`, `not_isQIRing_rat_prod_zmod_four`, `not_isSemisimpleRing_rat_prod_zmod_four`, `isUSSemisimpleRing_rat_prod_zmod_four`, `isUSQUSIRing_rat_prod_zmod_four`, `isQUSIRing_rat_prod_zmod_four` |
| Theorem 3.4 (`\label{thm1}`, lines 305–324) | [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `isQUSIRing_iff_forall_isUSQuasiInjective_prod`, `isQUSIRing_iff_forall_isFullyInvariant_isUSDirectSummand`, `isQUSIRing_tfae` |
| Theorem 3.5 (`\label{thrm1}`, lines 328–338) | [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `isUSQUSIRing_iff_forall_isUSQuasiInjective_prod` |
| Corollary 3.6 (lines 340–347) | [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `isUSQuasiInjective_prod_iff_of_isUSQUSIRing` |
| $Qu$-$\mathfrak{p}$-$I$ / $u$-$\mathfrak{p}$-$Qu$-$\mathfrak{p}$-$I$ (line 349) & Proposition 3.7 (`\label{plocal}`, lines 351–366) | [Defs.lean](Papers/arxiv_2509_05843/Defs.lean), [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `IsQUPIRing`, `IsUPQUPIRing`, `isQIRing_iff_forall_isPrime_isQUPIRing`, `isQIRing_iff_forall_isMaximal_isQUPIRing`, `isQIRing_local_tfae` |
| Corollary 3.8 (lines 368–382) | [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `IsUPQUPIRing.isQUPIRing`, `isQIRing_of_forall_isMaximal_isUPQUPIRing`, `isQIRing_iff_forall_isPrime_isUPQUPIRing`, `isQIRing_iff_forall_isMaximal_isUPQUPIRing`, `isQIRing_local_upqupi_tfae` |
| Theorem 3.9 (`\label{thm3}`, lines 387–398) | [QUSIRings.lean](Papers/arxiv_2509_05843/QUSIRings.lean) | `forall_isUSPseudoInjective_isUSInjective_iff_prod`, `forall_isUSPseudoInjective_isUSInjective_iff_isUSQUSIRing` |
| Question 3.10 negative witness (lines 402–404) | [LocalGlobal.lean](Papers/arxiv_2509_05843/LocalGlobal.lean) | `exists_isPseudoInjective_and_not_isUPPseudoInjective`, `exists_isPseudoInjective_not_isQuasiInjective_and_not_isUPPseudoInjective` |

## Concrete Separation & Non-Vacuity Witnesses

- **`u`-`S`-pseudo-injective vs. classically pseudo-injective (`ℤ × ℤ`, `S = ℤ \ {0}`)**: `Papers.arxiv_2509_05843.isUSPseudoInjective_and_not_isPseudoInjective_int_prod_int` proves `(0 : ℤ) ∉ nonZeroDivisors ℤ`, `Module.IsUSQuasiInjective ℤ (nonZeroDivisors ℤ) ℤ`, `¬ Module.IsQuasiInjective ℤ ℤ`, `IsUSPseudoInjective ℤ (nonZeroDivisors ℤ) (ℤ × ℤ)`, and `¬ Module.IsPseudoInjective ℤ (ℤ × ℤ)`.
- **`u`-`𝔪`-pseudo-injective vs. `u`-`𝔪`-injective (`(ℤ/2ℤ)²` at `𝔪 = (2)`)**: `Papers.arxiv_2509_05843.isUPPseudoInjective_and_not_isUSInjective_zmod_two_prod` proves that `Ideal.span {(2 : ℤ)}` is maximal, `(ZMod 2 × ZMod 2)` is `u`-`(2)`-pseudo-injective over `ℤ`, and `(ZMod 2 × ZMod 2)` is not `u`-`(ℤ \ (2))`-injective.
- **Sharpness of Proposition 2.11 and negative witness to Question 3.10**: `Papers.arxiv_2509_05843.exists_isPseudoInjective_and_not_isUPPseudoInjective` and `Papers.arxiv_2509_05843.exists_isPseudoInjective_not_isQuasiInjective_and_not_isUPPseudoInjective` construct a nontrivial commutative Boolean subring of `ℕ → ZMod 2` and a maximal ideal `𝔪` over which the regular module is classically pseudo-injective yet neither quasi-injective nor `u`-`𝔪`-pseudo-injective, showing that the converse of Proposition 2.11 fails for single modules while holding on squares `M × M` (`isPseudoInjective_prod_iff_forall_isMaximal_isUPPseudoInjective`).
- **Non-semisimple, non-`QI` ring witnessing `u`-`S`-semisimplicity, `u`-`S`-`Qu`-`S`-`I`, `Qu`-`S`-`I`, and Theorem 3.9**: Over `R = ℚ × ZMod 4` with `S = Submonoid.powers (1, 0)`, `Papers.arxiv_2509_05843.zero_notMem_powers_one_zero_rat_prod_zmod_four` and `Papers.arxiv_2509_05843.not_isUnit_one_zero_rat_prod_zmod_four` establish `0 ∉ S` and `S ⊈ Rˣ`, while `not_isQIRing_rat_prod_zmod_four`, `isUSSemisimpleRing_rat_prod_zmod_four`, `isUSQUSIRing_rat_prod_zmod_four`, `isQUSIRing_rat_prod_zmod_four`, and `isUSPseudoInjective_prod_witness_rat_prod_zmod_four` witness all Section 3 ring properties on a genuine non-semisimple, non-`QI` ring; conversely, `not_isQUPIRing_int_span_two` and `not_forall_isUSPseudoInjective_prod_int_span_two` refute them over `ℤ` at `(2)`.
