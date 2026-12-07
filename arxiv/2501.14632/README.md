# Generalizing Semi-$n$-Potent Rings (`arXiv:2501.14632v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Arash Javan, Ahmad Moussavi, and Peter Danchev, *"Generalizing Semi-$n$-Potent Rings"* (`arXiv:2501.14632v1`, 2025), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled preprint Arash Javan, Ahmad Moussavi, and Peter Danchev, *"Generalizing Semi-$n$-Potent Rings"* (`arXiv:2501.14632v1`).

### 1. Omitted Hypothesis on $R$ in Lemma 2.1(2)

- **Source statement** (Lemma 2.1(2), `main.tex:256`):
  > (2) Suppose $R$ is a ring and $I$ is an ideal of $R$ such that $I \subseteq J(R)$. Then, $R/I$ is an SDT ring.
- **Note**: The hypothesis that $R$ itself is an SDT ring is omitted from the statement (in contrast to part (1) immediately above it and its application in the proof of Theorem 3.4, *"Since $R$ is an SDT ring, Lemma 2.1(2) guarantees that $\bar{R}$ is an SDT ring too"* at `main.tex:555`). Without assuming $R$ is an SDT ring, taking $I = (0) \subseteq J(R)$ leaves $R/I \cong R$ arbitrary.
- **Lean counterexample**: `Papers.arxiv_2501_14632.Int.lemma_zero_part_two_counterexample` (`Papers/arxiv_2501_14632/Basic.lean`) constructs the zero ideal $I = \bot \le J(\mathbb{Z})$ in the commutative ring $\mathbb{Z}$ and proves $\neg\,\mathrm{IsSDTRing}(\mathbb{Z} \mathbin{/} \bot)$.
- **Formalized statement**: `Papers.arxiv_2501_14632.Ring.IsSDTRing.quotient_of_le_jacobson` assumes `[Ring.IsSDTRing R]`, `[I.IsTwoSided]`, and `I ≤ Ring.jacobson R`, and proves `Ring.IsSDTRing (R ⧸ I)`.

### 2. Tacit Nontriviality Hypothesis in Example 2.5

- **Source statement** (Example 2.5, `main.tex:321–323`):
  > Let $R$ be an arbitrary ring. Then, $R[x]$ is *not* an SDT ring.
- **Note**: As is customary in ring theory, the source tacitly assumes $R$ is nonzero ($1 \neq 0$). If $R$ is the zero ring (`Subsingleton R`), then $R[x]$ is also the zero ring and is therefore vacuously an SDT ring (see `Papers.arxiv_2501_14632.Ring.instIsSDIRingOfSubsingleton` and `Papers.arxiv_2501_14632.Ring.IsSDIRing.toIsSDTRing`).
- **Lean counterexample**: `Papers.arxiv_2501_14632.Polynomial.subsingleton_counterexample` (`Papers/arxiv_2501_14632/Basic.lean`) proves `Ring.IsSDTRing (Polynomial (ZMod 1))`.
- **Formalized statement**: `Papers.arxiv_2501_14632.Polynomial.not_isSDTRing` (`Papers/arxiv_2501_14632/Basic.lean`) makes the nontriviality hypothesis `[Nontrivial R]` explicit and proves `¬ Ring.IsSDTRing (Polynomial R)`.

### 3. Zero-Factor Convention in Theorem 3.4 (Boolean × Yaqub Decomposition)

- **Source statement** (Theorem 3.4 and following remark, `main.tex:544–560`):
  > **Theorem 3.4.** Assume $R$ is an SDT ring. Then, $R/J(R)$ is a tripotent ring, i.e., $R/J(R) \cong R_1 \times R_2$, where $R_1$ is a Boolean ring and $R_2$ is a Yaqub ring.
  >
  > It is worthwhile noticing that the extra requirement on the first direct component $R_1$ and the second direct component $R_2$ to be not simultaneously $\{0\}$ can be freely ignored here, as opposite to the showed in Pandey (2024), where an analogous shortcoming was unambiguously detected for the main result of the paper Ying–Koşan–Zhou (2016).
- **Note**: In Chen–Sheibani (2017, Lemma 4.4), a *Yaqub ring* is defined as a **nonzero** subdirect product of copies of $\mathbb{Z}_3$ (`main.tex:544`, and the proof of Theorem 3.4 at `main.tex:557` explicitly writes *"in $R_2 \neq \{0\}$"*). When $R$ is a nontrivial SDT ring with $2 \in J(R)$—for example, $R = \mathbb{Z}_2$ or $R = \mathbb{Z}_4$—we have $3 \in U(R/J(R))$, so $R_2 = \bar{R}/3\bar{R} = \{0\}$ is the zero ring and therefore fails the nonzero condition of a Yaqub ring (symmetrically, when $3 \in J(R)$ and $R \neq \{0\}$, $R_1 = \bar{R}/2\bar{R} = \{0\}$). Thus, although $R_1$ and $R_2$ are not *simultaneously* $\{0\}$ whenever $R \neq \{0\}$, $R_2$ itself can be $\{0\}$, so $R/J(R)$ need not decompose as a product of a Boolean ring and a **nonzero** Yaqub ring in every case.
- **Lean counterexample**: `Papers.arxiv_2501_14632.ZMod.boolean_and_yaqub_non_zero_counterexample` (`Papers/arxiv_2501_14632/Structure.lean`) proves that $R = \mathbb{Z}/2\mathbb{Z}$ is a nontrivial commutative SDT ring for which there do not exist a Boolean ring $R_1$ and a nontrivial Yaqub ring $R_2$ with $(R \mathbin{/} J(R)) \simeq+* R_1 \times R_2$.
- **Formalized statement**: `Papers.arxiv_2501_14632.Ring.IsSDTRing.isTripotentRing_quotient_jacobson` proves that $R \mathbin{/} J(R)$ is a tripotent ring for any SDT ring $R$, and `Papers.arxiv_2501_14632.Ring.IsSDTRing.quotient_jacobson_equiv_prod_boolean_yaqub` establishes a ring isomorphism $(R \mathbin{/} J(R)) \simeq+* R_1 \times R_2$ where $R_1$ is a Boolean ring (`BooleanRing R₁`, possibly zero) and $R_2$ is a subdirect product of copies of $\mathbb{Z}/3\mathbb{Z}$ (`Ring.IsSubdirectProductOfZModThree R₂`), satisfying `Subsingleton R₂ ∨ Ring.IsYaqubRing R₂` (with `Ring.IsSDTRing.isYaqubRing_quotient_three_iff_two_notMem_jacobson` showing that the second factor is a Yaqub ring if and only if $2 \notin J(R)$).

### 4. Tacit Nontriviality Hypothesis in Proposition 4.6

- **Source statement** (Proposition 4.6, `main.tex:924–929`):
  > Let $R$ be a ring that has no non-trivial tripotent elements. Then, the following conditions are equivalent: (1) $T(R, V)$ is an SDT ring. (2) Either $R/J(R) \cong \mathbb{Z}_2$ or $R/J(R) \cong \mathbb{Z}_3$.
- **Note**: The statement tacitly assumes $1 \neq 0$ (`[Nontrivial R]`). When $R$ is the zero ring (`Subsingleton R`), every tripotent in $R$ is trivial and $T(R, V)$ is also the zero ring—hence vacuously an SDT ring—whereas $R/J(R)$ is the zero ring and is isomorphic neither to $\mathbb{Z}_2$ nor to $\mathbb{Z}_3$.
- **Lean counterexample**: `Papers.arxiv_2501_14632.TrivSqZeroExt.subsingleton_proposition_counterexample` (`Papers/arxiv_2501_14632/Extensions.lean`) proves that for $R = \mathbb{Z}/1\mathbb{Z}$, all tripotent elements are trivial and `TrivSqZeroExt (ZMod 1) (ZMod 1)` is an SDT ring, yet `(ZMod 1) ⧸ Ring.jacobson (ZMod 1)` is isomorphic neither to `ZMod 2` nor to `ZMod 3`.
- **Formalized statement**: `Papers.arxiv_2501_14632.TrivSqZeroExt.isSDTRing_iff_quotient_jacobson_equiv` adds `[Nontrivial R]` and establishes the exact equivalence `Ring.IsSDTRing (TrivSqZeroExt R V) ↔ Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∨ Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3)`.

### 5. Tacit Positivity Hypothesis $n \ge 1$ in Example 4.7(2)

- **Source statement** (Example 4.7(2), `main.tex:965`):
  > Let $R$ be a ring in which all tripotent elements are central. Then, (2) $R$ is an SDT ring if, and only if, $R[x]/(x^n)$ is an SDT ring.
- **Note**: The statement tacitly assumes $n \ge 1$ (`[NeZero n]`). At $n = 0$, $x^0 = 1$, so the quotient $R[x]/(x^0)$ is the zero ring and is vacuously an SDT ring even when $R$ is a commutative (hence tripotent-central) ring that is not an SDT ring, such as $R = \mathbb{Z}$.
- **Lean counterexample**: `Papers.arxiv_2501_14632.Polynomial.isSDTRing_quotient_span_X_pow_zero_int_counterexample` (`Papers/arxiv_2501_14632/Extensions.lean`) proves that $\mathbb{Z}$ is not an SDT ring whereas `Polynomial ℤ ⧸ TwoSidedIdeal.span {Polynomial.X ^ 0}` is an SDT ring.
- **Formalized statement**: `Papers.arxiv_2501_14632.Polynomial.isSDTRing_quotient_span_X_pow_iff_of_isTripotentCentral` adds `[NeZero n]` and proves `Ring.IsSDTRing R ↔ Ring.IsSDTRing (Polynomial R ⧸ TwoSidedIdeal.span {Polynomial.X ^ n})`.

## Source & Attribution

- **Title**: *Generalizing Semi-$n$-Potent Rings*
- **Author(s)**: Arash Javan, Ahmad Moussavi, Peter Danchev
- **Copyright**: Copyright © 2025 Arash Javan, Ahmad Moussavi, Peter Danchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.14632 (`arXiv:2501.14632v1`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

An associative unital ring $R$ is **strongly $\Delta$-tripotent** (**SDT**) if every element $a \in R$ can be written as $a = e + d$ where $e^3 = e$ is tripotent, $d \in \Delta(R)$ lies in the largest Jacobson-radical-closed subring of $R$, and $ed = de$. Replacing tripotent with idempotent ($e^2 = e$) defines **strongly $\Delta$-idempotent** (**SDI**) rings.

All definitions, propositions, lemmas, theorems, corollaries, and examples in Sections 1–4 of `arXiv:2501.14632v1` are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with five minor hypothesis/degeneracy clarifications documented in `## Formalization Notes`. Section 5 consists solely of open research questions for future work.

## Section-to-Module Mapping

| Paper Section & Statement | Lean Module (`Papers.arxiv_2501_14632.*`) | Key Declarations |
|:--- |:--- |:--- |
| §1 Definitions (SDT, SDI, strongly $2$-nil-clean, semi-tripotent) | `Basic` | `IsTripotentElem`, `Ring.IsSDTRep`, `Ring.IsSDTElem`, `Ring.IsSDTRing`, `Ring.IsSDIRep`, `Ring.IsSDIElem`, `Ring.IsSDIRing`, `Ring.IsStronglyTwoNilClean`, `Ring.IsSemiTripotent` |
| §2 Lemma 2.1 | `Basic` | `Pi.isSDTRing_iff`, `Prod.isSDTRing_iff`, `Ring.IsSDTRing.quotient_of_le_jacobson`, `Int.lemma_zero_part_two_counterexample` (see `## Formalization Notes`) |
| §2 Lemmas 2.2–2.4 | `Basic` | `IsTripotentElem.mem_deltaSubring_lemma_one`, `Ring.IsSDTRing.mem_deltaSubring_of_sq_mem`, `Ring.IsSDTRing.sub_pow_three_mem_deltaSubring` |
| §2 Example 2.5 | `Basic` | `Polynomial.not_isSDTRing`, `Polynomial.subsingleton_counterexample` (see `## Formalization Notes`) |
| §2 Propositions 2.6–2.7, Lemma 2.8 | `SkewPolynomial` | `OreExtension.mem_deltaSubring_iff_of_isTwoPrimal`, `OreExtension.deltaSubring_eq_add_primeRadical_mul_X`, `OreExtension.isTripotentElem_coeff_mem_primeRadical_of_isTwoPrimal`, `OreExtension.isTripotentElem_coeff_of_isTwoPrimal`, `OreExtension.isSDTElem_imp_coeff_of_isTwoPrimal`, `OreExtension.setOf_isSDTElem_subset`, `OreExtension.not_isSDTRing_of_isTwoPrimal` |
| §2 Lemmas 2.9–2.10, Corollary 2.11 | `Basic` | `Ring.IsSDTRing.isReduced_quotient_jacobson`, `Ring.IsSDTRing.six_mem_jacobson`, `Ring.IsSDTRing.isUnit_two_three_jacobson_iff` |
| §2 Propositions 2.12–2.13, Lemmas 2.14–2.15, Corollary 2.16 | `Basic` | `Ring.IsSDTRing.deltaSubring_eq_jacobson_of_isUnit_two`, `Ring.IsSDTRing.isSDIRing_of_isUnit_three`, `Ring.IsSDIRing.toIsDeltaURing`, `Ring.isDeltaURing_iff_sum_units_and_eq`, `Ring.isUniquelyCleanRing_iff_isSDIRing_and_isIdempotentCentral` |
| §3 Proposition 3.1, Corollary 3.2, Proposition 3.3 | `Structure` | `Ring.IsSDTRing.isLocalRing_of_isDomain`, `Ring.IsStronglyTwoNilClean.toIsSDTRing_of_isLocalRing`, `Ring.IsSemiTripotent.toIsSDTRing_of_isLocalRing` |
| §3 Theorem 3.4 | `Structure` | `Ring.IsTripotentRing`, `Ring.IsYaqubRing`, `Ring.IsSDTRing.isTripotentRing_quotient_jacobson`, `Ring.IsSDTRing.quotient_jacobson_equiv_prod_boolean_yaqub`, `ZMod.boolean_and_yaqub_non_zero_counterexample` (see `## Formalization Notes`) |
| §3 Lemmas 3.5–3.6, Corollary 3.7 | `Structure` | `Ring.IsSDTRep.leftAnnihilator_le`, `Ring.IsSDTRep.rightAnnihilator_le`, `IsIdempotentElem.isSDTElem_corner_of_isSDTElem`, `IsIdempotentElem.isSDTRing_corner` |
| §4 Lemmas 4.1–4.3 | `TriangularMatrix` | `IsLocalRing.eq_zero_or_one_or_neg_one_of_isTripotentElem`, `Matrix.upperTriangularSubring.tripotent_workhorse`, `Matrix.upperTriangularSubring.exists_tripotent_commute_of_diag` |
| §4 Theorem 4.4, Example 4.5 | `TriangularMatrixSDT` | `IsLocalRing.isSDTRing_upperTriangularSubring_iff`, `CommRing.isSDTRing_upperTriangularSubring_two_of_isDomain` |
| §4 Proposition 4.6, Example 4.7 | `Extensions` | `TrivSqZeroExt.isSDTRing_iff_quotient_jacobson_equiv`, `TrivSqZeroExt.subsingleton_proposition_counterexample`, `PowerSeries.isSDTRing_iff_of_isTripotentCentral`, `Polynomial.isSDTRing_quotient_span_X_pow_iff_of_isTripotentCentral`, `Polynomial.isSDTRing_quotient_span_X_pow_zero_int_counterexample`, `TrivSqZeroExt.isSDTRing_self_iff_of_isTripotentCentral` (see `## Formalization Notes`) |
