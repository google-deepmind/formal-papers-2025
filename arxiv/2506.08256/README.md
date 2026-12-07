# Generalized Schatunowsky Theorem in a Weak Arithmetic (`arXiv:2506.08256`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A Lean 4 formalization of Hala King and Victor Pambuccian, *"Generalized Schatunowsky theorem in a weak arithmetic"* (`arXiv:2506.08256`).

## Source & Attribution

- **Title**: *Generalized Schatunowsky theorem in a weak arithmetic*
- **Author(s)**: Hala King, Victor Pambuccian
- **Copyright**: Copyright © 2025 Hala King, Victor Pambuccian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.08256 (`arXiv:2506.08256v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2506_08256` and are re-exported by `Papers/arxiv_2506_08256.lean`:

| Module | Contents |
| :--- | :--- |
| `Language.lean` | Language `{+, ·, 0, 1, <}`, formulas `π₁`, `π₂`, `σ`, axioms `A1`–`A21`, theories `PA⁻`, `Σ`, `Σ'`, statements `GSʷ` and `GSˢ`, semantic realization API, and Equation (3) (`PA⁻ ⊨ π₂ → π₁`). |
| `Schatunowsky.lean` | Arithmetic inside models of `PA⁻`, Theorems 4.1 (`Σ ⊨ GSʷ`) and 4.2 (`Σ' ⊨ GSˢ`), and shared `p`-goodness lemmas reused in Section 6. |
| `NatPrimeGap.lean` | Elementary proof of `∃ p` prime in `(n, 5n/4)` for `n ≥ 24` via Chebyshev's 30-identity and a 43-prime ladder, proving `A19` in `ℕ`, `ℕ ⊨ Σ'`, `ℕ ⊨ GSˢ`, and `ℕ` witnesses for the Formalization Notes. |
| `OsadaLemma.lean` | Leading-coefficient polynomial ordering helpers and Lemma 5.1 (Osada's irreducibility criterion in `ℤ[X]`). |
| `RatIntConstModel.lean` | Countermodel `𝒞(ℚ_ℤ[X])`, `PA⁻` and `A20` verification, characterization of `π₂`-primes, refutations of `A16` and `A17`, and `ax16Literal` witness. |
| `RatIntConstDensity.lean` | Nonstandard prime density in `𝒞(ℚ_ℤ[X])`, proof of `𝒞(ℚ_ℤ[X]) ⊨ A19`, and independence theorems `PA⁻, A19, A20 ⊭ A17` and `PA⁻, A19, A20 ⊭ A16`. |
| `IntPolyModel.lean` | Countermodel `𝒞(ℤ[X])`, Section 2 remark on even/odd elements, `A16`/`A17`/`A19`/`A20`/`A21` verification, refutation of `A18`, independence `PA⁻, A16, A17, A19, A20, A21 ⊭ A18`, Theorem 6.1 (`𝒞(ℤ[X]) ⊨ GSˢ`), and `PA⁻, GSˢ ⊭ A18`. |

## Main Results

| Source reference (`paper.md`) | Lean declaration (`Papers.arxiv_2506_08256.*`) | Summary |
| :--- | :--- | :--- |
| Section 2, eq. (3) (`paper.md:54–56`) | `eq_3_pi2_imp_pi1` | `paMinus ⊨ᵇ pi2ImpPi1Sentence` (`π₂(x) → π₁(x)`). |
| Section 2 remark (`paper.md:47`) | `PosConeIntPoly.section2_no_even_or_odd_seq` | For every `n`, `X + 1, …, X + n` in `𝒞(ℤ[X])` has no even or odd element. |
| Section 3 (`paper.md:84–85`) | `nat_ax19`, `nat_models_theorySigmaPrime` | `A19` holds in `ℕ`; `ℕ ⊨ Σ'` (joint non-vacuity of `Σ` and `Σ'`). |
| Theorem 4.1 (`paper.md:105`) | `theorem_4_1` | `theorySigma ⊨ᵇ gsWeak` (weak generalized Schatunowsky theorem). |
| Theorem 4.2 (`paper.md:128`) | `theorem_4_2` | `theorySigmaPrime ⊨ᵇ gsStrong` (strong generalized Schatunowsky theorem, exact maxima for `p ∈ {2, 3, 5, 7}` and `S(p) · k_p` for `p > 7`). |
| Section 5, `𝒞(ℚ_ℤ[X])` (`paper.md:137–141, 161–162`) | `independence_ax17`, `independence_ax16` | `PA⁻, A19, A20 ⊭ A17` and `PA⁻, A19, A20 ⊭ A16`. |
| Lemma 5.1 (`paper.md:145–151`) | `lemma_5_1` | Osada irreducibility criterion in `ℤ[X]`. |
| Section 5, `𝒞(ℤ[X])` (`paper.md:143, 154–163`) | `independence_ax18` | `PA⁻, A16, A17, A19, A20, A21 ⊭ A18`. |
| Theorem 6.1 (`paper.md:176`) | `theorem_6_1` | `PosConeIntPoly ⊨ gsStrong` (`𝒞(ℤ[X]) ⊨ GSˢ`). |
| Section 6 (`paper.md:187–190`) | `independence_ax18_from_gsStrong` | `PA⁻, GSˢ ⊭ A18`. |

## Formalization Notes

Several displayed first-order formulas in `arXiv:2506.08256` (`paper.md`) use abbreviated parenthesization or prenex notation whose literal parsing differs from the intended meaning described in the surrounding prose and proofs. In each case, the formalization uses the intended reading matching the paper's prose and proofs, and also includes a compiling counterexample theorem under standard Lean axioms documenting the literal display:

1. **Inner parentheses in `A16` (`paper.md:71`) and `A17` (`paper.md:72`)**:
   In the displayed formula `∀ p ∃ q ∀ u (π₂(p) → (p < q ∧ π₂(q) ∧ π₂(u) ∧ p < u → q ≤ u))`, standard precedence (`∧` binding tighter than `→`) places `p < q ∧ π₂(q)` in the antecedent of the inner implication, making the literal formula `ax16Literal` vacuously true with `q = 0` even in `𝒞(ℚ_ℤ[X])` (witnessed by `Papers.arxiv_2506_08256.PosConeRatIntConstPoly.models_ax16Literal`). Adding the inner parentheses `p < q ∧ π₂(q) ∧ (π₂(u) ∧ p < u → q ≤ u)` (and symmetrically in `A17`) matches `A18` (`paper.md:76`) and the definition of `σ_u` (`paper.md:79`).

2. **Lower bound `2̄ < p` in `A17` (`paper.md:72`)**:
   The prose at `paper.md:69` states that `A17` asserts the existence of a predecessor prime for *"any prime `> 2`"*, while the displayed formula at `paper.md:72` omits `2̄ < p`. Without this guard (`ax17NoGtTwo`), the formula fails in `ℕ` at `p = 2` (witnessed by `Papers.arxiv_2506_08256.not_nat_models_ax17NoGtTwo`). The formalization includes `2̄ < p` in `ax17`.

3. **Prenex scoping of `∀ u` in `A19` (`paper.md:84`) and `A21` (`paper.md:126`), and `∀ v` in `GSˢ` (`paper.md:96–101`)**:
   Because `((∀ u) P(u)) → Q` is logically equivalent to `∃ u (P(u) → Q)` rather than `∀ u (P(u) → Q)`, pulling `∀ u` out of the antecedent `σ_u(r, p) ∧ σ_u(p, q)` in `A19` or `σ_u(p, q)` in `A21` turns the consecutive-prime condition into a one-element check at an arbitrary `u`, making literal `ax19LiteralPrenexU` false in `ℕ` at `(r, p, q, u) = (2, 3, 19, 0)` (witnessed by `Papers.arxiv_2506_08256.not_nat_models_ax19LiteralPrenexU`) and literal `ax21LiteralPrenexU` false in `𝒞(ℤ[X])` at `(p, q, u) = (2, X + 1, 0)` (witnessed by `Papers.arxiv_2506_08256.PosConeIntPoly.not_models_ax21LiteralPrenexU`). Similarly, pulling `∀ v` outside the implication inside `GSˢ` (`paper.md:96–101`) makes `gsStrongLiteralPrenexV` false in `ℕ` at `p = 7, v = 0` (witnessed by `Papers.arxiv_2506_08256.not_nat_models_gsStrongLiteralPrenexV`). In `ax19`, `ax21`, and `gsStrong`, the quantifiers `∀ u` and `∀ v` are scoped locally inside `consecPrimeF` and `isPGoodF`.

4. **Strict inequality `n < m` in `GSˢ` (`paper.md:99`)**:
   The prose at `paper.md:95` describes `GSˢ` as asserting a *"largest `p`-good number"* `n`, and the proof at `paper.md:133` argues *"Suppose `m > n`"*, while the displayed formula at `paper.md:99` writes `n ≤ m`. At `m = n`, the literal `n ≤ m` requires `n` to be simultaneously `p`-good and not `p`-good, contradicting any model with a prime (witnessed in `ℕ` by `Papers.arxiv_2506_08256.not_nat_models_gsStrongLiteralLe`). The formalization uses `n < m` in `gsStrong`.

5. **Minor proof-exposition notes (statements unchanged)**:
   - At `paper.md:120` (Theorem 4.1, case `p = 5̄`), *"is `5̄`-good"* refers to *"is not `5̄`-good"*.
   - At `paper.md:133` (Theorem 4.2), the proof notes `S(p) < S(S(p)) - 1` when deducing `(S(S(p)) + 1) S(p) < S(S(p))²`. While `S(p) < S(S(p)) - 1` does not hold in every model of `PA⁻` (in `𝒞(ℤ[X])`, `(X - 1, X, X + 1)` are consecutive primes with `S(S(p)) = S(p) + 1`, witnessed by `Papers.arxiv_2506_08256.PosConeIntPoly.witness_consec_primes_step_one`), the inequality `(S(S(p)) + 1) S(p) < S(S(p))²` still holds directly in every model of `PA⁻` whenever `S(p) < S(S(p))` (`Papers.arxiv_2506_08256.pa_add_one_mul_lt_sq`), because `S(p) + 1 ≤ S(S(p))` implies `S(S(p)) · S(p) + S(p) < S(S(p)) · S(p) + S(S(p)) ≤ S(S(p))²`.
   - At `paper.md:152` (Lemma 5.1), *"since `p` cannot divide any of the `a_i`'s"* applies to nonzero coefficients—in particular to the nonzero leading coefficient `a_n` when `deg f ≥ 1`, which suffices to rule out `p ∣ a_n`.
   - At `paper.md:183` (Theorem 6.1, Subcase 1a in `𝒞(ℤ[X])`), the inequality `x² < m` for `x ∈ {S(p), S(S(p)), S(S(S(p)))}` follows directly by comparing leading coefficients (`a_n² < 2 a_n²`, since `deg m = 2n` and `m ≥ 2 S(p) S(S(p))`) rather than via `A18` (which fails in `𝒞(ℤ[X])`).
