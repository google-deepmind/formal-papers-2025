# Formalization of `arxiv-2503.03461`: *Irrationality of the Length Spectrum*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Source**: George Peterzil and Guy Sapire, *Irrationality of the Length Spectrum* (`arXiv:2503.03461v3`, `Main.tex`).
- **Lean umbrella**: `Papers.arxiv_2503_03461` (`Papers/arxiv_2503_03461.lean`).
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, zero `admit`, and zero custom axioms.

## Formalization Notes

### 1. Explicit Positivity Hypothesis ($0 < n$) in Lemma 3.2

1. **Exact source location**:
   `Main.tex`, lines 183–186 (Lemma 3.2, Section 3):
   > Let $K \subseteq \mathbb{R}$ be a field, $t, n \in \mathbb{N}$ and $\alpha \in \mathbb{R}^\times$ such that $\alpha^n \in K$ and $[K(\alpha) : K] = t$, then $\alpha^t \in K$.

2. **Clarification of the $\mathbb{N} = \mathbb{Z}_{\ge 1}$ convention**:
   The source paper implicitly follows the standard mathematical convention $\mathbb{N} = \mathbb{Z}_{\ge 1}$, as reflected in writing $r^{1/n}$ for $n \in \mathbb{N}$ in Propositions 3.1 and 3.3, and $x^n - \alpha^n = \prod_{i=1}^n (x - \zeta_n^k \alpha)$ with $1 \le k_1, \dots, k_t \le n$ in the proof of Lemma 3.2 (`Main.tex:189`). Because Lean's `ℕ` includes `0`, quantifying over `n : ℕ` without a positivity guard admits the boundary case $n = 0$, where $\alpha^0 = 1 \in K$ holds automatically for every field $K \subseteq \mathbb{R}$ and every $\alpha \in \mathbb{R}^\times$ (and $x^0 - \alpha^0 = 0$). For instance, taking
   - $K = \mathbb{Q} \subseteq \mathbb{R}$ (`(⊥ : Subfield ℝ)`),
   - $t = 2$, $n = 0$,
   - $\alpha = 1 + \sqrt{2} \in \mathbb{R}^\times$,
   we have $\alpha^0 = 1 \in \mathbb{Q}$ and $[\mathbb{Q}(\alpha) : \mathbb{Q}] = 2$ (with minimal polynomial $x^2 - 2x - 1 \in \mathbb{Q}[x]$), whereas $\alpha^2 = 3 + 2\sqrt{2} \notin \mathbb{Q}$.

3. **Lean 4 formalization**:
   - `Papers.arxiv_2503_03461.Real.lemma_degree_of_radical_repaired` in `Papers/arxiv_2503_03461/Radicals.lean` (backed by `Real.pow_mem_of_finrank_adjoin_eq` in `PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean`) makes the paper's $\mathbb{N} = \mathbb{Z}_{\ge 1}$ convention explicit via `(hn : 0 < n)` and proves $(\alpha : \mathbb{R})^t \in K$ for all `K : Subfield ℝ`, `t n : ℕ`, and `α : ℝˣ`.
   - `Papers.arxiv_2503_03461.Real.not_lemma_degree_of_radical_unguarded` and `Papers.arxiv_2503_03461.Real.counterexample_degree_of_radical_at_zero` document the `n = 0` boundary behavior under Lean's `0 ∈ ℕ` convention using the witness $(K, t, n, \alpha) = (\perp, 2, 0, 1 + \sqrt{2})$.
   - Note that Proposition 3.3 (`Main.tex:194–197`) holds directly over Lean's `ℕ` including `0`, because in Lean `((0 : ℕ) : ℝ)⁻¹ = 0` gives $r^0 = 1$, adding at most the single integer `0` to a finite set.

## Source & Attribution

- **Title**: *Irrationality of the Length Spectrum*
- **Author(s)**: George Peterzil, Guy Sapire
- **Copyright**: Copyright © 2025 George Peterzil, Guy Sapire (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2503.03461v3 (`arXiv:2503.03461v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## File Inventory

### Paper Modules (`Papers/arxiv_2503_03461/`)
- [`Papers/arxiv_2503_03461.lean`](Papers/arxiv_2503_03461/): umbrella module exporting `Radicals` and `MainTheorem`.
- [`Radicals.lean`](Papers/arxiv_2503_03461/Radicals.lean): trace fields of matrix groups and `PSL(2, ℝ)`, real radical finiteness in finitely generated extensions of `ℚ`, Lemma 3.2 with explicit `0 < n` (and its `n = 0` boundary witness under Lean's `0 ∈ ℕ`), and Propositions 2.3, 3.1, and 3.3.
- [`MainTheorem.lean`](Papers/arxiv_2503_03461/MainTheorem.lean): bridges to non-elementary Fuchsian groups, diagonalizability and spectral `2 * Real.log |λ|` formula for hyperbolic translation length, Dal'Bo's non-arithmeticity theorem (Theorem 1.2), the main `ℚ`-linear independence theorem (Theorem 1.3) proved via the paper's trace-field + fractional-part + factorial argument, the joint `Fuchsian.sanovSubgroup` witness, and the elementary `zpowers (dilation 1)` sharpness witness.

### Library Prerequisites (`PaperLib/`)
- [`PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/FieldTheory/IntermediateField/FinGenExtension.lean): subextension finite generation, `GL(n, F)` trace fields, bounded-degree extensions, and real radical power membership (`Real.pow_mem_of_finrank_adjoin_eq` and `n = 0` boundary witness).
- [`PaperLib/NumberTheory/NumberField/RadicalFinGen.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/NumberField/RadicalFinGen.lean): finiteness of rational powers of bounded degree in finitely generated extensions of `ℚ` (via Dirichlet's unit theorem, unique factorization of ideals in `𝓞 L̃`, and Eisenstein's criterion in rational function fields).
- [`PaperLib/Analysis/Complex/Fuchsian/Sanov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/Fuchsian/Sanov.lean), [`NonElementary.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/Fuchsian/NonElementary.lean), [`LengthSpectrum.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/Fuchsian/LengthSpectrum.lean): the Sanov subgroup witness, classification and equivalences for non-elementary Fuchsian groups, projective trace fields in `PSL(2, F)`, spectral length characterization, quadraticity of `exp (ℓ / 2)` over trace fields, and a full proof (under standard Lean axioms) of Dal'Bo's non-arithmeticity theorem.

## Source Correspondence

| Source item (`Main.tex`) | Lean declaration(s) | Status |
|:--- |:--- |:--- |
| Non-elementary Fuchsian group (`Main.tex:86`) | `Papers.arxiv_2503_03461.Fuchsian.isNonElementary_fuchsian_iff_not_exists_isCyclic_finiteIndex` | Faithful |
| Definition 1.1: hyperbolic element, `ℓ(γ) = 2 log \|λ\|`, length spectrum `L(Γ)` (`Main.tex:88–90`) | `Papers.arxiv_2503_03461.Fuchsian.isHyperbolic_iff_ne_one_and_diagonalizable`, `Papers.arxiv_2503_03461.Fuchsian.translationLength_eq_two_mul_log_abs_eigenvalue`, `Papers.arxiv_2503_03461.Fuchsian.mem_lengthSpectrum_iff_spectral` | Faithful |
| Theorem 1.2: Dal'Bo's non-arithmeticity (`Main.tex:97–100`) | `Papers.arxiv_2503_03461.Fuchsian.nonArithmetic_lengthSpectrum`, `Papers.arxiv_2503_03461.Fuchsian.nonArithmetic_lengthSpectrum_of_isNonElementary` | Faithful / Generalizes |
| Theorem 1.3: main theorem (`Main.tex:106–109`) | `Papers.arxiv_2503_03461.Fuchsian.exists_linearIndependent_mem_lengthSpectrum`, `Papers.arxiv_2503_03461.Fuchsian.exists_linearIndependent_mem_lengthSpectrum_of_isNonElementary`, `Papers.arxiv_2503_03461.Fuchsian.exists_two_mem_lengthSpectrum_rat_relations` | Faithful / Generalizes |
| Definition 2.1: trace field `kΓ = ℚ({tr γ : γ ∈ Γ})` (`Main.tex:121–124`) | `Papers.arxiv_2503_03461.Matrix.GeneralLinearGroup.traceField_eq_adjoin_rat`, `Papers.arxiv_2503_03461.Matrix.ProjectiveSpecialLinearGroup.traceField_eq_adjoin_rat` | Faithful |
| Lemma 2.2: finitely generated trace field (`Main.tex:128–131`) | `Papers.arxiv_2503_03461.Matrix.GeneralLinearGroup.traceField_essFiniteType_of_fg`, `Papers.arxiv_2503_03461.Matrix.ProjectiveSpecialLinearGroup.traceField_essFiniteType_of_fg` | Faithful |
| Proposition 2.3: finitely many rational powers of degree `≤ 2` (`Main.tex:139–143`) | `Papers.arxiv_2503_03461.Fuchsian.finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType`, `Papers.arxiv_2503_03461.Fuchsian.finite_rpow_rat_finrank_le_two_of_traceField_essFiniteType_complex` | Generalizes |
| Proposition 3.1: no high root (`Main.tex:159–162`) | `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_mem_of_fg`, `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_mem_of_essFiniteType_rat` | Faithful / Generalizes |
| Lemma 3.2: degree of radical (`Main.tex:183–186`) | `Papers.arxiv_2503_03461.Real.lemma_degree_of_radical_repaired`, `Papers.arxiv_2503_03461.Real.counterexample_degree_of_radical_at_zero`, `Papers.arxiv_2503_03461.Real.not_lemma_degree_of_radical_unguarded` | Faithful (`0 < n` explicit; see `## Formalization Notes`) |
| Proposition 3.3: finitely many per degree (`Main.tex:194–197`) | `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_finrank_eq_of_fg`, `Papers.arxiv_2503_03461.Real.finite_rpow_rat_finrank_le_of_fg`, `Papers.arxiv_2503_03461.Real.finite_inv_nat_rpow_finrank_eq_of_essFiniteType_rat`, `Papers.arxiv_2503_03461.Real.finite_rpow_rat_finrank_le_of_essFiniteType_rat` | Faithful / Generalizes |
| Joint intended-domain witness & sharpness | `Papers.arxiv_2503_03461.Fuchsian.sanovSubgroup_joint_main_theorem_witness`, `Papers.arxiv_2503_03461.Fuchsian.not_exists_linearIndependent_mem_lengthSpectrum_zpowers_dilation_one` | Verified |

## Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2503_03461.Radicals Papers.arxiv_2503_03461.MainTheorem
lake exe module-system PaperLib Papers
lake exe axioms --module Papers.arxiv_2503_03461
```
