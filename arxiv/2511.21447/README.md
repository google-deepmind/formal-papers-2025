# Formalization of *A Laplacian System With Sign-Changing Weight Function* (`arXiv:2511.21447v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All line numbers below refer to the compiled LaTeX source `Kazemipoor,Ebrahimi.tex` of Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi, *A Laplacian System With Sign-Changing Weight Function*, `arXiv:2511.21447v1` (lines 1–481).

### 1. Strict Positivity vs. Nontrivial Nonnegative Solutions Under Sign-Changing Weights

- **Source locations**: Section 1 (lines 86–87, and Theorem 1.1 lines 121–125) and Section 3 (Theorem 3.1 lines 394–396, Theorem 3.2 lines 424–426, and proof of Theorem 1.1 lines 429–436).
- **Source statement**: After obtaining nontrivial nonnegative weak solutions `(u_0^±, v_0^±) = (|u_0^±|, |v_0^±|) ∈ M^±_{λ,μ}` with `u_0^± ≥ 0, v_0^± ≥ 0` in `Ω`, the paper invokes Trudinger's Harnack inequality (N. S. Trudinger, *On Harnack type inequalities and their application to quasilinear elliptic equations*, Comm. Pure Appl. Math. **20** (1967), 721–747; cited as `[6]` / `[21]`) to conclude that `u_0^± > 0` and `v_0^± > 0` strictly everywhere in `Ω`.
- **Note**: Under the paper's standing assumptions `1 < q < p < r + s < p^*` and sign-changing continuous weights `f, g, h ∈ C(closure Ω)` (`f± ≢ 0, g± ≢ 0, h± ≢ 0`), Trudinger's Harnack inequality does not apply across the negative-weight region `{x ∈ Ω | λ f(x) < 0}`, because the sublinear power `λ f(x) |u|^{q-2} u` has exponent `q - 1 < p - 1` and acts as a strong absorption term near `u = 0`. Consequently, nontrivial nonnegative weak solutions of `(E_{λ,μ})` can develop a **dead core** `{x ∈ Ω | u(x) = 0}` with nonempty interior and fail to be strictly positive in `Ω`.
- **Formalized resolution and counterexample**:
  - In `Papers/arxiv_2511_21447/Multiplicity.lean`, Theorems 3.1, 3.2, and 1.1 (`exists_nonneg_solution_nehariPlus`, `exists_nonneg_solution_nehariMinus`, `exists_two_distinct_nonneg_solutions`, and `exists_two_distinct_nonneg_solutions_p2_singleParam`) are formalized for **nontrivial nonnegative** weak solutions (`(u_0^±, v_0^±) ≠ (0, 0)`, `0 ≤ u_0^±` a.e., `0 ≤ v_0^±` a.e. in `Ω`).
  - In `Papers/arxiv_2511_21447/PositivityAndErrata.lean`, `exists_nonneg_weakSolution_with_deadCore` constructs an explicit 1D `C²` compactly supported weak solution `uv₀ = (u₀, u₀)` on `Ω = (-2, 2)` for `p = 4, q = 2, r = s = 5, λ = μ = 1` with continuous sign-changing weights `f(x) = g(x)` and `h(x) = 2 cos(π x)` (`f± ≢ 0, g± ≢ 0, h± ≢ 0` on `Ω`), where `u₀(x) = max(1 - x^2, 0)^3` is nontrivial (`u₀(0) = 1`) and nonnegative (`0 ≤ u₀`), satisfies `IsWeakSolutionSystem f g h 4 2 5 5 1 1 uv₀`, and vanishes identically on the open subset `{x ∈ (-2, 2) | 1 < |x|}` of `Ω`; `not_forall_strictlyPositive_of_nonneg_weakSolution` formalizes the resulting refutation of the general strict-positivity claim.

### 2. Minor Typographical Discrepancies in Compiled LaTeX

1. **Exponent range `p ∈ (1, p^*)` (Section 1, line 115)**:
   - Line 115 writes *"for `p ∈ (1, p^*)`"*, whereas `p^* = pN / (N - p)` (for `N > p`) or `p^* = ∞` (for `N ≤ p`) is defined on lines 90–91 in terms of `p` and is always strictly greater than `p` whenever `1 < p`. All Lean theorems use the exact hypothesis `(hp : 1 < p)` together with `IsSubcriticalExponent N p (r + s)` (`r + s < p^*`).
2. **Leading `β` factor in the coupling terms of `(E_λ)` (lines 47–49, 70–71, 214–215, 280–282)**:
   - The display equations for `(E_λ)` write `β (α/(α+β)) b(x) |u|^{α-2} u |v|^β` and `β (β/(α+β)) b(x) |u|^α |v|^{β-2} v`, whereas the Nehari identity `(2.1)` (lines 190–192) and Euler functional `J_λ` (lines 198–204) match `(E_{λ,μ})` at `p = 2, f = g = a, h = b, μ = λ, r = α, s = β` (coefficients `α/(α+β)` and `β/(α+β)` without the extra leading `β`). `exists_two_distinct_nonneg_solutions_p2_singleParam` formalizes `(E_λ)` as the exact `p = 2, μ = λ` specialization of `(E_{λ,μ})`.
3. **Sign of `(q - 2)` in the `p = 2` explicit lower bound (Section 2, lines 289 and 292)**:
   - For `1 < q < 2 < α + β`, the factor `(q - 2)` in the numerator of the explicit lower bound on lines 289 and 292 has the opposite sign to `(2 - q) > 0` (making the written expression negative rather than positive when `a` is nontrivial). In `NehariManifold.lean`, `energyJ_p2_coercive_and_bddBelow` proves the exact coercivity inequality `J_{λ,λ}(u, v) ≥ C ‖(u, v)‖^2 - D ‖(u, v)‖^q` (`C > 0, 1 < q < 2`) and `BddBelow (J_{λ,λ} '' M_{λ,λ})`.
4. **Sobolev constant exponent sign in Lemma 2.4 (Section 2, line 268)**:
   - Line 268 writes `S_{r+s}^{(r+s)/p}` in the denominator inside the parenthesized expression (equivalent to `S_{r+s}^{-(r+s)/p}` in the numerator, matching `S_l^{-l/p}` on line 145). `exists_threshold_nehariZero_eq_empty` (`NehariManifold.lean`) establishes the positive lower bound on `pGradNorm p uv` using `coupled_abs_integral_le_bestSobolevConst`.
5. **Unresolved cross-reference in the proof of Theorem 3.1 (Section 3, line 355)**:
   - Line 355 contains an unresolved LaTeX cross-reference (`maintheorem4 (ii)`) instead of referencing Lemma 2.2 (on coercivity and boundedness below of `J_{λ,μ}` on `M_{λ,μ}`), which is applied in `SPlusCompactness.lean` (`exists_subseq_tendsto_of_bounded_ps`) and `Multiplicity.lean` (`exists_nonneg_solution_nehariPlus`).

## Source & Attribution

- **Title**: *A Laplacian System With Sign-Changing Weight Function*
- **Authors**: Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi
- **Copyright**: Copyright © 2025 Seyyed Sadegh Kazemipoor and Hadiseh Ebrahimi (retained by the author(s) under the license below)
- **Source**: <https://arxiv.org/abs/2511.21447> (`arXiv:2511.21447v1`, `Kazemipoor,Ebrahimi.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source paper is licensed without warranties of any kind (see Section 5 of <https://creativecommons.org/licenses/by/4.0/legalcode>); this Lean 4 formalization is likewise provided as-is without warranties.
- **Modifications / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2511_21447.lean` and `Papers/arxiv_2511_21447/*.lean`, together with `README.md`, constitute an AI-generated formalization adapted from `arXiv:2511.21447v1`, translating the mathematical definitions, lemmas, propositions, theorems, and proofs into Lean 4 (with formalization notes and a counterexample in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Notes

- **Mathematical Scope**: All compiled variational definitions, lemmas, propositions, and multiplicity theorems of `Kazemipoor,Ebrahimi.tex` (Sections 1–3, lines 1–481) are formalized on `W = W^{1,p}_0(Ω, m) × W^{1,p}_0(Ω, m)` for any bounded nonempty open domain `Ω ⊂ ℝ^N` (`N ≥ 1`), any additive Haar measure `m`, exponents `1 < q < p < r + s < p^*` with `r > 1, s > 1` (strictly generalizing the paper's `r > p, s > p` at line 90, while `PositivityAndErrata.lean` uses `p = 4, r = 5, s = 5` satisfying `r > p, s > p`), and continuous weights `f, g, h ∈ C(closure Ω)`. In `Multiplicity.lean`, `exists_nonneg_solution_nehariPlus` requires only `f± ≢ 0` on `Ω`, `exists_nonneg_solution_nehariMinus` requires only `h⁺ ≢ 0` on `Ω`, `exists_two_distinct_nonneg_solutions` requires only `f± ≢ 0` and `h⁺ ≢ 0` on `Ω`, and `exists_two_distinct_nonneg_solutions_p2_singleParam` requires only `a± ≢ 0` and `b⁺ ≢ 0` on `Ω`, strictly generalizing the paper's full sign-changing hypotheses `f±, g±, h± ≢ 0` (which appear explicitly in the dead-core counterexample `PositivityAndErrata.lean`).
- **Nonnegative vs. Strictly Positive Solutions (`## Formalization Notes`)**: Theorems 3.1, 3.2, and 1.1 are formalized for **nontrivial nonnegative** weak solutions `(u_0^±, v_0^±) ∈ M^±_{λ,μ}` (`u_0^± ≥ 0, v_0^± ≥ 0` a.e. in `Ω`, `(u_0^±, v_0^±) ≠ (0, 0)`). As documented in `## Formalization Notes` and formalized in `Papers.arxiv_2511_21447.exists_nonneg_weakSolution_with_deadCore` and `Papers.arxiv_2511_21447.not_forall_strictlyPositive_of_nonneg_weakSolution`, the paper's additional step concluding strict positivity (`u > 0, v > 0` everywhere in `Ω`) from Trudinger's Harnack inequality does not hold in general under sign-changing weights when `1 < q < p` because the sublinear term `λ f(x) |u|^{q-2} u` acts as strong absorption (`q - 1 < p - 1`) on `{λ f < 0}` and can produce a compactly supported dead core.

## Module Structure

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2511_21447.lean` | Public root export re-exporting all ten submodules |
| `Papers/arxiv_2511_21447/SobolevFramework.lean` | Product space `SystemSobolevSpace`, gradient norms, `IsSubcriticalExponent`, best Sobolev constant `S_l > 0`, weak solutions `IsWeakSolutionSystem`, `energyJ`, `nehariPsi`, `nehariDerivSelf`, `M_{λ,μ} = M^+_{λ,μ} ∪ M^0_{λ,μ} ∪ M^-_{λ,μ}`, `α^±_{λ,μ}`, identities `(1)`–`(2)` |
| `Papers/arxiv_2511_21447/NemytskiiCalculus.lean` | `C¹` Fréchet calculus and Krasnoselskii `Lᵖ` continuity for `p`-Dirichlet energy and weighted single/coupled power integrals, plus abstract Nehari multiplier estimate |
| `Papers/arxiv_2511_21447/FrechetCalculus.lean` | `C¹` Fréchet derivatives `energyJDerivL` and `nehariPsiDerivL`, Euler homogeneity identities, and critical-point equivalence (`fderiv_energyJ_eq_zero_iff`) |
| `Papers/arxiv_2511_21447/NehariManifold.lean` | Lemma 2.1, Lemma 2.2, Lemma 2.3, Lemma 2.4, Theorem 2.5, and Corollary 2.6 (including the semilinear `p = 2` coercivity results) |
| `Papers/arxiv_2511_21447/NehariBranches.lean` | Fibering-map nonemptiness of `M^+_{λ,μ}` and `M^-_{λ,μ}`, `α^+_{λ,μ} < 0`, and quantitative radial non-degeneracy |
| `Papers/arxiv_2511_21447/PalaisSmaleBounds.lean` | Uniform Fréchet-derivative operator-norm bound (`exists_bound_norm_fderiv_nehariPsi`), continuity of `nehariDerivSelf`, and Poincaré norm bound (`norm_le_of_pGradNorm_le`) |
| `Papers/arxiv_2511_21447/PalaisSmale.lean` | Lemma 2.7 constructing minimizing Palais–Smale sequences in `M^+_{λ,μ}` and `M^-_{λ,μ}` via Ekeland's variational principle |
| `Papers/arxiv_2511_21447/SPlusCompactness.lean` | Subsequential strong convergence of bounded Palais–Smale sequences via Rellich–Kondrachov compactness and the `(S_+)` monotonicity inequality for `-Δ_p` |
| `Papers/arxiv_2511_21447/Multiplicity.lean` | Stampacchia modulus symmetry (`w1p0Abs`, `systemAbs`), Theorem 3.1, Theorem 3.2, and Theorem 1.1 (for `(E_{λ,μ})` and `(E_λ)`) |
| `Papers/arxiv_2511_21447/PositivityAndErrata.lean` | Explicit 1D `C²` compactly supported dead-core weak solution (`exists_nonneg_weakSolution_with_deadCore`) and strict-positivity refutation (`not_forall_strictlyPositive_of_nonneg_weakSolution`) |

## Source-to-Lean Correspondence

- **Best Sobolev constant & energy/Nehari setup (Section 2, lines 132–184)**:
  - `S_l > 0` and `(∫ |u|^l + ∫ |v|^l) ≤ S_l^{-l/p} ‖(u, v)‖^l`: `bestSobolevConst`, `bestSobolevConst_pos`, `integral_rpow_add_le_bestSobolevConst`.
  - Weak solution of `(E_{λ,μ})`: `IsWeakSolutionSystem`, `isWeakSolutionSystem_iff`.
  - Energy functional `J_{λ,μ}`, Nehari functional `ψ_{λ,μ}`, and radial derivative `⟨ψ'_{λ,μ}(u, v), (u, v)⟩`: `energyJ`, `nehariPsi`, `nehariDerivSelf`, `nehariDerivSelf_eq_of_mem_nehariManifold`, `nehariDerivSelf_eq_sub_coupled`, `nehariDerivSelf_eq_sub_singlePower`.
  - Nehari manifold decomposition `M_{λ,μ} = M^+_{λ,μ} ∪ M^0_{λ,μ} ∪ M^-_{λ,μ}` and infima `α^±_{λ,μ}`: `nehariManifold`, `nehariPlus`, `nehariZero`, `nehariMinus`, `alphaPlus`, `alphaMinus`.
- **Lemma 2.1 (Section 2, lines 208–224)**:
  - `isWeakSolutionSystem_of_nehari_localMin` (`NehariManifold.lean`).
- **Lemma 2.2 (Section 2, lines 225–238)**:
  - `energyJ_ge_of_mem_nehariManifold`, `energyJ_coercive_on_nehariManifold`, `bddBelow_energyJ_on_nehariManifold` (`NehariManifold.lean`).
- **Lemma 2.3 (Section 2, lines 239–252)**:
  - `nehariPlus_singlePower_pos`, `nehariZero_singlePower_and_coupled_pos`, `nehariMinus_coupled_pos` (`NehariManifold.lean`).
- **Lemma 2.4 (Section 2, lines 253–275)**:
  - `exists_threshold_nehariZero_eq_empty` (`NehariManifold.lean`).
- **Theorem 2.5 & Corollary 2.6 (semilinear `p = 2` specialization, lines 276–310)**:
  - `energyJ_p2_coercive_and_bddBelow`, `exists_threshold_nehariZero_p2_eq_empty` (`NehariManifold.lean`).
- **Lemma 2.7 (Section 2, lines 319–328)**:
  - `exists_ps_seq_nehariPlus`, `exists_ps_seq_nehariMinus` (`PalaisSmale.lean`).
- **Theorem 3.1 (Section 3, lines 337–397)**:
  - `exists_nonneg_solution_nehariPlus` (`Multiplicity.lean`).
- **Theorem 3.2 (Section 3, lines 398–427)**:
  - `exists_nonneg_solution_nehariMinus` (`Multiplicity.lean`).
- **Theorem 1.1 (lines 121–125 & 429–436, plus `(E_λ)` in lines 69–88)**:
  - `exists_two_distinct_nonneg_solutions`, `exists_two_distinct_nonneg_solutions_p2_singleParam` (`Multiplicity.lean`).
