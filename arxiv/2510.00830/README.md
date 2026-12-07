# Structure Groups and Second Homology Groups of Linear Alexander Quandles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Adrien Clément, *"Structure groups and second homology groups of linear Alexander quandles"*, `arXiv:2510.00830v1` (`2025-10-01`).

## Formalization Notes

During formalization of Adrien Clément's *Structure groups and second homology groups of linear Alexander quandles* (`arXiv:2510.00830v1`, compiled `main.tex`), three statement discrepancies were identified in the compiled source. Each is formally refuted on genuine carriers satisfying all standing assumptions and paired with its adjusted formulation in the Lean modules.

### 1. Connectedness and the Isomorphism `K(X) ≅ H₂^Q(X)` (`main.tex:405-421`)

- **Compiled statement (`arXiv:2510.00830v1`, Section 2.3, lines 405–421)**:
  The proposition asserts that for any connected Alexander quandle `X = Al(M, T)`,
  `K(X) ≅ H₂^Q(X) ≅ Stab_{As(X)}(0) ∩ Ker(ε)`,
  and the proof (`main.tex:415`) replaces `ω⁻¹(Ker(1 - T)) ∩ Ker(ε)` with `ω⁻¹(0) ∩ Ker(ε)`.
- **Note**:
  Connectedness of `Al(M, T)` is equivalent to surjectivity of `1 - T : M → M` (`main.tex:397-403`). When `M` is infinite, surjectivity of `1 - T` does not imply injectivity of `1 - T`, so `Ker(1 - T)` can be nontrivial even when `Al(M, T)` is connected.
- **Counterexample (`SemidirectExtension.lean`)**:
  `Papers.arxiv_2510_00830.not_forall_isConnected_additive_extKernel_equiv_secondHomology` constructs `M = ℤ[1/2]/ℤ ⊂ ℚ/ℤ` (the Prüfer `2`-group) with automorphism `T(x) = 3x`. Since `1 - T = -2 · id` is surjective on `ℤ[1/2]/ℤ`, `Al(M, T)` is connected (`isConnected_twoPrimary_mulThree`); yet `sectionHomTwoPrimary` splits `extHom`, forcing `K(X)` to be trivial (`Subsingleton`), whereas `1/2 ∈ Ker(1 - T)` lifts via `e₀⁻¹ e_{1/2}` to a nontrivial element of `Stab_{As(X)}(0) ∩ Ker(ε) ≅ H₂^Q(X)`.
- **Amended statements (`SemidirectExtension.lean`)**:
  The isomorphism `Additive ↥(extKernel M T) ≃+ Quandle.SecondHomology (Quandle.AddAlexander M T)` holds whenever `Al(M, T)` is connected and `id - T` is injective (`additiveExtKernelEquivSecondHomologyOfIsConnected`), and in particular when `M` is finite (`additiveExtKernelEquivSecondHomologyOfIsConnectedOfFinite`) or `Al(M, T)` is faithful (`additiveExtKernelEquivSecondHomologyOfIsConnectedOfIsFaithful`).

### 2. Torsion Summand in the Main Second-Homology Theorem (`main.tex:182-187, 939-971`)

- **Compiled statement (`arXiv:2510.00830v1`, Introduction lines 182–187 and Section 4.2 lines 939–944, 968)**:
  For a linear Alexander quandle `X = Al(ℤ_n, T)` (`n > 0`) with `m` orbits, both theorems write
  `H₂^Q(X) ≅ ℤ^{(m - 1)m} ⊕ [gcd(m, n/m) ℤ_n]^m`.
- **Note**:
  At `main.tex:967`, the pullback reduction correctly yields `ℤ^{m - 1} ⊕ ((n/m) ℤ_n ∩ m ℤ_n)`. Since `a ℤ_n ∩ b ℤ_n = lcm(a, b) ℤ_n` and `lcm(m, n/m) = n / gcd(m, n/m)` (using `m ∣ n`), the intersection `(n/m) ℤ_n ∩ m ℤ_n` is `(n / gcd(m, n/m)) ℤ_n ≅ ℤ_{gcd(m, n/m)}` of cardinality `gcd(m, n/m)`. Line `main.tex:968` instead writes `gcd(m, n/m) ℤ_n`, which has cardinality `n / gcd(m, n/m) = lcm(m, n/m)`.
- **Counterexamples (`SecondHomology.lean`)**:
  - `Papers.arxiv_2510_00830.erratum_main_thm_counterexample_three`: for `n = 3` and `T = -id` (`AddEquiv.neg (ZMod 3)`), `1 - T = 2` is invertible mod `3`, so `m = 1` and `H₂^Q(X)` has cardinality `1`, whereas `[gcd(1, 3) ℤ_3]^1 = ℤ_3` has cardinality `3`.
  - `Papers.arxiv_2510_00830.erratum_main_thm_counterexample_six`: for `n = 6` and `T = -id` (`AddEquiv.neg (ZMod 6)`), `m = 2`, `n/m = 3`, `gcd(2, 3) = 1`, and `H₂^Q(X) ≃+ ℤ²` is torsion-free, whereas `[gcd(2, 3) ℤ_6]^2 = ℤ_6²` contains nonzero `3`-torsion elements.
  (See also `LinearPullback.lean`, `not_nonempty_addEquiv_zmultiples_gcd`.)
- **Amended statements (`SecondHomology.lean`)**:
  `secondHomology_addEquiv_prod_subgroup` gives
  `Quandle.SecondHomology (Quandle.AddAlexander (ZMod n) T) ≃+ (Fin ((m - 1) * m) → ℤ) × (Fin m → ↥((oneSubHom T).ker ⊓ (oneSubHom T).range))`,
  and `secondHomology_addEquiv_prod_zmod` gives
  `Quandle.SecondHomology (Quandle.AddAlexander (ZMod n) T) ≃+ (Fin ((m - 1) * m) → ℤ) × (Fin m → ZMod (Nat.gcd m (n / m)))`.

### 3. Omitted `T ≠ id` and Free Summand in Examples 1–3 (`main.tex:973-984`)

- **Compiled statement (`arXiv:2510.00830v1`, Section 4.2, Example lines 973–984)**:
  1. Example 1 (`main.tex:976-977`) states that for prime `n = p`, `1 - T` is invertible and `H₂^Q(X) = {0}`.
  2. Example 2 (`main.tex:978-980`) states that for distinct primes `n = pq`, if `1 - T` is not invertible then `m ∈ {p, q}`, and if `m = p` then `H₂^Q(X) = {0}`.
  3. Example 3 (`main.tex:981-982`) states that for `n = p²` (`p` prime), if `1 - T` is not invertible then `m = p` and `H₂^Q(X) ≅ ℤ^{(p-1)p} ⊕ (ℤ_p)^p`.
- **Discrepancies**:
  - All three examples omit the hypothesis `T ≠ id`: when `T = id`, `1 - T = 0` is never invertible and `m = n`.
  - In Example 2, even when `T ≠ id` and `1 - T` is not invertible (so `m ∈ {p, q}` and `gcd(m, n/m) = 1`), only the torsion summand of `H₂^Q(X)` vanishes; the free summand `ℤ^{(m-1)m}` has rank `(p-1)p ≥ 2` (or `(q-1)q ≥ 2`), so `H₂^Q(X)` is infinite rather than `{0}`.
- **Counterexamples (`SecondHomology.lean`)**:
  - `Papers.arxiv_2510_00830.erratum_example_one_counterexample`: `n = 2`, `T = id` (`AddEquiv.refl (ZMod 2)`) yields `Nontrivial (Quandle.SecondHomology _)`.
  - `Papers.arxiv_2510_00830.erratum_example_two_counterexample_id`: `n = 6`, `T = id` has `¬ Function.Bijective (oneSubHom T)`, `m = 6 ∉ {2, 3}`, and `Nontrivial (Quandle.SecondHomology _)`.
  - `Papers.arxiv_2510_00830.erratum_example_two_counterexample_neg`: `n = 6`, `T = -id` (`AddEquiv.neg (ZMod 6)`) satisfies `T ≠ id`, `¬ Function.Bijective (oneSubHom T)`, and `m = 2`, yet `Quandle.SecondHomology _` is infinite (`≃+ ℤ²`).
  - `Papers.arxiv_2510_00830.erratum_example_three_counterexample`: `n = 4`, `T = id` has `¬ Function.Bijective (oneSubHom T)` and `m = 4 ≠ 2`.
- **Amended statements (`SecondHomology.lean`)**:
  `example_prime_secondHomology_subsingleton` (`T ≠ id`), `example_two_primes_secondHomology_torsionFree` (`example_two_primes_secondHomology_no_torsion` for `T ≠ id`, `¬ Function.Bijective (oneSubHom T)`, plus `example_two_primes_secondHomology_bijective`), and `example_prime_sq_secondHomology` (`T ≠ id`, `¬ Function.Bijective (oneSubHom T)`).

## Source & Attribution

- **Title**: *Structure groups and second homology groups of linear Alexander quandles*
- **Author(s)**: Adrien Clément
- **Copyright**: Copyright © 2025 Adrien Clément (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00830 (`arXiv:2510.00830v1`); `arXiv math.GR (2025)`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, and examples from `main.tex` (compiled lines 1–988 up to `\end{document}`) are formalized and machine-checked **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero additional axioms and zero open-conjecture hypotheses**:

- Eisermann's orbit-stabilizer formula for second quandle homology (Theorem `thm:eisermann`, `main.tex:159-166`) is proved directly under standard Lean axioms in [`PaperLib/Algebra/Quandle/Homology.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/Homology.lean) as `Quandle.eisermannSecondHomologyEquiv`.
- Lebed–Vendramin's finite-rack centrality of generator powers (Proposition `prop:centralitepuissance`, `main.tex:803-806`) and the general enveloping-group abelianization isomorphism are proved directly under standard Lean axioms in [`PaperLib/Algebra/Quandle/EnvelopingOrbit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/EnvelopingOrbit.lean) as `Rack.toEnvelGroup_pow_orderOf_mem_center`, `Rack.toEnvelGroup_pow_eq_of_mem_orbit`, and `Rack.abelianizationEnvelGroupEquivPi`.
- Statement discrepancies discovered during formalization—concerning the connected isomorphism `K(X) ≅ H₂^Q(X)` for infinite Alexander quandles (`main.tex:405-421`), the torsion summand in the main homology formula (`main.tex:185, 942, 968`), and Examples 1–3 (`main.tex:973-984`)—are documented alongside their adjusted formulations and compiling counterexamples in `## Formalization Notes`. Note also that `main.tex:177` contains a minor typographical slip `(Ab(g), ε(g))` in the display of `u`, whereas `main.tex:179` and `thm:normalform` (`main.tex:749`) give the intended map `(Ab(g), ω(g))` formalized as `normalFormHom`.

## Module Map

### Paper Modules (`Papers.arxiv_2510_00830`)

- [`Papers/arxiv_2510_00830.lean`](Papers/arxiv_2510_00830/): Root barrel importing all five paper modules.
- [`SemidirectExtension.lean`](Papers/arxiv_2510_00830/SemidirectExtension.lean) (Section 2, `main.tex:189-421`): Construction and arithmetic of the right semidirect product `ℤ ⋉ M` (`RightSemidirect`), surjective central extension `extHom : As(Al(M, T)) →* ℤ ⋉ M` with weight 1-cocycle `weight`, injectivity of generators (`asGen_injective`), center/stabilizer characterization (`iInf_envelStabilizer_eq_center`), stabilizer-kernel identification (`envelStabilizer_inf_ker_eq_comap`), orbit-power formulas for `Quandle.SecondHomology`, orbit-coset equivalence (`orbitQuotientEquivCosets`), connectedness criterion, sharp conditions for `K(X) ≅ H₂^Q(X)`, and the Prüfer 2-group counterexample `not_forall_isConnected_additive_extKernel_equiv_secondHomology`.
- [`LinearPullback.lean`](Papers/arxiv_2510_00830/LinearPullback.lean) (Section 4 algebraic ingredients, `main.tex:725-729, 939-971`): Subgroup classification of `Im(1 - T) = mℤ_n` and `Ker(1 - T) = (n/m)ℤ_n` in `ZMod n` (`NeZero n`), cyclic identification `kerInfRangeEquivZMod` of `Ker(1 - T) ∩ Im(1 - T)` with `ZMod (Nat.gcd m (n / m))`, algebraic fiber product `homPullback`, triangular shear `weightBarShearEquiv`, and Bézout pullback reduction `weightBarPullbackEquiv`.
- [`ExtensionCocycle.lean`](Papers/arxiv_2510_00830/ExtensionCocycle.lean) (Section 3, `main.tex:423-719`): Set-theoretic section `secMap` (`s(k, a) = e_0^{k-1} e_a`), central 2-cocycle `cocycle`, all six identities of `thm:propphi` and `equivariancedegre1`, kernel generation `extKernel_eq_closure_range_cocycle`, conjugation compatibility (`secMap_conj`, `secMap_conj_one`), degree-0 restriction `cocycleZero`, and bi-additivity and skew-symmetry of the commutator pairing `commCocycle` (`λ`).
- [`NormalForm.lean`](Papers/arxiv_2510_00830/NormalForm.lean) (Section 4.1 & Intro Theorem 2, `main.tex:173-180, 720-867`): Explicit orbit bijections `linearOrbitEquivZMod`/`linearOrbitEquivFin`, abelianization `abelianizationLinearEquiv : As(Al(ZMod n, T))_Ab ≃* Multiplicative (Fin m → ℤ)`, collapse of `commCocycle` on `ZMod n` and linear shift relation `asGen_mul_asGen_shift` (`relationlinear`), centrality of generator powers (`genOrder`, `asGen_pow_genOrder_mem_center`), normal-form rewriting `exists_normalFormWord`, injectivity `normalFormHom_injective` of `u = (Ab, ω)`, explicit geometric-sum weight formula `weight_normalFormWord`, and orbit-projection compatibility `castHom_weight_eq_sum_abVec`.
- [`SecondHomology.lean`](Papers/arxiv_2510_00830/SecondHomology.lean) (Section 4.2 & Intro Theorem 3, `main.tex:182-187, 868-984`): Abelianity of `Ker(ε)` (`kerDeg_isMulCommutative`), pullback square `existsUnique_weightBar` and `kerDeg_addEquiv_pullback`, pullback homology formula `secondHomology_addEquiv_pi_pullback` (`cor:H2`), repaired Main Theorem (`secondHomology_addEquiv_prod_subgroup` and `secondHomology_addEquiv_prod_zmod`), repaired Examples 1–3, and compiling counterexamples for the formalization notes.

### Supporting Upstream Modules

- [`PaperLib/Algebra/Quandle/Homology.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/Homology.lean): Rack and quandle chain complexes in degrees 2–3, `Quandle.SecondHomology`, functoriality, cohomology pairing, and proof of Eisermann's theorem (`Quandle.eisermannSecondHomologyEquiv`).
- [`PaperLib/Algebra/Quandle/EnvelopingOrbit.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Algebra/Quandle/EnvelopingOrbit.lean): General enveloping-group abelianization (`Rack.abelianizationEnvelGroupEquivPi`) and finite-rack centrality/orbit invariance of inner-automorphism powers (`Rack.toEnvelGroup_pow_orderOf_mem_center`, `Rack.toEnvelGroup_pow_eq_of_mem_orbit`).

## Verification

Verified under `Lean v4.36.0` (`lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2510_00830'`, and `lake exe axioms --module 'Papers.arxiv_2510_00830'`) with zero `sorry`s, zero warnings, and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
