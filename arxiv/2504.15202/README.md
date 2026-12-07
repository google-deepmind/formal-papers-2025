# Extending the ElGamal Cryptosystem to the Third Group of Units of $\mathbb{Z}_n$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of Jana Hamza, Mohammad EL Hindi, Seifeddine Kadri, Therrar
Kadri, and Yahya Awad, *"Extending the ElGamal Cryptosystem to the Third Group of Units of
$\mathbb{Z}_n$"* (`arXiv:2504.15202v1`).

## Formalization Notes

All references below are to the compiled LaTeX source
`final_bs_paper.tex`
of Jana Hamza, Mohammad EL Hindi, Seifeddine Kadri, Therrar Kadri, and Yahya Awad,
*Extending the ElGamal Cryptosystem to the Third Group of Units of $\Z_{n}$*
(`arXiv:2504.15202v1`).

---

### 1. Fixed-Base Generator Characterization Proof Step (Section 3, lines 504–524)

#### Compiled Source Location
`final_bs_paper.tex`, Section 3 (*Construction Of $U^{3}(\mathbb{Z}_{n})$*),
second theorem and its proof (`arXiv:2504.15202v1`, lines 504–524):
- **Statement**: *"Let $g$ be a generator of $U^{3}(\mathbb{Z}_{n})$. Then $g$ has the form
  $g_{1}^{g_{2}^{g_{3}}(\bmod \varphi (n))}(\bmod n)$, where $g_{1}$, $g_{2}$, and $g_{3}$ are the
  generators of $U(\mathbb{Z}_{n})$, $U(\mathbb{Z}_{\varphi (n)})$, and
  $U(\mathbb{Z}_{\varphi (\varphi (n))})$ respectively."*
- **Proof step** (lines 509–513): *"Moreover, if $U^{3}(\mathbb{Z}_{n})$ is cyclic of generator
  $g$, then $\mathbb{Z}_{\varphi (\varphi (\varphi (n)))}$ is cyclic of generator $f(g)$.
  However, $(\mathbb{Z}_{\varphi (\varphi (\varphi (n)))},+)$ is cyclic of generator $1$, then
  $f(g)=1$."*

#### Note
For fixed primitive root units $(g_1, g_2, g_3)$ across the three levels of the totient tower and
the associated isomorphism $f = \log_{g_3} \circ \log_{g_2} \circ \log_{g_1} \colon U^3(\mathbb{Z}_n)
\xrightarrow{\sim} (\mathbb{Z}_{\varphi(\varphi(\varphi(n)))}, +)$, a generator $g$ of
$U^3(\mathbb{Z}_n)$ maps to a generator $f(g)$ of $(\mathbb{Z}_M, +)$ where
$M = \varphi(\varphi(\varphi(n)))$. When $M > 2$, $(\mathbb{Z}_M, +)$ has $\varphi(M) > 1$
generators—namely every unit residue class $k \in (\mathbb{Z}_M)^\times$—so $f(g)$ need not equal
$1 \bmod M$, and $g$ need not equal $g_1^{g_2^{g_3} \bmod \varphi(n)} \bmod n$ for that same fixed
$g_3$.

#### Compiling Lean Counterexample
In [`Papers/arxiv_2504_15202/ElGamalU3.lean`](Papers/arxiv_2504_15202/ElGamalU3.lean), on the paper's own Section 4
example modulus $n = 81 = 3^4$ ($\varphi(81) = 54$, $\varphi(54) = 18$, $\varphi(18) = 6$) with the
paper's fixed primitive root units $g_1 = 2 \in (\mathbb{Z}_{81})^\times$,
$g_2 = 5 \in (\mathbb{Z}_{54})^\times$, and $g_3 = 5 \in (\mathbb{Z}_{18})^\times$:
- [`Papers.arxiv_2504_15202.theorem_two_fixed_bases_counterexample_n81`](Papers/arxiv_2504_15202/ElGamalU3.lean#L720-L744)
  proves that $g = 77 \in U^3(\mathbb{Z}_{81})$ generates $U^3(\mathbb{Z}_{81})$
  (`Subgroup.zpowers ex2SeventySeven = ⊤`), yet relative to $(2, 5, 5)$ its iterated discrete
  logarithm is $f(77) = 5 \neq 1$ in $\mathbb{Z}_6$, so
  $77 \neq 2^{5^5 \bmod 54} \bmod 81 = 50$, and instead $77 = 50^5$ in $U^3(\mathbb{Z}_{81})$.

#### Sharp Amended Statements
1. **Fixed-base characterization**: Relative to any fixed triple of primitive root units
   $(g_1, g_2, g_3)$, an element $g \in U^3(\mathbb{Z}_n)$ generates $U^3(\mathbb{Z}_n)$ if and
   only if $f(g) \in (\mathbb{Z}_{\varphi(\varphi(\varphi(n)))})^\times$, in which case
   $g = \bigl(g_1^{g_2^{g_3} \bmod \varphi(n)}\bigr)^{f(g)} \bmod n$:
   - [`Papers.arxiv_2504_15202.u3_generator_fixed_bases_char`](Papers/arxiv_2504_15202/ConstructionU3.lean#L460-L467)
   - [`ZMod.isUnit_thirdDlog_of_zpowers_eq_top`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/IteratedUnits/ThirdUnits.lean#L550-L567)
   - [`ZMod.thirdDlog_eq_one_of_zpowers_eq_top_of_totient_le_two`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/IteratedUnits/ThirdUnits.lean#L579-L591)
     (proving that $f(g) = 1$ holds unconditionally whenever $\varphi(\varphi(\varphi(n))) \le 2$,
     such as at $n = 11$).
2. **Existential third-level generator representation**: Allowing $g_3$ to vary over generators of
   $U(\mathbb{Z}_{\varphi(\varphi(n))})$, every generator $g$ of $U^3(\mathbb{Z}_n)$ equals
   $g_1^{g_2^{g_3'} \bmod \varphi(n)} \bmod n$ for $g_3' = \log_{g_2}(\log_{g_1} g) = g_3^{f(g)}$
   (at $n = 81$ and $g = 77$, taking $g_3' = 5^5 \bmod 18 = 11$ yields
   $2^{5^{11} \bmod 54} \bmod 81 = 2^{29} \bmod 81 = 77$):
   - [`Papers.arxiv_2504_15202.u3_generator_form`](Papers/arxiv_2504_15202/ConstructionU3.lean#L432-L455)
   - [`ZMod.exists_generator_eq_u3Generator`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/IteratedUnits/ThirdUnits.lean#L531-L545)

---

### 2. Non-Closure of $U^3(\mathbb{Z}_n)$ Under $\oplus$ (Section 3, Definition 1(1), lines 527–535)

#### Compiled Source Location
`final_bs_paper.tex`, Section 3 (*Construction Of $U^{3}(\mathbb{Z}_{n})$*),
Definition 1 (`arXiv:2504.15202v1`, lines 527–535):
*"The operations in $(U^{3}(\mathbb{Z}_{n}),\oplus,\otimes)$ are defined as follows:
1. $x\oplus y=x^{\log_{r}y}\bmod n$, where $r$ is the generator of $U({\mathbb{Z}_{n}})$.
2. $x\otimes y= f^{-1}(f(x)+f(y))$.
3. $x^{n}=f^{-1}(nf(x))$."*

#### Note
While $U^3(\mathbb{Z}_n)$ is closed under $\otimes$ (which makes $(U^3(\mathbb{Z}_n), \otimes)$ a
commutative group isomorphic to $(\mathbb{Z}_{\varphi(\varphi(n))})^\times$), $U^3(\mathbb{Z}_n)$ is
not closed under $\oplus$ in general. For $x, y \in U^3(\mathbb{Z}_n)$ with $r = g_1$,
$\log_{g_1}(x \oplus y) = \log_{g_1}(x) \cdot \log_{g_1}(y) \in (\mathbb{Z}_{\varphi(n)})^\times$,
so $x \oplus y \in U^2(\mathbb{Z}_n)$, whereas
$\log_{g_2}(\log_{g_1}(x \oplus y)) = \log_{g_2}(\log_{g_1} x) + \log_{g_2}(\log_{g_1} y)$ in
$\mathbb{Z}_{\varphi(\varphi(n))}$ is a sum of two units modulo $\varphi(\varphi(n))$, which fails
to be a unit whenever $\varphi(\varphi(n))$ is even (for instance whenever $\varphi(\varphi(n)) \ge 3$).

#### Compiling Lean Counterexample
In [`Papers/arxiv_2504_15202/ElGamalU3.lean`](Papers/arxiv_2504_15202/ElGamalU3.lean), for $n = 81$ with $g_1 = 2$ and
$g_2 = 5$:
- [`Papers.arxiv_2504_15202.example_two_oplus_vs_otimes`](Papers/arxiv_2504_15202/ElGamalU3.lean#L670-L687) proves that
  for the identity element $32 \in U^3(\mathbb{Z}_{81})$, $32 \oplus 32 \equiv 20 \pmod{81}$,
  whereas $32 \otimes 32 = 32$.
- [`Papers.arxiv_2504_15202.ex2_oplus_not_mem_thirdUnits`](Papers/arxiv_2504_15202/ElGamalU3.lean#L692-L713) proves that
  the residue $20 \bmod 81$ does not belong to $U^3(\mathbb{Z}_{81}) = \{5, 23, 32, 50, 59, 77\}$.

#### Sharp Amended Formulation
In [`Papers/arxiv_2504_15202/ConstructionU3.lean`](Papers/arxiv_2504_15202/ConstructionU3.lean), `u3Oplus`
([`Papers.arxiv_2504_15202.u3Oplus`](Papers/arxiv_2504_15202/ConstructionU3.lean#L473-L476), backed by
[`ZMod.secondMul`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/IteratedUnits/Basic.lean#L452-L454)) is typed
with codomain `(ZMod n)ˣ` (lying in `ZMod.SecondUnits hg₁`), while `u3Otimes` (`⊗`), `u3Pow`, and
`u3ZPow` are internal operations on `ZMod.ThirdUnits hg₁ hg₂`
([`u3Otimes_eq_mul`](Papers/arxiv_2504_15202/ConstructionU3.lean#L551-L557),
[`u3Pow_eq_pow`](Papers/arxiv_2504_15202/ConstructionU3.lean#L562-L570),
[`u3ZPow_eq_zpow`](Papers/arxiv_2504_15202/ConstructionU3.lean#L575-L583)), which are the sole group operations used in
the Section 4 ElGamal cryptosystem.

## Source & Attribution

- **Title**: *Extending the ElGamal Cryptosystem to the Third Group of Units of $\Z_{n}$*
- **Author(s)**: Jana Hamza, Mohammad EL Hindi, Seifeddine Kadri, Therrar Kadri, Yahya Awad
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2504.15202 (`arXiv:2504.15202v1`); arXiv cs.CR (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, theorems, cryptographic algorithms,
and worked numerical examples in Sections 2–4 of `final_bs_paper.tex`
(`arXiv:2504.15202v1`):

- **Reusable Iterated-Unit Infrastructure (`PaperLib.NumberTheory.IteratedUnits`)**:
  Primitive root units (`ZMod.IsPrimitiveRootUnit`), discrete logarithms (`ZMod.unitDlog`,
  `ZMod.dlogUnit`), transported second multiplication (`ZMod.secondMul`), the second group of units
  `ZMod.SecondUnits`, the third group of units `ZMod.ThirdUnits` (equipped with a `CommGroup`
  instance via `ZMod.thirdUnitsEquivUnits` and `ZMod.thirdUnitsMulEquivUnits`), the triply
  iterated discrete logarithm `ZMod.thirdDlog : ZMod.ThirdUnits hg₁ hg₂ → ZMod n.totient.totient.totient`,
  generator characterizations, and cyclicity of three-smooth totient towers for $3^\alpha$ and
  $2 \cdot 3^\alpha$.
- **Section 2 — Preliminaries (`Papers.arxiv_2504_15202.Preliminaries`)**:
  Classical ElGamal over `ZMod p` and `(ZMod p)ˣ`, extended ElGamal over `ZMod.SecondUnits hθ₁`
  (Case 1), and Chinese remainder non-cyclicity / product cyclicity and arithmetic for $n = 3p$
  with $p > 3$ prime (Case 2).
- **Section 3 — Construction of $U^3(\mathbb{Z}_n)$ (`Papers.arxiv_2504_15202.ConstructionU3`)**:
  Cyclicity of three-smooth iterated totient towers (Lemmas 1 and 2), the triple discrete
  logarithm isomorphism $f = \log_{g_3} \circ \log_{g_2} \circ \log_{g_1}$ (Theorem 1),
  coprime-exponent element enumeration and cardinality $\varphi^3(n)$, the concrete $n = 11$ tower
  (Example 1), both fixed-base and existential generator characterizations (Theorem 2), and the
  operations $\oplus$, $\otimes$, and exponentiation (Definition 1).
- **Section 4 — ElGamal Cryptosystem over $U^3(\mathbb{Z}_n)$ (`Papers.arxiv_2504_15202.ElGamalU3`)**:
  Key generation, encryption, and decryption over `ZMod.ThirdUnits hg₁ hg₂`, shared-secret and
  decryption correctness theorems (Theorem 3), the complete worked $n = 81 = 3^4$ example
  (Example 2), and explicit counterexamples at $n = 81$ to the Section 3 fixed-base proof claim
  $f(g) = 1$ and $\oplus$-closure (see `## Formalization Notes`).
- **Section 5 — Empirical Benchmark (Unformalized Experimental Plot)**:
  Section 5 (`arXiv:2504.15202v1`, lines 689–699, together with Figure 1 in
  `image.png` and
  `newgraph.pdf`) presents empirical Wolfram
  Mathematica 12 wall-clock measurements comparing 50 executions of computing $g^i$ in
  $U^2(\mathbb{Z}_n)$ (orange curve) and $U^3(\mathbb{Z}_m)$ (blue curve) for two groups whose
  orders differ by $2$. Because this section reports empirical timing data rather than a mathematical
  definition or theorem, it is outside the scope of the Lean formalization.

## Module and Source Mapping

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Iterated units & discrete logs (general theory) | [`PaperLib/NumberTheory/IteratedUnits/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/IteratedUnits/Basic.lean) | `ZMod.IsPrimitiveRootUnit`, `ZMod.unitDlog`, `ZMod.dlogUnit`, `ZMod.secondMul`, `ZMod.SecondUnits`, `ZMod.secondUnitsMulEquiv` |
| Third units, triple dlog & $3$-smooth towers | [`PaperLib/NumberTheory/IteratedUnits/ThirdUnits.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/ArithmeticFunction/IteratedUnits/ThirdUnits.lean) | `ZMod.ThirdUnits`, `ZMod.thirdUnitsEquivZMod`, `ZMod.thirdDlog`, `ZMod.u3Generator`, `ZMod.isCyclic_units_three_pow`, `ZMod.isCyclic_units_two_mul_three_pow` |
| Sec. 2: Classical ElGamal over $\mathbb{Z}_p$ and $\mathbb{Z}_p^\times$ | [`Papers/arxiv_2504_15202/Preliminaries.lean`](Papers/arxiv_2504_15202/Preliminaries.lean) | `ClassicalPublicKey`, `ClassicalCiphertext`, `classicalKeyGen`, `classicalEncrypt`, `classicalDecrypt`, `classical_elgamal_decrypt_eq`, `classical_unit_elgamal_decrypt_eq` |
| Sec. 2: Extended ElGamal over $U^2(\mathbb{Z}_n)$ (Case 1) | [`Papers/arxiv_2504_15202/Preliminaries.lean`](Papers/arxiv_2504_15202/Preliminaries.lean) | `u2GeneratorFromExponent`, `isPrimitiveRoot_u2GeneratorFromExponent`, `U2Case1PublicKey`, `U2Case1Ciphertext`, `u2Case1KeyGen`, `u2Case1Encrypt`, `u2Case1Decrypt`, `u2_case1_elgamal_decrypt_eq` |
| Sec. 2: Extended ElGamal over $U^2(\mathbb{Z}_{3p})$ (Case 2) | [`Papers/arxiv_2504_15202/Preliminaries.lean`](Papers/arxiv_2504_15202/Preliminaries.lean) | `not_isCyclic_units_three_mul_prime`, `not_isCyclic_units_totient_three_mul_prime`, `isCyclic_prod_units_three_mul_prime`, `u2Case2CrtGenerator`, `u2Case2KeyGen`, `u2Case2Encrypt`, `u2Case2Decrypt`, `u2_case2_elgamal_decrypt_eq` |
| Sec. 3, Lemmas 1–2: Three-smooth tower cyclicity | [`Papers/arxiv_2504_15202/ConstructionU3.lean`](Papers/arxiv_2504_15202/ConstructionU3.lean) | `lemma_one_three_pow`, `lemma_two_two_mul_three_pow` |
| Sec. 3, Thm. 1 & Algorithm: $U^3(\mathbb{Z}_n) \cong \mathbb{Z}_{\varphi^3(n)}$ | [`Papers/arxiv_2504_15202/ConstructionU3.lean`](Papers/arxiv_2504_15202/ConstructionU3.lean) | `u3Isomorphism`, `u3LogMap`, `u3_isomorphism`, `exists_u3_isomorphism_of_isCyclic`, `u3_elements_eq_image_coprime`, `u3_card_eq` |
| Sec. 3, Example 1: $U^3(\mathbb{Z}_{11}) = \{7, 8\} \approx \mathbb{Z}_2$ | [`Papers/arxiv_2504_15202/ConstructionU3.lean`](Papers/arxiv_2504_15202/ConstructionU3.lean) | `ex1G1`, `ex1G2`, `ex1G3`, `ex1Seven`, `ex1Eight`, `example_one_elements`, `example_one_dlog` |
| Sec. 3, Thm. 2: Generators of $U^3(\mathbb{Z}_n)$ | [`Papers/arxiv_2504_15202/ConstructionU3.lean`](Papers/arxiv_2504_15202/ConstructionU3.lean) | `u3GeneratorFromBases`, `u3_generator_of_bases`, `u3_generator_form`, `u3_generator_fixed_bases_char` |
| Sec. 3, Def. 1: Operations $\oplus$, $\otimes$, $x^k$ | [`Papers/arxiv_2504_15202/ConstructionU3.lean`](Papers/arxiv_2504_15202/ConstructionU3.lean) | `u3Oplus`, `u3Otimes`, `u3Pow`, `u3ZPow`, `u3Otimes_eq_mul`, `u3Pow_eq_pow`, `u3ZPow_eq_zpow`, `u3Oplus_eq_pow_unitDlog` |
| Sec. 4, Algorithms & Thm. 3: ElGamal over $U^3(\mathbb{Z}_n)$ | [`Papers/arxiv_2504_15202/ElGamalU3.lean`](Papers/arxiv_2504_15202/ElGamalU3.lean) | `U3PublicKey`, `U3Ciphertext`, `u3KeyGen`, `u3Encrypt`, `u3Decrypt`, `u3_elgamal_shared_secret`, `u3_elgamal_decrypt_eq`, `u3_elgamal_roundtrip`, `u3_elgamal_roundtrip_bounded`, `u3_elgamal_publicKey_dlog_eq` |
| Sec. 4, Example 2 & Sec. 3 Counterexamples ($n = 81$) | [`Papers/arxiv_2504_15202/ElGamalU3.lean`](Papers/arxiv_2504_15202/ElGamalU3.lean) | `ex2ThirtyTwo`..`ex2SeventySeven`, `example_two_table`, `example_two_elements`, `example_two_elgamal`, `example_two_oplus_vs_otimes`, `ex2_oplus_not_mem_thirdUnits`, `theorem_two_fixed_bases_counterexample_n81` |
| Paper Umbrella | [`Papers/arxiv_2504_15202.lean`](Papers/arxiv_2504_15202/) | Exports `Preliminaries`, `ConstructionU3`, and `ElGamalU3` |
| Formalization notes & Counterexamples | `## Formalization Notes` | Detailed analysis of Section 3 Thm. 2 proof step & Def. 1 $\oplus$-closure |

## Building

```bash
lake build PaperLib.NumberTheory.IteratedUnits.Basic \
  PaperLib.NumberTheory.IteratedUnits.ThirdUnits 'Papers.arxiv_2504_15202'
```
