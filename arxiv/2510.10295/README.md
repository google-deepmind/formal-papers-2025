# Octic Hilbert $2$-Class Fields of $\mathbb{Q}(\sqrt{2p})$ (`arXiv:2510.10295v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Franz Lemmermeyer's paper *Octic Hilbert $2$-class fields of
$\mathbb{Q}(\sqrt{2p})$* (arXiv metadata title: *Octic Hilbert $2$-class fields of real quadratic
fields with discriminant $8p$*, `arXiv:2510.10295v1`).

## Formalization Notes

The notes below record mathematical statement discrepancies and omitted hypotheses in the compiled
source `Hcf-2p.tex` (`arXiv:2510.10295v1`, October 11, 2025) of
Franz Lemmermeyer, *Octic Hilbert $2$-class fields of $\mathbb{Q}(\sqrt{2p})$* (arXiv metadata
title: *Octic Hilbert $2$-class fields of real quadratic fields with discriminant $8p$*),
together with compiling counterexamples and amended statements in `Papers/arxiv-2510.10295/`.

---

### 1. Section 1 (L88–90): Full Hilbert Class Field vs. Hilbert $2$-Class Field for $p \equiv 5 \pmod 8$

* **Compiled source statement**:
  > *"The number fields $k = \mathbb{Q}(\sqrt{2p}\,)$ with $p \equiv 5 \bmod 8$ have class number $h \equiv 2 \bmod 4$, and the Hilbert class field of $k$ coincides with the genus class field $k_{\mathrm{gen}} = \mathbb{Q}(\sqrt{2}, \sqrt{p}\,)$."*
* **Note**: While the $2$-part of $h(k)$ is indeed $2$ (so $h(k) \equiv 2 \pmod 4$, $N(\varepsilon_{2p}) = -1$, and the **Hilbert $2$-class field** $k_2^1$ coincides with $k_{\mathrm{gen}}$), the odd part of $h(k)$ can exceed $1$, in which case the full Hilbert class field $k^1$ strictly contains $k_{\mathrm{gen}}$.
* **Counterexample ($p = 173$)**: For $p = 173 \equiv 5 \pmod 8$, $k = \mathbb{Q}(\sqrt{346})$ has class number $h(k) = 6 \equiv 2 \pmod 4$. Specifically, the prime ideal $\mathfrak{q}_3 = (3, 1 + \sqrt{346}) \subset \mathcal{O}_k$ above $3$ satisfies $\mathfrak{q}_3^6 = (373 - 20\sqrt{346})$ while $\mathfrak{q}_3^2$ is non-principal (any element of norm $\pm 9$ in $\mathbb{Z}[\sqrt{346}]$ up to powers of $\varepsilon_{346} = 93 + 5\sqrt{346}$ is associated to $\pm 3$, generating $(3) = \mathfrak{q}_3 \mathfrak{q}_3' \ne \mathfrak{q}_3^2$). Hence $3 \mid h(k)$ and $[k^1 : k] = h(k) \ge 6 > 2 = [k_{\mathrm{gen}} : k]$.
* **Lean formalization**:
  * Counterexample: [`counterexample_p173_hilbertClassField_ne_genusField`](Papers/arxiv_2510_10295/GenusClassTheory.lean) proves `Nat.Prime 173`, `173 % 8 = 5`, `NumberField.classNumber (baseField 173) % 4 = 2`, `6 ∣ NumberField.classNumber (baseField 173)`, `Module.finrank (baseField 173) (TauCeti.ClassFieldTheory.hilbertClassField (baseField 173)) ≠ 2`, and `IsEmpty (TauCeti.ClassFieldTheory.hilbertClassField (baseField 173) ≃ₐ[baseField 173] IntermediateField.extendScalars (baseField_le_genusField2p 173))`.
  * Adjusted formulation: [`classNumber_and_hilbertTwoClassField_of_mod_eight_eq_five`](Papers/arxiv_2510_10295/GenusClassTheory.lean) proves that for every prime $p \equiv 5 \pmod 8$, $h(k) \equiv 2 \pmod 4$, $N(\varepsilon_{2p}) = -1$, $k_{\mathrm{gen}}$ coincides with the Hilbert $2$-class field `hilbertTwoClassField p` (of degree $2$ over $k$), and $k_{\mathrm{gen}}$ equals the full Hilbert class field if and only if $h(k) = 2$.

---

### 2. Section 1, Table 1 (L105): Sign of $e$ for $p = 97$

* **Compiled source statement**: Table 1 (`Hcf-2p.tex` L99–119) lists $(p, e, f) = (97, 13, 6)$ in the left subtable ($h = 2, h^+ = 4$) under the caption *"where $p = e^2 - 2f^2$ with $f \equiv 2 \bmod 4$"* and the preceding normalization *"Write $p = e^2 - 2f^2$ with $e + f\sqrt{2} \equiv 1$ or $\equiv 3 + 2\sqrt{2} \bmod 4$"*.
* **Note**: For $(e, f) = (13, 6)$, $13 \equiv 1 \pmod 4$ while $6 \equiv 2 \pmod 4$, so $13 + 6\sqrt{2}$ is congruent to neither $1$ nor $3 + 2\sqrt{2}$ modulo $4$ (and fails Proposition 1's normalization $e \equiv 3 \pmod 4, e < 0$). Moreover, $k(\sqrt{13 + 6\sqrt{2}})$ is totally real and ramifies at the dyadic prime of $\mathbb{Q}(\sqrt{194})$ (since $13 + 6\sqrt{2} = (1 + \sqrt{2})^2 (5 - 2\sqrt{2})$ is a square times an element of norm $17 \equiv 1 \pmod 4$ that is not a square modulo $4$). The normalized representation for $p = 97$ is $(e, f) = (-13, 6)$, where $-13 \equiv 3 \pmod 4$, $-13 < 0$, and $k(\sqrt{-13 + 6\sqrt{2}})$ is totally complex and unramified at all finite primes.
* **Lean formalization**:
  * Counterexample and repair: [`table1_p97_sign_discrepancy`](Papers/arxiv_2510_10295/ArtinSplitting.lean) proves `¬ IsNormRep 97 13 6`, `IsTotallyReal (quarticClassField 97 13 6)`, and dyadic ramification of `quarticClassField 97 13 6` over `baseField 97`, while proving `IsNormRep 97 (-13) 6` and that `quarticClassField 97 (-13) 6` is a totally complex cyclic quartic extension of `baseField 97` unramified at all finite primes.

---

### 3. Section 1, Lemma 3 (L218–237): Missing Normalization Hypotheses $e > 0$ and $e \equiv 3 \pmod 4$

* **Compiled source statement**:
  > *"Let $p = e^2 - 2f^2 \equiv 1 \bmod 8$ be a prime and assume that $f \equiv 2 \bmod 4$. Then $(p/2)_4 = (p/2)_4 = (-2/e)$."*
* **Note**: Aside from the typographical repetition of $(p/2)_4$ on the left-hand side (intended as $(p/2)_4 = (2/p)_4 = (-2/e)$), the statement omits both $e > 0$ and $e \equiv 3 \pmod 4$:
  1. **Without $e \equiv 3 \pmod 4$ ($p = 73, e = 9, f = 2$)**: Here $73 = 9^2 - 2 \cdot 2^2 \equiv 1 \pmod 8$, $e = 9 > 0$ ($e \equiv 1 \pmod 4$), and $f = 2 \equiv 2 \pmod 4$, yet $(73/2)_4 = (-1)^{(73-1)/8} = (-1)^9 = -1$ whereas $(-2/9) = +1$.
  2. **Without $e > 0$ ($p = 113, e = -11, f = 2$ and $p = 17, e = -5, f = 2$)**: For $(113, -11, 2)$, $(113/2)_4 = (2/113)_4 = +1$ whereas $(-2/{-11}) = -1$. Even on a normalized representation (`IsNormRep 17 (-5) 2`, where $-5 \equiv 3 \pmod 4$ and $2 \equiv 2 \pmod 4$), $(17/2)_4 = +1$ whereas $(2/17)_4 = (-2/5) = -1$. In general, $(2/p)_4 = (-2/|e|)$ holds for all $f \equiv 2 \pmod 4$, whereas $(p/2)_4 = (2/p)_4$ holds if and only if $e > 0$ (when $e \equiv 3 \pmod 4, f \equiv 2 \pmod 4$).
  3. **Follow-up prose (L233–237)**: For the same sign reason, $(-2/e) = +1$ with $p \equiv 1 \pmod{16}$ implies $e \equiv 3 \pmod 8$ only under $e > 0$ (for $e < 0$, e.g. $p = 113, e = -11$, $(-2/{-11}) = -1$ and $-11 \equiv 5 \pmod 8$, whereas $(-2/{-3}) = +1$ has $-3 \equiv 5 \pmod 8$).
* **Lean formalization**:
  * Counterexamples: [`lemma3_counterexample_p73`](Papers/arxiv_2510_10295/QuarticResidues.lean), [`lemma3_counterexample_p113_neg`](Papers/arxiv_2510_10295/QuarticResidues.lean), and [`lemma3_counterexample_p17_neg`](Papers/arxiv_2510_10295/QuarticResidues.lean).
  * Adjusted formulations: [`ratFourthPowerTwo_eq_kroneckerSym_natAbs`](Papers/arxiv_2510_10295/QuarticResidues.lean) (`(2/p)_4 = (-2/|e|)` for all $f \equiv 2 \pmod 4$), [`ratFourthPowerAtTwo_eq_ratFourthPowerTwo_iff`](Papers/arxiv_2510_10295/QuarticResidues.lean) (`(p/2)_4 = (2/p)_4 ↔ 0 < e`), [`lemma3_quarticSym_repaired`](Papers/arxiv_2510_10295/QuarticResidues.lean) (under $e > 0, e \equiv 3 \pmod 4, f \equiv 2 \pmod 4$), and [`mod_eight_eq_three_of_eight_dvd_narrowClassNumber`](Papers/arxiv_2510_10295/HilbertTwoClassFields.lean) ($0 < e \implies e \equiv 3 \pmod 8$ when $8 \mid h^+(k)$).

---

### 4. Section 2, Theorem 6 (L457–477): Omitted Positivity/Primitivity Hypotheses, Sign of $s$ for Composite $e$, and Radicand/Unit Formula

* **Compiled source statement**:
  > *"Let $p \equiv 1 \bmod 8$ be a prime with $p = e^2 - 2f^2$, where $e \equiv 3 \bmod 8$ and $f \equiv 2 \bmod 4$. Then the equation $eu^2 = t^2 + 2ps^2$ is solvable in nonzero integers. There is a solution for which we can choose the sign of $s$ in such a way that $t \equiv 2fs \bmod e$; let $g$ be the denominator of $r = \frac{t - 2fs}{e}$ when written in lowest form. Then for $\mu = g(u\sqrt{2} + (r + s\sqrt{2})\sqrt{\mu})\eps$, where $\eps = 1 \pm \sqrt{2}$ and $K = \mathbb{Q}(\sqrt{2}, \sqrt{p})$, the extensions $K(\sqrt{\mu})$ are cyclic quartic extensions unramified outside $2\infty$. If we choose $\eps = 1 + \sqrt{2}$ if $h \equiv 0 \bmod 8$, and $1 - \sqrt{2}$ if $h \equiv 4 \bmod 8$, then $K(\sqrt{\mu\eps})$ is the cyclic octic extension of $\mathbb{Q}(\sqrt{2p})$ unramified at all finite primes."*
* **Discrepancies**:
  1. **Omitted $e > 0$**: The hypotheses $p = e^2 - 2f^2$, $e \equiv 3 \pmod 8$, $f \equiv 2 \pmod 4$ allow $e < 0$ (e.g., $p = 17, e = -5, f = 2$, where $-5 \equiv 3 \pmod 8$ and $2 \equiv 2 \pmod 4$). When $e < 0$, $-5 u^2 = t^2 + 34 s^2$ has no nonzero integer (or even real) solutions since the left-hand side is negative and the right-hand side is positive.
  2. **Omitted $u > 0$**: Changing $(u, r, s)$ to $(-u, r, s)$ flips the signature of $\mu_0 = u\sqrt{2} + (r + s\sqrt{2})\sqrt{\alpha}$ from $(++--)$ to $(--++)$, reversing which unit sign $\varepsilon = 1 \pm \sqrt{2}$ makes $\mu_0 \varepsilon$ totally positive and square modulo $4\mathcal{O}_K$. For $p = 113, e = 11, f = 2$ (where $h = 8 \equiv 0 \pmod 8$), the primitive solution $(u, t, s) = (-5, 7, 1)$ gives $r = 1, s = -1, g = 1$, and with $\varepsilon = 1 + \sqrt{2}$ the resulting octic field is **totally complex** and **ramifies at every dyadic prime** of $\mathbb{Q}(\sqrt{226})$.
  3. **Omitted primitivity $\gcd(u, t, s) = 1$ (equivalently $\gcd(gu, gr, gs) = 1$)**: Scaling a solution $(u, t, s)$ by an odd prime $q \nmid e$ (e.g. $q = 3$ on $(5, 7, -1)$ for $p = 113$, giving $(u, t, s) = (15, 21, -3)$, where `denomG 11 2 21 (-3) = 1`, `numGR 11 2 21 (-3) = 3`, $u = 15 > 0$, and $(15 + 3 - 3 + 2/2) \bmod 4 = 0$) preserves $e u^2 = t^2 + 2 p s^2$ and $t \equiv 2 f s \pmod e$, yet multiplies the radicand by $3$ and causes $K(\sqrt{\mu})$ to **ramify at every prime ideal above $3$** (for either unit sign $\varepsilon = 1 \pm \sqrt{2}$, and in particular there exists a ramified prime ideal of $\mathcal{O}_K$ above $3$).
  4. **Sign of $s$ when $e$ is composite**: As noted on L358–374 for $p = 2593, e = 51, f = 2$, for an arbitrary primitive solution such as $(u, t, s) = (19, 115, 1)$, neither $s = +1$ nor $s = -1$ satisfies $t \equiv 2fs \pmod{51}$ (since $\gcd(115 - 4, 51) = 3$ and $\gcd(115 + 4, 51) = 17$); choosing the sign of $s$ so that $t \equiv 2fs \pmod e$ is always possible when $|e|$ is prime, whereas in general one uses lowest-terms denominator clearing $g = |e| / \gcd(|e|, |t - 2fs|)$ (which indeed gives $g = 3$ for $(19, 115, -1)$, $gu = 57, gr = 7, gs = -3$) or selects a specific solution having $g = 1$.
  5. **Radicand notation and duplicated $\varepsilon$**: Inside $\mu$, $\sqrt{\mu}$ is a typo for $\sqrt{\alpha} = \sqrt{e + f\sqrt{2}}$ (the same notation swap recurs in the preceding signature paragraph on L382–391, which writes $\alpha = A + B\sqrt{\mu} = u\sqrt{2} + (r + s\sqrt{2})\sqrt{\mu}$ and $\mu = \alpha(1 - \sqrt{2})$); and since $\mu$ already includes the factor $\varepsilon$, the final extension is $K(\sqrt{\mu})$ rather than $K(\sqrt{\mu\varepsilon})$ (multiplying by $\varepsilon$ a second time replaces $\varepsilon$ by $\varepsilon^2$, yielding an extension $K(\sqrt{\mu_0})$ that is **not normal** over $\mathbb{Q}(\sqrt{2p})$).
* **Lean formalization**:
  * Counterexamples: [`not_exists_nonzero_isTernarySol_p17`](Papers/arxiv_2510_10295/TernaryEquation.lean) ($e = -5 < 0$ for $p = 17$), [`counterexample_p113_neg_u_flips_signature`](Papers/arxiv_2510_10295/OcticRamification.lean) & [`counterexample_p113_neg_u_ramifies_at_two`](Papers/arxiv_2510_10295/ArtinSplitting.lean) ($u = -5 < 0$ for $p = 113$), [`counterexample_p113_nonprimitive_ramifies_at_three`](Papers/arxiv_2510_10295/OcticRamification.lean) & [`counterexample_p113_nonprimitive_ternary_params`](Papers/arxiv_2510_10295/ArtinSplitting.lean) (non-primitive $(15, 21, -3)$ for $p = 113$), and [`counterexample_p113_eps_one_not_normal_over_baseField`](Papers/arxiv_2510_10295/OcticRamification.lean) ($\varepsilon^2$-cancellation giving a non-normal extension over $\mathbb{Q}(\sqrt{226})$).
  * Adjusted formulations: [`exists_isTernarySol_congr_mod_e`](Papers/arxiv_2510_10295/TernaryEquation.lean), [`isC4IntTriple_of_isPrimPosTernarySol`](Papers/arxiv_2510_10295/TernaryEquation.lean), [`p2593_octicField_unramified`](Papers/arxiv_2510_10295/ArtinSplitting.lean), and [`theorem6_cyclic_octic_unramified_construction`](Papers/arxiv_2510_10295/HilbertTwoClassFields.lean).

---

### 5. Section 1, Figure 1 (L186–215): TikZ Node-ID Swap, Undefined $\beta, \beta'$, and Caption $L$ vs. $K$

* **Compiled source construction (`Hcf-2p.tex:186–215`)**: The TikZ diagram defines nodes `(F)` labeled `$E=\Q(\sqrt{2}\,)$` and `(E)` labeled `$F=\Q(\sqrt{p}\,)$` (L190–191), and draws edges `(F) -- (F41)`, `(F) -- (F42)` to `$F(\sqrt{\alpha'}\,)$`, `$F(\sqrt{\alpha}\,)$` and `(E) -- (E41)`, `(E) -- (E42)` to `$E(\sqrt{\beta'}\,)$`, `$E(\sqrt{\beta}\,)$` (L203–207), with top node `$K = k_\gen(\sqrt{\alpha}\,)$` (L197) and caption *"Subfields of $L = k(\sqrt{\alpha}\,)$"* (L214).
* **Discrepancies**:
  1. **Swapped TikZ node IDs `(E)` and `(F)`**: Because the TikZ identifier `(F)` carries label `$E = \mathbb{Q}(\sqrt{2})$` and `(E)` carries label `$F = \mathbb{Q}(\sqrt{p})$`, the drawn edges connect $\mathbb{Q}(\sqrt{2})$ to $F(\sqrt{\alpha'})$ / $F(\sqrt{\alpha})$ (written with $F$, not $E$) and connect $\mathbb{Q}(\sqrt{p})$ to $E(\sqrt{\beta'})$ / $E(\sqrt{\beta})$ (written with $E$, not $F$). Moreover, adjoining $\sqrt{\alpha}$ to $\mathbb{Q}(\sqrt{p})$ yields the full degree-$8$ field $K = \mathbb{Q}(\sqrt{2}, \sqrt{p}, \sqrt{\alpha})$, not a quartic subfield (since $\alpha = e + f\sqrt{2}$ generates $\sqrt{2}$). Thus the intended quadratic-base inclusions are $\mathbb{Q}(\sqrt{2}) \le \mathbb{Q}(\sqrt{2}, \sqrt{\alpha}), \mathbb{Q}(\sqrt{2}, \sqrt{\alpha'})$ and $\mathbb{Q}(\sqrt{p}) \le \mathbb{Q}(\sqrt{p}, \sqrt{\beta}), \mathbb{Q}(\sqrt{p}, \sqrt{\beta'})$.
  2. **Undefined $\beta, \beta'$**: The quantities $\beta, \beta' \in \mathbb{Q}(\sqrt{p})$ are never defined in the prose. Using $(\sqrt{\alpha} \pm \sqrt{\alpha'})^2 = 2(e \pm \sqrt{p})$ (up to sign of $e$), setting $\beta = 2(e + \sqrt{p})$ and $\beta' = 2(e - \sqrt{p})$ generates the two remaining quartic subfields of $K$ over $\mathbb{Q}(\sqrt{p})$, giving all five distinct quartic intermediate fields in the $D_4$ subfield lattice ($k_{\mathrm{gen}}$, $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha})$, $\mathbb{Q}(\sqrt{2}, \sqrt{\alpha'})$, $\mathbb{Q}(\sqrt{p}, \sqrt{\beta})$, and $\mathbb{Q}(\sqrt{p}, \sqrt{\beta'})$).
  3. **Caption notation $L$ vs. $K$**: Figure 1's caption writes *"Subfields of $L = k(\sqrt{\alpha}\,)$"* (L214), whereas the top node (L197) and surrounding text (L96, L148, L276) denote this quartic extension of $k$ by $K$ (and Section 2 on L276 reuses $L$ for $\mathbb{Q}(\sqrt{2}, \sqrt{p})$).
* **Lean formalization**:
  * Lattice & Galois group construction: [`CoherentFieldTower.lean`](Papers/arxiv_2510_10295/CoherentFieldTower.lean) defines `alphaSubfield`, `alphaConjSubfield`, `betaSubfield` ($\mathbb{Q}(\sqrt{p}, \sqrt{2(e+\sqrt{p})})$), and `betaConjSubfield` ($\mathbb{Q}(\sqrt{p}, \sqrt{2(e-\sqrt{p})})$) with the repaired inclusions `sqrtTwoField_le_alphaSubfield`, `sqrtTwoField_le_alphaConjSubfield`, `sqrtPrimeField_le_betaSubfield`, and `sqrtPrimeField_le_betaConjSubfield`.
  * Disproof & subfield API: [`finrank_adjoin_sqrtPrime_sqrtAlpha_eq_eight`](Papers/arxiv_2510_10295/Figure1Subfields.lean) proves $\mathbb{Q}(\sqrt{p}, \sqrt{\alpha}) = K$ has degree $8$ over $\mathbb{Q}$, [`finrank_alphaSubfield`](Papers/arxiv_2510_10295/CoherentFieldTower.lean), [`finrank_alphaConjSubfield`](Papers/arxiv_2510_10295/Figure1Subfields.lean), [`finrank_betaSubfield`](Papers/arxiv_2510_10295/Figure1Subfields.lean), and [`finrank_betaConjSubfield`](Papers/arxiv_2510_10295/Figure1Subfields.lean) prove degree $4$ over $\mathbb{Q}$, and [`figure1_quarticSubfields_pairwise_ne`](Papers/arxiv_2510_10295/Figure1Subfields.lean) proves all five quartic subfields are pairwise distinct.

## Source & Attribution

- **Title**: *Octic Hilbert 2-class fields of real quadratic fields with discriminant 8p* (compiled TeX title: *Octic Hilbert $2$-class fields of $\mathbb{Q}(\sqrt{2p}\,)$*)
- **Author(s)**: Franz Lemmermeyer
- **Copyright**: Copyright © 2025 Franz Lemmermeyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.10295 (`arXiv:2510.10295v1`, submitted 2025-10-11); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proofs in `Papers/arxiv-2510.10295/` are verified with zero `sorry`s and depend **only on the
three standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) — no additional axioms
or megatheorems are used.

The formalization covers all compiled mathematical definitions, propositions, lemmas,
theorems, and the Figure 1 subfield lattice in `Hcf-2p.tex`
(L1–503, up to `\end{document}`), together with the $p = 2593$ example and the benchmark rows of
Tables 1–4:

- **Section 1**:
  - Genus theory for $k = \mathbb{Q}(\sqrt{2p})$ when $p \equiv 1 \pmod 4$, $p \equiv 5 \pmod 8$,
    and $p \not\equiv 1 \pmod 8$; reasonableness of $\mathbb{Q}(\sqrt{2})$; Hilbert $2$-class
    field $k_2^1$ vs. full Hilbert class field $k^1$ (including the $p = 173$ counterexample).
  - Normalized binary norm representations $p = e^2 - 2f^2$ ($e \equiv 3 \pmod 4, f \equiv 2
    \pmod 4, f > 0$), invariance of $\mathrm{sgn}(e)$ and $e \bmod 8$, and equivalence with
    $e + f\sqrt{2} \equiv 1 \pmod 4$ under $(1 + \sqrt{2})^2 = 3 + 2\sqrt{2}$.
  - **Proposition 1**, **Proposition 2**, **Figure 1** subfield lattice
    (repaired for swapped `(E)`/`(F)` TikZ node IDs, supplied $\beta, \beta' = 2(e \pm \sqrt{p})$,
    degree-$4$ proofs, and pairwise distinctness), **Lemma 3** (repaired with
    $e > 0$ and $e \equiv 3 \pmod 4$ plus counterexamples), **Proposition 4**, and **Table 1**
    (including the $p = 97$ sign discrepancy, $2$-part class-number congruences, and
    fundamental-unit norm signs across all ten rows).
- **Section 2**:
  - Existence criterion for cyclic octic unramified extensions ($8 \mid h^+(k) \iff h(k) \equiv 0
    \pmod 8 \lor (h(k) \equiv 4 \pmod 8 \land N(\varepsilon_{2p}) = +1)$).
  - **Lemma 5**: Hasse-norm solvability of $e u^2 = t^2 + 2 p s^2$ (Eq. (2)) in primitive
    positive odd integers, lowest-terms denominator clearing to Eq. (1), **Table 2**, and
    the composite-$e$ example $p = 2593$ ($e = 51$).
  - Signature `(++--)` of $\mu_0 = u\sqrt{2} + (r + s\sqrt{2})\sqrt{\alpha}$, dyadic congruence
    modulo $4\mathcal{O}_K$, **Tables 3 & 4**, and **Theorem 6** (repaired with
    $e > 0$, $u > 0$, primitivity, lowest-terms denominator $g$, and non-duplicated unit factor
    $\varepsilon = 1 \pm \sqrt{2}$).
- **Numerical tables scope (Tables 1–4)**:
  - For **Tables 1 and 2**, the formalization verifies every binary norm representation
    $p = e^2 - 2f^2$ (repairing $p = 97$ in Table 1), every ternary and $C_4$ triple
    $(u, t, s, r)$ in Table 2, every fundamental-unit norm sign $N(\varepsilon_{2p}) \in \{+1, -1\}$,
    and the exact $2$-part class-number divisibilities and congruences ($h \equiv 2 \pmod 4$,
    $h \equiv 4 \pmod 8$, $8 \mid h$, $h^+ \equiv 4 \pmod 8$, and $8 \mid h^+$).
  - For **Tables 3 and 4**, the formalization proves that all fifteen explicit radicands yield
    cyclic octic extensions of $k$ unramified at all finite primes (totally real in Table 3, totally
    complex in Table 4), along with $2$-part class-number congruences and $N(\varepsilon_{2p})$
    signs.
  - Exact odd parts of class numbers (specifically the exact equalities $h \in \{2, 4, 8\}$ and
    $h^+ \in \{4, 8\}$ in Tables 1–2 and the PARI/GP class-group invariant strings `[4]`, `[3,3]`,
    `[31,31,7]`, etc. in Tables 3–4, apart from the $p = 173$ witness $3 \mid h$) lie outside the
    formalized theorem statements.

## Module Map

- [`Papers/arxiv-2510.10295.lean`](Papers/arxiv_2510_10295/): root export umbrella.
- [`QuarticResidues.lean`](Papers/arxiv_2510_10295/QuarticResidues.lean): norm representations $p = e^2 - 2f^2$,
  rational quartic symbols $(2/p)_4$ and $(p/2)_4$, Lemma 3, and counterexamples.
- [`TernaryEquation.lean`](Papers/arxiv_2510_10295/TernaryEquation.lean): ternary Diophantine equation
  $e u^2 = t^2 + 2 p s^2$ (Lemma 5, Eq. (2)), Eq. (1) reduction, $p = 2593$, and Table 2.
- [`CoherentFieldTower.lean`](Papers/arxiv_2510_10295/CoherentFieldTower.lean): coherent radical tower in $\mathbb{C}$,
  Figure 1 subfield lattice, and Galois groups $C_2 \times C_2$, $D_4$, and $C_4$.
- [`Figure1Subfields.lean`](Papers/arxiv_2510_10295/Figure1Subfields.lean): degree-$4$ proofs, pairwise distinctness of
  the five quartic subfields of Figure 1, and TikZ node-ID formalization note disproof.
- [`OcticTower.lean`](Papers/arxiv_2510_10295/OcticTower.lean): unramifiedness and signature of $K / k$, `(++--)`
  signature of $\mu_0$, and octic field tower $K_8$.
- [`CyclicOcticExtension.lean`](Papers/arxiv_2510_10295/CyclicOcticExtension.lean): degree-$8$ defining polynomial, Kummer
  cocycle, $[K_8 : \mathbb{Q}] = 16$, $[K_8 : k] = 8$, and cyclic Galois groups $C_4$ and $C_8$.
- [`OcticRamification.lean`](Papers/arxiv_2510_10295/OcticRamification.lean): dyadic congruence modulo $4\mathcal{O}_K$,
  finite-prime unramifiedness of $K_8 / k$, signature dichotomy of $K_8$, and $p = 113$ formalization notes
  witnesses.
- [`QuadraticClassGroup.lean`](Papers/arxiv_2510_10295/QuadraticClassGroup.lean): canonical fundamental unit
  $\varepsilon_{2p} > 1$, narrow vs. ordinary class numbers, narrow $2$-rank $1$, cyclic $2$-Sylow
  subgroups, and class-field bridges.
- [`ArtinSplitting.lean`](Papers/arxiv_2510_10295/ArtinSplitting.lean): Frobenius non-splitting at $\mathfrak{p}_p$ for
  $e \equiv 7 \pmod 8$, unnormalized $e \equiv 1 \pmod 4$ invariance, coherent Galois-tower
  equivalences, and Tables 1, 3, and 4 benchmarks.
- [`GenusClassTheory.lean`](Papers/arxiv_2510_10295/GenusClassTheory.lean): genus theory for $p \equiv 1 \pmod 4$ and
  $p \not\equiv 1 \pmod 8$, Hilbert $2$-class field $k_2^1$, $p = 173$ counterexample, and
  reasonableness of $\mathbb{Q}(\sqrt{2})$.
- [`HilbertTwoClassFields.lean`](Papers/arxiv_2510_10295/HilbertTwoClassFields.lean): Propositions 1, 2, and 4, Section 2
  octic existence equivalence, Theorem 6 (with Eq. (3)), and $2$-class-number / unit-norm
  results across Tables 1–4.
- `## Formalization Notes`: detailed record of compiled-source discrepancies and Lean
  counterexamples.
