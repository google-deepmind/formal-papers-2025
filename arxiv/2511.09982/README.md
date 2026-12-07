# The Reidemeister Spectrum of ZM-Groups (`arXiv:2511.09982`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marius Tărnăuceanu, *"The Reidemeister spectrum of ZM-groups"*, `arXiv:2511.09982v1` (dated November 13, 2025; published in *Bulletin of the Australian Mathematical Society*, DOI `10.1017/S0004972725100798`).

## Overview & Scope

A **ZM-group** is a finite group all of whose Sylow subgroups are cyclic. By Huppert (*Endliche Gruppen* I, Ch. IV, Satz 2.11), every ZM-group admits a split metacyclic presentation

$$\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\; b^{-1} a b = a^r \rangle$$

with $\gcd(m, n) = \gcd(m, r - 1) = 1$ and $r^n \equiv 1 \pmod m$.

This formalization covers all definitions, structural properties, main theorems, corollaries, examples, and proofs in `paper.tex` (`arXiv:2511.09982`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **ZM-group presentation & Z-group characterization**: realizes $\mathrm{ZM}(m, n, r)$ on the canonical `SplitMetacyclicGroup` carrier, establishes normal forms $b^u a^v$, proves $|{\rm ZM}(m, n, r)| = mn$ and $Z({\rm ZM}(m, n, r)) = \langle b^{o_m(r)} \rangle$, and proves equivalence with `IsZGroup` (finite groups with all Sylow subgroups cyclic).
- **Automorphism group (amended Theorem 2.1)**: classifies all automorphisms $f_{(x_1, x_2, y)} \colon b^u a^v \mapsto b^{yu} a^{x_1 v + x_2 [u]_r}$ via an explicit equivalence with triples $(x_1, x_2, y)$ satisfying $0 \le x_1, x_2 < m$, $\gcd(x_1, m) = 1$, $0 \le y < n$, $\gcd(y, n) = 1$, and $y \equiv 1 \pmod{o_m(r)}$, yielding $|{\rm Aut}({\rm ZM}(m, n, r))| = m \varphi(m) \varphi(n) / \varphi(o_m(r))$.
- **Reidemeister numbers and Reidemeister spectrum (amended Theorem 1.1)**: formalizes the twisted-conjugacy action, Burnside orbit-counting argument, linear and exponential modular congruence counts, exact Reidemeister numbers $R(f_{(x_1, x_2, y)})$ (incorporating the reachability indicator $\exists \alpha_0,\, k(u, v) \mid r^{\alpha_0} - x_1$), and the complete characterization of $\mathrm{Spec}_R(\mathrm{ZM}(m, n, r))$.
- **Examples, prime-$n$ specialization, and formalization notes counterexamples**: formalizes Example 1.2 ($\mathrm{Dic}_3 \cong \mathrm{ZM}(3, 4, 2)$ with $\mathrm{Spec}_R(\mathrm{Dic}_3) = \{4, 6\}$), amended Corollary 1.3 (prime $n$), Example 1.4 (dihedral groups $D_{2m} \cong \mathrm{ZM}(m, 2, m-1)$ for odd $m \ge 3$, including $(m + 3)/2 \in \mathrm{Spec}_R(D_{2m})$ and $\mathrm{Spec}_R(D_6) = \{3\}$), and verified counterexamples plus adjusted formulations for three formalization notes in the preprint (see `## Formalization Notes`).

## Module Map

- [`Papers/arxiv_2511_09982.lean`](Papers/arxiv_2511_09982/): top-level umbrella module re-exporting all paper modules.
- [`Papers/arxiv_2511_09982/ZMGroup.lean`](Papers/arxiv_2511_09982/ZMGroup.lean): geometric-sum bracket $[u]_r$, canonical carrier `ZMGroup` on `SplitMetacyclicGroup`, normal-form equivalence `zmElemEquiv`, lifting principle `zmGroupLiftHom`, commutator subgroup `commutator_zmGroup`, and center `center_zmGroup`.
- [`Papers/arxiv_2511_09982/ZGroupCharacterization.lean`](Papers/arxiv_2511_09982/ZGroupCharacterization.lean): Z-group characterization `isZGroup_zmGroup`, `exists_mulEquiv_zmGroup_of_isZGroup` (Huppert Ch. IV, Satz 2.11), and `isZGroup_semidirect_cyclic_prime` (remark on $(C_n \times C_{p^m}) \rtimes C_p$ at $m = 0$).
- [`Papers/arxiv_2511_09982/Automorphisms.lean`](Papers/arxiv_2511_09982/Automorphisms.lean): endomorphism construction `zmEndHom`, bijectivity criterion `zmEndHom_bijective_iff`, parameter bijection `zmAutEquiv`, and automorphism group order `natCard_mulAut_zmGroup` and `natCard_mulAut_zmGroup_of_orderOf_eq`.
- [`Papers/arxiv_2511_09982/Spectrum.lean`](Papers/arxiv_2511_09982/Spectrum.lean): reduced modulus `zmModulus`, Reidemeister number formulas `zmAutReidemeisterNat` and `zmAutReidemeisterRat`, main theorems `reidemeisterNumber_zmAutOfParam`, `reidemeisterNumber_zmAutOfParam_rat`, `reidemeisterSpectrum_zmGroup`, and sufficient conditions `reidemeisterNumber_zmAutOfParam_of_pow_modEq` and `reidemeisterSpectrum_zmGroup_of_orderOf_eq_totient`.
- [`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`](Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean): Example 1.2 (`quaternionGroupThreeEquivZMGroup`, `reidemeisterSpectrum_zmGroup_3_4_2`, `reidemeisterSpectrum_quaternionGroup_three`), amended Corollary 1.3 (`reidemeisterNumber_zmAutOfParam_of_prime_of_reach`, `reidemeisterSpectrum_zmGroup_of_prime_of_orderOf_eq_totient`), Example 1.4 (`dihedralGroupEquivZMGroup`, `mem_reidemeisterSpectrum_dihedralGroup_of_odd`, `reidemeisterSpectrum_dihedralGroup_three`), and counterexamples (`reidemeisterSpectrum_zmGroup_7_3_2`, `reidemeisterSpectrum_zmGroup_1_3_1`, `reidemeisterSpectrum_dihedralGroup_five`, `natCard_mulAut_zmGroup_5_6_4`).
- `## Formalization Notes`: detailed formalization notes log, counterexamples, and adjusted formulations.

Shared foundational definitions for Reidemeister numbers, Reidemeister spectra, and the Burnside twisted-conjugacy formula reside in `PaperLib/GroupTheory/Reidemeister/Basic.lean` and `PaperLib/GroupTheory/Reidemeister/Spectrum.lean`.

## Formalization Notes

The notes below record mathematical statements in Marius Tărnăuceanu, *"The Reidemeister spectrum of ZM-groups"*, `arXiv:2511.09982` (dated November 13, 2025; DOI `10.1017/S0004972725100798`, `paper.tex`) that do not hold as stated under the paper's standing hypotheses, together with verified counterexamples and adjusted formulations in `Papers/arxiv_2511_09982/`.

---

### 1. Missing Reachability Indicator in Theorem 1.1 (`paper.tex:80–85` and `paper.tex:170–175`)

#### Compiled Claim
In Theorem 1.1 (`paper.tex:80–85`), for a ZM-group $\mathrm{ZM}(m, n, r)$ with $(m, n) = (m, r - 1) = 1$, $r^n \equiv 1 \pmod m$, and $d = o_m(r)$, the paper states:

$$\mathrm{Spec}_R(\mathrm{ZM}(m, n, r)) = \left\{ \frac{1}{m} \sum_{v=0}^{m-1} \sum_{\substack{0 \le u \le n - 1 \\ \frac{n}{(n, y-1)} \mid u}} \frac{(m, [u]_r)}{o_{k(u,v)}(r)} \,\middle|\, 0 \le y < n,\; y \equiv 1 \pmod d \right\},$$

where $k(u, v) = \frac{(m, [u]_r)}{(m, [u]_r, v)}$. In the proof (`paper.tex:170–175`), the paper asserts that the congruence

$$k(u, v) \mid r^\alpha - x_1$$

has the same number of solutions $\alpha \in \{0, \dots, n - 1\}$ as $k(u, v) \mid r^\alpha - 1$, namely $n / o_{k(u, v)}(r)$.

#### Note
Since $(x_1, m) = 1$ and $k(u, v) \mid m$, $x_1$ is invertible modulo $k(u, v)$. The congruence $r^\alpha \equiv x_1 \pmod{k(u, v)}$ is solvable if and only if $(x_1 \bmod k(u, v))$ lies in the cyclic subgroup $\langle r \bmod k(u, v) \rangle \le (\mathbb{Z}/k(u, v)\mathbb{Z})^\times$, i.e., if and only if there exists $\alpha_0 \in \mathbb{N}$ such that $k(u, v) \mid r^{\alpha_0} - x_1$. When this reachability condition holds, the solutions form a coset of $\langle o_{k(u, v)}(r) \rangle$ and there are indeed $n / o_{k(u, v)}(r)$ solutions in $\{0, \dots, n - 1\}$; when it fails, there are $0$ solutions.

#### Counterexamples
- `reidemeisterSpectrum_zmGroup_7_3_2` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): for $(m, n, r) = (7, 3, 2)$, we have $(7, 3) = (7, 1) = 1$, $2^3 \equiv 1 \pmod 7$, and $d = o_7(2) = 3$. For $x_1 = 3 \notin \langle 2 \rangle = \{1, 2, 4\} \pmod 7$ and $y = 1$, the actual Reidemeister number is $R(f_{(3, 0, 1)}) = 3$, whereas the unamended sum evaluates to $5$. Hence $\mathrm{Spec}_R(\mathrm{ZM}(7, 3, 2)) = \{3, 5\}$, whereas the paper's formula produces $\{5\}$.
- `reidemeisterSpectrum_dihedralGroup_five` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): for $(m, n, r) = (5, 2, 4)$ ($D_{10} \cong \mathrm{ZM}(5, 2, 4)$), $x_1 = 2 \notin \langle 4 \rangle = \{1, 4\} \pmod 5$ gives $R(f_{(2, 0, 1)}) = 2$, so $\mathrm{Spec}_R(D_{10}) = \{2, 4\}$ rather than $\{4\}$.

#### Adjusted formulation
- `zmAutReidemeisterNat`, `zmAutReidemeisterRat`, `reidemeisterNumber_zmAutOfParam`, `reidemeisterNumber_zmAutOfParam_rat`, and `reidemeisterSpectrum_zmGroup` (`Papers/arxiv_2511_09982/Spectrum.lean`): include the exact indicator $\mathbf{1}_{\exists \alpha_0 \in \mathbb{N},\, k(u, v) \mid r^{\alpha_0} - x_1}$ inside each $(u, v)$-summand.
- `reidemeisterNumber_zmAutOfParam_of_pow_modEq` and `reidemeisterSpectrum_zmGroup_of_orderOf_eq_totient` (`Papers/arxiv_2511_09982/Spectrum.lean`): prove that the reachability indicator holds identically whenever $\exists \alpha_0,\, r^{\alpha_0} \equiv x_1 \pmod m$, and drops out of the entire spectrum formula whenever $o_m(r) = \varphi(m)$ (i.e., $r$ is a primitive root modulo $m$), leaving the unamended summand indexed over $0 \le y < n$ satisfying both $(y, n) = 1$ (see Note 3 below) and $y \equiv 1 \pmod{o_m(r)}$.

---

### 2. Omitted Primitive-Root and Non-Triviality Hypotheses in Corollary 1.3 and Example 1.4 (`paper.tex:96–111` and `paper.tex:188–203`)

#### Compiled Claim
Corollary 1.3 (`paper.tex:96–104`) asserts that if $n$ is prime, then

$$\mathrm{Spec}_R(\mathrm{ZM}(m, n, r)) = \left\{ n - 1 + \frac{S}{n} \right\}, \qquad S = \sum_{u=0}^{n-1} (m, [u]_r),$$

deducing in line 189 that $d = o_m(r) = n$ and $y = 1$, and substituting into the unamended Theorem 1.1 formula in line 191. Example 1.4 (`paper.tex:106–111`) applies Corollary 1.3 to $n = 2, r = m - 1$ ($\mathrm{ZM}(m, 2, m - 1) \cong D_{2m}$) to conclude that $\mathrm{Spec}_R(D_{2m}) = \{(m + 3)/2\}$ for all odd integers $m \ge 3$.

#### Note
1. Because $d = o_m(r)$ divides the prime $n$, either $d = n$ or $d = 1$. Under the standing hypothesis $(m, r - 1) = 1$, $d = 1$ occurs when $m = 1$ (`orderOf_r_eq_one_iff`), in which case $r \equiv 1 \pmod m$ and $y \not\equiv 1 \pmod n$ is permitted.
2. Even when $m > 1$ (so $d = n$), the unamended formula in line 191 holds only for automorphisms $f_{(x_1, x_2, y)}$ with $(x_1 \bmod m) \in \langle r \bmod m \rangle$. Whenever $o_m(r) < \varphi(m)$, there exist units $x_1 \in (\mathbb{Z}/m\mathbb{Z})^\times \setminus \langle r \bmod m \rangle$, producing strictly smaller Reidemeister numbers in $\mathrm{Spec}_R(\mathrm{ZM}(m, n, r))$. In Example 1.4, $o_m(m - 1) = 2$ for every odd $m \ge 3$, whereas $\varphi(m) \ge 4$ for every odd $m \ge 5$.

#### Counterexamples
- `reidemeisterSpectrum_zmGroup_1_3_1` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): for $(m, n, r) = (1, 3, 1)$, $n = 3$ is prime and $\mathrm{ZM}(1, 3, 1) \cong C_3$, yet $d = o_1(1) = 1 \ne 3$ and $\mathrm{Spec}_R(\mathrm{ZM}(1, 3, 1)) = \{1, 3\} \ne \{3\}$.
- `reidemeisterSpectrum_zmGroup_7_3_2` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): for $(m, n, r) = (7, 3, 2)$, $n = 3$ is prime and $m = 7 > 1$, yet $o_7(2) = 3 < \varphi(7) = 6$ and $\mathrm{Spec}_R(\mathrm{ZM}(7, 3, 2)) = \{3, 5\} \ne \{5\}$.
- `reidemeisterSpectrum_dihedralGroup_five` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): for odd $m = 5 \ge 3$, $D_{10} \cong \mathrm{ZM}(5, 2, 4)$ has $o_5(4) = 2 < \varphi(5) = 4$ and $\mathrm{Spec}_R(D_{10}) = \{2, 4\} \ne \{4\}$.

#### Adjusted formulation
- `reidemeisterNumber_zmAutOfParam_of_prime_of_reach` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): proves $R(f_{(x_1, x_2, y)}) = n - 1 + S / n$ whenever $n$ is prime, $r \not\equiv 1 \pmod m$, and $\exists \alpha_0,\, r^{\alpha_0} \equiv x_1 \pmod m$.
- `reidemeisterSpectrum_zmGroup_of_prime_of_orderOf_eq_totient` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): proves $\mathrm{Spec}_R(\mathrm{ZM}(m, n, r)) = \{n - 1 + S / n\}$ when $n$ is prime, $r \not\equiv 1 \pmod m$, and $o_m(r) = \varphi(m)$.
- `mem_reidemeisterSpectrum_dihedralGroup_of_odd` and `reidemeisterSpectrum_dihedralGroup_three` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): prove $(m + 3)/2 \in \mathrm{Spec}_R(D_{2m})$ for all odd $m \ge 3$, and $\mathrm{Spec}_R(D_6) = \{3\}$ (where $o_3(2) = 2 = \varphi(3)$).

---

### 3. Omitted Coprimality Condition $(y, n) = 1$ in Theorem 2.1 and Theorem 1.1 (`paper.tex:80–85, 132–143`)

#### Compiled Claim
Theorem 2.1 (`paper.tex:132–143`) states that each automorphism of $\mathrm{ZM}(m, n, r)$ is given by $b^u a^v \mapsto b^{yu} a^{x_1 v + x_2 [u]_r}$ for a unique triple of integers $(x_1, x_2, y)$ satisfying

$$0 \le x_1, x_2 < m, \quad (x_1, m) = 1, \quad 0 \le y < n, \quad y \equiv 1 \pmod d,$$

and concludes that $|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) \frac{n}{d}$. The same uncoprime range $\{0 \le y < n,\, y \equiv 1 \pmod d\}$ is used to index $\mathrm{Spec}_R(\mathrm{ZM}(m, n, r))$ in Theorem 1.1 (`paper.tex:83`).

#### Note
The endomorphism $b^u a^v \mapsto b^{yu} a^{x_1 v + x_2 [u]_r}$ is well-defined whenever $y \equiv 1 \pmod d$, and is bijective if and only if $(x_1, m) = 1$ and $(y, n) = 1$ (surjectivity onto the quotient $\mathrm{ZM}(m, n, r)/\langle a \rangle \cong C_n$ requires $y \bmod n \in (\mathbb{Z}/n\mathbb{Z})^\times$). Since $d \mid n$, the congruence $y \equiv 1 \pmod d$ forces $(y, d) = 1$, which implies $(y, n) = 1$ only when every prime divisor of $n$ divides $d$; in general, $y \equiv 1 \pmod d$ does not imply $(y, n) = 1$. Because the reduction map $(\mathbb{Z}/n\mathbb{Z})^\times \to (\mathbb{Z}/d\mathbb{Z})^\times$ is surjective, the exact number of $0 \le y < n$ satisfying both $(y, n) = 1$ and $y \equiv 1 \pmod d$ is $\varphi(n)/\varphi(d)$, not $n / d$. Consequently, the spectrum index set in Theorem 1.1 (`paper.tex:83`) must also restrict to $(y, n) = 1$ so that non-automorphic endomorphisms are excluded.

#### Counterexample
- `natCard_mulAut_zmGroup_5_6_4` (`Papers/arxiv_2511_09982/ExamplesAndCorollaries.lean`): for $(m, n, r) = (5, 6, 4)$, we have $(5, 6) = (5, 3) = 1$, $4^6 \equiv 1 \pmod 5$, and $d = o_5(4) = 2$. Here $y = 3$ satisfies $0 \le 3 < 6$ and $3 \equiv 1 \pmod 2$ without defining an automorphism (since $(3, 6) = 3 \ne 1$), leaving only $y \in \{1, 5\}$. Thus $|\mathrm{Aut}(\mathrm{ZM}(5, 6, 4))| = 5 \cdot \varphi(5) \cdot (\varphi(6)/\varphi(2)) = 40$, whereas $m \varphi(m) (n / d) = 5 \cdot 4 \cdot (6 / 2) = 60$.

#### Adjusted formulation
- `zmEndHom_bijective_iff`, `ZMAutParam`, `zmAutEquiv`, and `natCard_mulAut_zmGroup` (`Papers/arxiv_2511_09982/Automorphisms.lean`): establish the exact bijectivity condition $(x_1, m) = 1 \wedge (y, n) = 1 \wedge y \equiv 1 \pmod{o_m(r)}$, construct the explicit bijection onto $\mathrm{Aut}(\mathrm{ZM}(m, n, r))$, and prove $|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) (\varphi(n)/\varphi(o_m(r)))$.
- `natCard_mulAut_zmGroup_of_orderOf_eq` (`Papers/arxiv_2511_09982/Automorphisms.lean`): proves that when $o_m(r) = n$, the paper's formula $|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) (n / d)$ holds.
- `reidemeisterSpectrum_zmGroup` and `reidemeisterSpectrum_zmGroup_of_orderOf_eq_totient` (`Papers/arxiv_2511_09982/Spectrum.lean`): enforce $(y, n) = 1$ in the index set of $\mathrm{Spec}_R(\mathrm{ZM}(m, n, r))$.

## Source & Attribution

- **Title**: The Reidemeister spectrum of ZM-groups
- **Authors / Creators**: Marius Tărnăuceanu
- **Source & Identifiers**: `arXiv:2511.09982` (dated November 13, 2025), https://arxiv.org/abs/2511.09982; published in *Bulletin of the Australian Mathematical Society*, DOI `10.1017/S0004972725100798` (https://doi.org/10.1017/S0004972725100798)
- **Copyright Notice**: Copyright © 2025 Marius Tărnăuceanu
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Warranty Disclaimer**: Provided without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modification Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original LaTeX preprint (`paper.tex`), translating its definitions, theorems, and proofs into Lean 4 and supplying counterexamples and sharp repairs for three mathematical errata (documented in `## Formalization Notes`).
- **Non-Endorsement Notice**: No endorsement of this formalization or its modifications by the original author is implied.
