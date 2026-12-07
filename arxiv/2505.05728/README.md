# Congruences for Sums of Delannoy Numbers and Polynomials (`arXiv:2505.05728`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Rong-Hua Wang and Michael X. X. Zhong, *"Congruences for sums of Delannoy numbers and polynomials"* (`arXiv:2505.05728`, May 9, 2025).

## Source & Attribution

- **Title**: *Congruences for sums of Delannoy numbers and polynomials*
- **Author(s)**: Rong-Hua Wang, Michael X. X. Zhong
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2505.05728 (`arXiv:2505.05728v1`); arXiv math.CO (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and explicit evaluations in `arXiv:2505.05728`—including all cited congruences of Sun (2014) and Lengyel (2021) and the general power-partible reduction theorem of Wang and Zhong (2024)—are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

## Main Results & Module Mapping

All declarations live in `namespace Papers.arxiv_2505_05728` and are re-exported by [`Papers/arxiv_2505_05728.lean`](Papers/arxiv_2505_05728/):

- **[`DelannoySchroder.lean`](Papers/arxiv_2505_05728/DelannoySchroder.lean)** — Central Delannoy polynomials $D_n(z)$, weighted Delannoy identities, generalized central trinomial coefficients $T_n(b, c)$, unconditional proofs of Sun's Legendre-symbol congruences $\sum_{k=0}^{p-1} D_k(z) \equiv \left(\frac{-z}{p}\right) \pmod{p}$ and $\sum_{k=0}^{p-1} (-1)^k D_k(z) \equiv \left(\frac{z+1}{p}\right) \pmod{p}$, large Schröder polynomials $S_n(z)$ and numbers $S_n$, and Sun's identity $D_{n+1}(z) - D_{n-1}(z) = 2z(2n+1) S_n(z)$.
- **[`PowerPartible.lean`](Papers/arxiv_2505_05728/PowerPartible.lean)** — General power-partible reduction (Section 2.1): shift operators $L \in K[k][\sigma]$, adjoints $L^{\ast}$, the Abel–Zeilberger creative telescoping summation identity, difference spaces $S_L$, operator degrees, indicial roots and nondegeneracy, and the power-partible reduction theorem over characteristic-zero fields.
- **[`DelannoyPolyCongruences.lean`](Papers/arxiv_2505_05728/DelannoyPolyCongruences.lean)** — Delannoy polynomial congruences (Section 1 & Section 2.2): the specialized annihilator $L = (k+2)\sigma^2 - \varepsilon(2k+3)(2z+1)\sigma + (k+1)$, adjoint summation and modulo-$n$ divisibility, the expansion of $L^{\ast}((2k+3)^s)$, the rational functions $c_v \in z^{-v}\mathbb{Z}[z]$ and $\tilde{c}_v \in (z+1)^{-v}\mathbb{Z}[z]$, modulo-$n$ reductions for $\sum_{k=0}^{n-1} (2k+1)^{2v} D_k(z)$ and $\sum_{k=0}^{n-1} (-1)^k (2k+1)^{2v} D_k(z)$, prime-modulus Legendre-symbol congruences, and explicit $v \in \{1, 2\}$ evaluations.
- **[`TwoPowerCongruences.lean`](Papers/arxiv_2505_05728/TwoPowerCongruences.lean)** — $2$-power congruences for Delannoy and Schröder numbers (Section 3): unconditional proofs of Lengyel's congruences $D_{2^a} \equiv 1 \pmod{4^{a+1}}$ and $S_{2^a} \equiv 2 - 2^{a+1} \pmod{2^{2a+1}}$ and of $D_{2^a+1} \equiv 3 + 2^{a+2} \pmod{4^{a+1}}$ and $D_{2^a-1} \equiv -1 \pmod{4^{a+1}}$ for all $a \ge 2$.
- **[`DelannoySupercongruences.lean`](Papers/arxiv_2505_05728/DelannoySupercongruences.lean)** — Supercongruences for odd-power Delannoy sums (Section 1 & Section 3): preimage polynomials $y_v(k)$ and $\tilde{y}_v(k)$, odd integers $\rho_v$ and even integers $\tilde{\rho}_v$, $2$-power supercongruences $\sum_{k=0}^{2^a-1} (2k+1)^{2v+1} D_k \equiv \rho_v 2^a \pmod{(2^a)^3}$ and $\sum_{k=0}^{2^a-1} (-1)^k (2k+1)^{2v+1} D_k \equiv \tilde{\rho}_v (2^a)^2 \pmod{(2^a)^3}$ for all $a \ge 1$, explicit evaluations for $v \in \{0, 1, 2\}$, and confirmation of the Guo–Zeng conjecture.
