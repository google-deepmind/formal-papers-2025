# Small Composite Numbers in Orbits of Linear Maps

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jose Reyes**, *Small composite numbers in orbits of linear maps*,
`arXiv:2508.18305v1` (2025).

## Source & Attribution

- **Title**: *Small composite numbers in orbits of linear maps*
- **Author**: Jose Reyes
- **Source**: [arXiv:2508.18305v1](https://arxiv.org/abs/2508.18305) (`arXiv:2508.18305v1`, 2025-08-23)
- **Copyright**: Copyright © 2025 Jose Reyes (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Consistent with Section 5 of CC BY 4.0, the source work and this
  adaptation are provided "as-is", without warranties or conditions of any kind, whether express,
  implied, statutory, or otherwise.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2508_18305/`, the umbrella file
  `Papers/arxiv_2508_18305.lean`, and the companion documentation file `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2508.18305v1`.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert, or suggests, that the author or licensor endorses this adaptation or its use.

## Mathematical Scope

Every definition, lemma, theorem, quantitative remark, and worked numerical example in the compiled
text of `arXiv:2508.18305v1` is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms, megatheorems, or unproven conjectures.
All declarations live inside `namespace Papers.arxiv_2508_18305`.

For coprime positive integers $a, b$ with $a > 1$, let $f(z) = az + b$. A *rooted Cunningham chain*
with root $z$ is the prime list $\{f(z), f^2(z), \dots, f^{\ell(z)}(z)\}$ whose next iterate
$f^{\ell(z)+1}(z)$ is composite. The formalization establishes:

- **Termination and Uniqueness**: For all coprime positive integers $a, b$ with $a > 1$ and every
  $z \in \mathbb{Z}^+$, there exists a unique length $\ell(z) \in \mathbb{N}$ forming a rooted
  Cunningham chain (`Nat.existsUnique_isRootedCunninghamChain`,
  `Nat.isRootedCunninghamChain_rootedCunninghamLength`).
- **Coprime-Root Bound (Theorem 2, `Meh`)**: For every integer $z > 1$ coprime to $a$ (and more
  generally whenever $z$ has at least one prime divisor not dividing $a$), $\ell(z) < z$
  (`Nat.rootedCunninghamLength_lt_of_coprime`, `Int.rootedCunninghamLength_lt_of_isCoprime`,
  `Nat.rootedCunninghamLength_lt_of_exists_prime_dvd_not_dvd`), together with the universal linear
  bound $\ell(z) < az + b + 1$ for all $z \in \mathbb{Z}^+$
  (`Nat.rootedCunninghamLength_lt_affineLinearMap_succ`).
- **Valuation Stabilization and Prime Divisor Generation (Lemmas 5 and 6, `MainLemma`,
  `ValLemma`)**: For the backward-orbit numerator sequence
  $s_n = z - b - ab - \dots - a^{n-1}b \in \mathbb{Z}$ (`Int.orbitDiffSeq`), the `ℕ∞`-valued
  $p$-adic valuation (`emultiplicity`) satisfies the exact two-branch dichotomy and post-drop
  stabilization at $n \nu_p(a)$ (`Int.emultiplicity_orbitDiffSeq_succ_dichotomy`,
  `Int.emultiplicity_orbitDiffSeq_eq_of_gt`), each prime factor of $a$ is $n$-stable for at most
  one $n \ge 1$ (`Int.IsOrbitNStablePrime.eq`), and whenever
  $z > \sum_{j=0}^{k+1} a^j b$ ($k = \omega(a)$), some $s_i$ ($1 \le i \le k + 1$) has a prime
  divisor $p \nmid a$ (`Int.exists_prime_dvd_orbitDiffSeq_not_dvd`).
- **Eventual Bound for All Large Roots (Theorem 3, `Yay`)**: There exists $M \in \mathbb{Z}^+$
  (explicitly $M = \sum_{j=0}^{k+1} a^j b$, `Nat.cunninghamThreshold`) such that $\ell(z) < z$ for
  every $z > M$, independent of the prime factorization of $z$
  (`Nat.exists_rootedCunninghamLength_lt`, `Int.exists_rootedCunninghamLength_lt`,
  `Nat.rootedCunninghamLength_lt_of_cunninghamThreshold_lt`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2508.18305v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section 1 (`Intro`, Definition 1 `RootDef`) & Section 2 iterate identities | `Papers/arxiv_2508_18305/Defs.lean` | `Polynomial.forwardOrbit`, `Polynomial.forwardOrbit_fermat`, `Nat.affineLinearMap`, `Int.affineLinearMap`, `Nat.IsSophieGermainPrime`, `Nat.IsCunninghamChain`, `Int.IsGeneralizedCunninghamChain`, `Int.IsCompleteGeneralizedCunninghamChain`, `Int.isRootedCunninghamChain_sub_one_div_two_of_complete`, `Nat.IsRootedCunninghamChain`, `Int.IsRootedCunninghamChain`, `Nat.rootedCunninghamLength`, `Int.rootedCunninghamLength` |
| Section 2 (`MehSection`, Theorem 2 `Meh`, linear bound, $z = 1$ example) | `Papers/arxiv_2508_18305/CoprimeRoot.lean` | `Nat.isComposite_iterate_affineLinearMap_of_dvd_sub_one`, `Nat.isComposite_iterate_affineLinearMap_pred_of_not_dvd`, `Nat.rootedCunninghamLength_lt_of_exists_prime_dvd_not_dvd`, `Nat.existsUnique_isRootedCunninghamChain`, `Nat.rootedCunninghamLength_lt_of_coprime`, `Int.rootedCunninghamLength_lt_of_isCoprime`, `Nat.infinite_forall_prime_dvd_imp_dvd`, `Nat.rootedCunninghamLength_lt_affineLinearMap_succ`, `Nat.rootedCunninghamLength_2_3_5` |
| Section 3 (`Yaysection`, Definition 4 `s seq`, Lemma 6 `ValLemma`, Definition 7 `nstable`, Lemma 5 `MainLemma`) | `Papers/arxiv_2508_18305/OrbitSequence.lean` | `Int.orbitDiffSeq`, `Int.emultiplicity_orbitDiffSeq_succ_dichotomy`, `Int.emultiplicity_orbitDiffSeq_eq_of_gt`, `Int.padicValInt_orbitDiffSeq_succ_dichotomy`, `Int.IsOrbitNStablePrime`, `Int.IsOrbitNStablePrime.eq`, `Nat.cunninghamThreshold`, `Int.exists_prime_dvd_orbitDiffSeq_not_dvd`, `Int.least_natAbs_orbitDiffSeq_two_three_32` |
| Section 3 (`Yaysection`, Theorem 3 `Yay`, $z = 32$ worked example) | `Papers/arxiv_2508_18305/GeneralBound.lean` | `Rat.iterate_affineLinearMap_orbitDiffSeq_div_pow`, `Int.iterate_affineLinearMap_modEq_of_dvd_orbitDiffSeq`, `Nat.isRootedCunninghamChain_and_lt_prime_of_dvd_orbitDiffSeq`, `Nat.rootedCunninghamLength_lt_of_cunninghamThreshold_lt`, `Nat.exists_rootedCunninghamLength_lt`, `Int.exists_rootedCunninghamLength_lt`, `Nat.isRootedCunninghamChain_2_3_32_6`, `Nat.rootedCunninghamLength_2_3_32` |
| Umbrella export | `Papers/arxiv_2508_18305.lean` | Re-exports all four modules above |

## Formalization Notes

None.
